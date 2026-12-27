import CoulombR3.Section1.ProbeSystem

/-!
# Section 1.3: Measurability of probe events and integrals

This file provides the measurable-space infrastructure needed to *state* the event of
Proposition `p:test` (`probeGood`) as a Borel set.  All results concern a fixed deterministic
probe path `X` (position) and `X'` (velocity), a fixed characteristic index `j`, and a fixed
scale `R`.

The main results are:

* `measurable_probeR_joint`, `measurable_probeB_joint`, `measurable_probeD_joint`:
  joint measurability in `(t, ω)` of the probe quantities for fixed deterministic probes.
* `measurableSet_probeHit`: for a closed interval `[a,b] ⊆ [0,T]`, measurability of the event
  that characteristic `j` hits the neighbourhood `{r ≤ 10 d}` at some time in `[a,b]`.
* `measurable_probeHits_card`: measurability of the (real-valued) cardinality of `probeHits`.
* `measurable_probeRawIntegral_singleDomain`, `measurable_probeRawIntegral_singularDomain`,
  `measurable_probeFieldIntegral`: measurability in `ω` of the random time integrals appearing
  in `(eq:single)` and `(eq:abs)`, `(eq:signed)`.
* `measurableSet_probeSingleBounds`: for fixed probes and a fixed prefix `[0,s]`, the event that
  the deterministic bounds `(eq:single)` hold for all characteristics is measurable.
* `measurableSet_probeWindowBounds_fixed`: for fixed probes and a fixed closed test interval
  `[a,b]`, the conjunction of the window bounds `(eq:count)`, `(eq:abs)` and `(eq:signed)` over
  all characteristics is measurable.

The key deterministic ingredient is that on a compact time interval a continuous real-valued
function attains its minimum, so an existential inequality over a closed interval can be
rewritten as a countable infimum over rational times:
`exists_le_iff_iInf_rat_le`.

## Scope

Everything here is for *fixed* deterministic probes `X, X'` and a *fixed* closed time interval.
The additional uniformity of `probeGood` over all `s ∈ [0,T]`, all test groups and all test
intervals `J'` is not formalized here; the present lemmas are the building blocks for that
uniformization (using rational endpoints for the intervals and the finite/countable structure of
the test-group class).

Measurability of the integral functions is proved without integrability hypotheses (`integral`
is total in Mathlib, and `StronglyMeasurable.integral_prod_right` needs no integrability).  On the
cutoff domains used in the paper one has `r ≥ d / 2 ≥ R / 2 > 0` (respectively `r ≥ d ≥ R > 0`),
so the integrands there are bounded and the integrals are finite; separate `IntegrableOn` lemmas
are not needed for measurability and are not proved here.
-/

open scoped BigOperators Classical
open MeasureTheory ProbabilityTheory Set

namespace CoulombR3
namespace Section1

universe u

/-! ### Deterministic continuity and the countable-infimum reduction -/

/-- For deterministic continuous paths `X, Y` on `[a,b]`, the distance `t ↦ ‖X t - Y t‖` is
continuous on `[a,b]`. -/
lemma continuousOn_probeR {X Y : ℝ → R3} {a b : ℝ}
    (hX : ContinuousOn X (Icc a b)) (hY : ContinuousOn Y (Icc a b)) :
    ContinuousOn (fun t => probeR X Y t) (Icc a b) := by
  unfold probeR
  exact (hX.sub hY).norm

/-- For deterministic continuous paths `X', U` on `[a,b]`, the cutoff `probeB` is continuous
on `[a,b]`. -/
lemma continuousOn_probeB {R : ℝ} {X' U : ℝ → R3} {a b : ℝ}
    (hX' : ContinuousOn X' (Icc a b)) (hU : ContinuousOn U (Icc a b)) :
    ContinuousOn (fun t => probeB R X' U t) (Icc a b) := by
  have hcont : Continuous (fun x : ℝ => min 1 (max (Real.sqrt R) x)) :=
    continuous_const.min (continuous_const.max continuous_id)
  have hnorm : ContinuousOn (fun t => ‖X' t - U t‖) (Icc a b) := (hX'.sub hU).norm
  simpa [probeB, Function.comp_def] using hcont.comp_continuousOn hnorm

/-- For deterministic continuous paths `X', U` on `[a,b]` and `0 < R`, the cutoff `probeD` is
continuous on `[a,b]`. -/
lemma continuousOn_probeD {R : ℝ} (hR : 0 < R) {X' U : ℝ → R3} {a b : ℝ}
    (hX' : ContinuousOn X' (Icc a b)) (hU : ContinuousOn U (Icc a b)) :
    ContinuousOn (fun t => probeD R X' U t) (Icc a b) := by
  unfold probeD
  exact continuousOn_const.div (continuousOn_probeB hX' hU)
    (fun t _ => ne_of_gt (probeB_pos hR X' U t))

/-- The set of rationals in `[a,b]` used for the infimum reduction. -/
def ratIcc (a b : ℝ) : Set ℚ := {q : ℚ | (q : ℝ) ∈ Icc a b}

lemma countable_ratIcc (a b : ℝ) : (ratIcc a b).Countable :=
  Set.to_countable _

/-- If `a < b`, `f` is continuous on `[a,b]`, and `t ∈ [a,b]`, then the infimum of `f` over
rational times in `[a,b]` is at most `f t`. -/
lemma iInf_rat_le_of_mem {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    (⨅ q : {q : ℚ // (q : ℝ) ∈ Icc a b}, f (q : ℝ)) ≤ f t := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hf
  have hbdd : BddBelow (Set.range (fun q : {q : ℚ // (q : ℝ) ∈ Icc a b} => f (q : ℝ))) :=
    ⟨f t₀, by
      rintro _ ⟨q, rfl⟩
      exact hmin q.2⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ :=
    (Metric.continuousWithinAt_iff.mp (hf t ht)) ε hε
  -- produce a rational in `[a,b]` close to `t`
  obtain ⟨q, hqx, hqy⟩ := exists_rat_btwn
    (show max a (t - δ) < min b (t + δ) from by
      have h1 : max a (t - δ) ≤ t := max_le ht.1 (by linarith)
      have h2 : t ≤ min b (t + δ) := le_min ht.2 (by linarith)
      refine lt_of_le_of_ne (h1.trans h2) ?_
      intro hEq
      have hxt : max a (t - δ) = t :=
        le_antisymm h1 (by rw [hEq]; exact h2)
      have hty : t = min b (t + δ) :=
        le_antisymm h2 (by rw [← hEq]; exact h1)
      have ha : a = t := by
        rcases max_eq_iff.mp hxt with ⟨ha, _⟩ | ⟨hsub, _⟩
        · exact ha
        · exfalso; linarith
      have hb : b = t := by
        rcases min_eq_iff.mp hty.symm with ⟨hb, _⟩ | ⟨hadd, _⟩
        · exact hb
        · exfalso; linarith
      exact hab.ne (ha.trans hb.symm))
  have hqmem : (q : ℝ) ∈ Icc a b := by
    refine ⟨?_, ?_⟩
    · exact (le_max_left a (t - δ)).trans hqx.le
    · exact hqy.le.trans (min_le_left b (t + δ))
  have hdist : dist (q : ℝ) t < δ := by
    rw [Real.dist_eq]
    have h1 : t - δ < (q : ℝ) := lt_of_le_of_lt (le_max_right a (t - δ)) hqx
    have h2 : (q : ℝ) < t + δ := lt_of_lt_of_le hqy (min_le_right b (t + δ))
    rw [abs_lt]
    constructor <;> linarith
  have hclose : dist (f (q : ℝ)) (f t) < ε := hδ hqmem hdist
  have hlt : f (q : ℝ) < f t + ε := by
    rw [Real.dist_eq, abs_lt] at hclose
    linarith [hclose.2]
  exact (ciInf_le hbdd ⟨q, hqmem⟩).trans hlt.le

/-- The key equivalence: for a continuous real function on a nondegenerate compact interval, an
existential bound over the interval is equivalent to the countable infimum over rational times
being bounded. -/
lemma exists_le_iff_iInf_rat_le {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (c : ℝ) :
    (∃ t ∈ Icc a b, f t ≤ c) ↔
      (⨅ q : {q : ℚ // (q : ℝ) ∈ Icc a b}, f (q : ℝ)) ≤ c := by
  constructor
  · rintro ⟨t, ht, hle⟩
    exact (iInf_rat_le_of_mem hab hf ht).trans hle
  · intro hi
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hf
    have : Nonempty {q : ℚ // (q : ℝ) ∈ Icc a b} := by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
      exact ⟨⟨q, ⟨hq1.le, hq2.le⟩⟩⟩
    have hle : f t₀ ≤ ⨅ q : {q : ℚ // (q : ℝ) ∈ Icc a b}, f (q : ℝ) := by
      apply le_ciInf
      intro q
      exact hmin q.2
    exact ⟨t₀, ht₀, hle.trans hi⟩

/-! ### Joint measurability in `(t, ω)` -/

variable {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Extend a path `X` defined on `[a,b]` by zero outside the interval.  It is only used as a
measurable extension of paths that are continuous on `[a,b]`. -/
noncomputable def extendByZero (X : ℝ → R3) (a b : ℝ) : ℝ → R3 := by
  classical
  exact fun t => if t ∈ Icc a b then X t else 0

lemma extendByZero_eq {X : ℝ → R3} {a b t : ℝ} (ht : t ∈ Icc a b) :
    extendByZero X a b t = X t := by
  classical
  simp [extendByZero, ht]

lemma measurable_extendByZero {X : ℝ → R3} {a b : ℝ}
    (hX : ContinuousOn X (Icc a b)) : Measurable (extendByZero X a b) := by
  classical
  have hpiece : Measurable ((Icc a b).piecewise X (fun _ => (0 : R3))) :=
    ContinuousOn.measurable_piecewise hX continuousOn_const measurableSet_Icc
  convert hpiece using 1
  funext t
  by_cases ht : t ∈ Icc a b <;> simp [extendByZero, Set.piecewise, ht]

/-- Joint measurability of `(t,ω) ↦ probeR X (Y_j(t,ω)) t` for a fixed globally measurable
deterministic probe `X`. -/
lemma measurable_probeR_joint (S : CharacteristicSample B N Ω) (X : ℝ → R3)
    (hX : Measurable X) (j : Fin N) :
    Measurable (fun p : ℝ × Ω => probeR X (fun u => S.Y j u p.2) p.1) := by
  unfold probeR
  have hXp : Measurable (fun p : ℝ × Ω => X p.1) := hX.comp measurable_fst
  have hYp : Measurable (fun p : ℝ × Ω => S.Y j p.1 p.2) := S.measurable_Y_joint j
  exact (hXp.sub hYp).norm

/-- Joint measurability of `(t,ω) ↦ probeB R X' (U_j(t,ω)) t` for a fixed globally measurable
deterministic probe velocity `X'`. -/
lemma measurable_probeB_joint (S : CharacteristicSample B N Ω) (R : ℝ) (X' : ℝ → R3)
    (hX' : Measurable X') (j : Fin N) :
    Measurable (fun p : ℝ × Ω => probeB R X' (fun u => S.U j u p.2) p.1) := by
  have hX'p : Measurable (fun p : ℝ × Ω => X' p.1) := hX'.comp measurable_fst
  have hUp : Measurable (fun p : ℝ × Ω => S.U j p.1 p.2) := S.measurable_U_joint j
  have hnorm : Measurable (fun p : ℝ × Ω => ‖X' p.1 - S.U j p.1 p.2‖) := (hX'p.sub hUp).norm
  have h : Measurable (fun p : ℝ × Ω => min 1 (max (Real.sqrt R) ‖X' p.1 - S.U j p.1 p.2‖)) :=
    measurable_const.min (measurable_const.max hnorm)
  simpa [probeB] using h

/-- Joint measurability of `(t,ω) ↦ probeD R X' (U_j(t,ω)) t` for a fixed globally measurable
deterministic probe velocity `X'`. -/
lemma measurable_probeD_joint (S : CharacteristicSample B N Ω) (R : ℝ) (X' : ℝ → R3)
    (hX' : Measurable X') (j : Fin N) :
    Measurable (fun p : ℝ × Ω => probeD R X' (fun u => S.U j u p.2) p.1) := by
  have hB : Measurable (fun p : ℝ × Ω => probeB R X' (fun u => S.U j u p.2) p.1) :=
    measurable_probeB_joint S R X' hX' j
  have h : Measurable (fun p : ℝ × Ω => R / probeB R X' (fun u => S.U j u p.2) p.1) :=
    measurable_const.div hB
  simpa [probeD] using h

/-- Swapped-order version of `measurable_probeR_joint`: the parameter `ω` is the first
coordinate. -/
lemma measurable_probeR_joint_swap (S : CharacteristicSample B N Ω) (X : ℝ → R3)
    (hX : Measurable X) (j : Fin N) :
    Measurable (fun p : Ω × ℝ => probeR X (fun u => S.Y j u p.1) p.2) := by
  unfold probeR
  have hXp : Measurable (fun p : Ω × ℝ => X p.2) := hX.comp measurable_snd
  have hYp : Measurable (fun p : Ω × ℝ => S.Y j p.2 p.1) :=
    (S.measurable_Y_joint j).comp measurable_swap
  exact (hXp.sub hYp).norm

/-- Swapped-order version of `measurable_probeD_joint`. -/
lemma measurable_probeD_joint_swap (S : CharacteristicSample B N Ω) (R : ℝ) (X' : ℝ → R3)
    (hX' : Measurable X') (j : Fin N) :
    Measurable (fun p : Ω × ℝ => probeD R X' (fun u => S.U j u p.1) p.2) := by
  have hX'p : Measurable (fun p : Ω × ℝ => X' p.2) := hX'.comp measurable_snd
  have hUp : Measurable (fun p : Ω × ℝ => S.U j p.2 p.1) :=
    (S.measurable_U_joint j).comp measurable_swap
  have hnorm : Measurable (fun p : Ω × ℝ => ‖X' p.2 - S.U j p.2 p.1‖) :=
    (hX'p.sub hUp).norm
  have hB : Measurable (fun p : Ω × ℝ =>
      min 1 (max (Real.sqrt R) ‖X' p.2 - S.U j p.2 p.1‖)) :=
    measurable_const.min (measurable_const.max hnorm)
  have h : Measurable (fun p : Ω × ℝ =>
      R / min 1 (max (Real.sqrt R) ‖X' p.2 - S.U j p.2 p.1‖)) :=
    measurable_const.div hB
  simpa [probeD, probeB] using h

/-- Joint measurability of `probeR` on `[a,b]` for a deterministic path that is only continuous
on `[a,b]`. -/
lemma measurable_probeR_joint_restrict (S : CharacteristicSample B N Ω) (X : ℝ → R3) {a b : ℝ}
    (hX : ContinuousOn X (Icc a b)) (j : Fin N) :
    Measurable (fun p : ℝ × Ω =>
      if p.1 ∈ Icc a b then probeR X (fun u => S.Y j u p.2) p.1 else 0) := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  have hXe : Measurable Xe := measurable_extendByZero hX
  have hR : Measurable (fun p : ℝ × Ω => probeR Xe (fun u => S.Y j u p.2) p.1) :=
    measurable_probeR_joint S Xe hXe j
  have hcond : MeasurableSet {p : ℝ × Ω | p.1 ∈ Icc a b} :=
    measurableSet_Icc.preimage measurable_fst
  have hind := hR.indicator hcond
  have hEq : (fun p : ℝ × Ω =>
        if p.1 ∈ Icc a b then probeR X (fun u => S.Y j u p.2) p.1 else 0) =
      ({p : ℝ × Ω | p.1 ∈ Icc a b}).indicator
        (fun p : ℝ × Ω => probeR Xe (fun u => S.Y j u p.2) p.1) := by
    funext p
    by_cases hp : p.1 ∈ Icc a b
    · have hxe : Xe p.1 = X p.1 := extendByZero_eq hp
      rw [ite_eq_left hp, Set.indicator_of_mem (s := {p : ℝ × Ω | p.1 ∈ Icc a b}) hp]
      simp [probeR, hxe]
    · rw [ite_eq_right hp, Set.indicator_of_notMem (s := {p : ℝ × Ω | p.1 ∈ Icc a b}) hp]
  rw [hEq]
  exact hind

/-- Joint measurability of `probeB` on `[a,b]` for a deterministic path that is only continuous
on `[a,b]`. -/
lemma measurable_probeB_joint_restrict (S : CharacteristicSample B N Ω) (R : ℝ) (X' : ℝ → R3)
    {a b : ℝ} (hX' : ContinuousOn X' (Icc a b)) (j : Fin N) :
    Measurable (fun p : ℝ × Ω =>
      if p.1 ∈ Icc a b then probeB R X' (fun u => S.U j u p.2) p.1 else 0) := by
  classical
  let Xe : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX'
  have hB : Measurable (fun p : ℝ × Ω => probeB R Xe (fun u => S.U j u p.2) p.1) :=
    measurable_probeB_joint S R Xe hXe j
  have hcond : MeasurableSet {p : ℝ × Ω | p.1 ∈ Icc a b} :=
    measurableSet_Icc.preimage measurable_fst
  have hind := hB.indicator hcond
  have hEq : (fun p : ℝ × Ω =>
        if p.1 ∈ Icc a b then probeB R X' (fun u => S.U j u p.2) p.1 else 0) =
      ({p : ℝ × Ω | p.1 ∈ Icc a b}).indicator
        (fun p : ℝ × Ω => probeB R Xe (fun u => S.U j u p.2) p.1) := by
    funext p
    by_cases hp : p.1 ∈ Icc a b
    · have hxe : Xe p.1 = X' p.1 := extendByZero_eq hp
      rw [ite_eq_left hp, Set.indicator_of_mem (s := {p : ℝ × Ω | p.1 ∈ Icc a b}) hp]
      simp [probeB, hxe]
    · rw [ite_eq_right hp, Set.indicator_of_notMem (s := {p : ℝ × Ω | p.1 ∈ Icc a b}) hp]
  rw [hEq]
  exact hind

/-- Joint measurability of `probeD` on `[a,b]` for a deterministic path that is only continuous
on `[a,b]`. -/
lemma measurable_probeD_joint_restrict (S : CharacteristicSample B N Ω) (R : ℝ) (X' : ℝ → R3)
    {a b : ℝ} (hX' : ContinuousOn X' (Icc a b)) (j : Fin N) :
    Measurable (fun p : ℝ × Ω =>
      if p.1 ∈ Icc a b then probeD R X' (fun u => S.U j u p.2) p.1 else 0) := by
  classical
  let Xe : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX'
  have hD : Measurable (fun p : ℝ × Ω => probeD R Xe (fun u => S.U j u p.2) p.1) :=
    measurable_probeD_joint S R Xe hXe j
  have hcond : MeasurableSet {p : ℝ × Ω | p.1 ∈ Icc a b} :=
    measurableSet_Icc.preimage measurable_fst
  have hind := hD.indicator hcond
  have hEq : (fun p : ℝ × Ω =>
        if p.1 ∈ Icc a b then probeD R X' (fun u => S.U j u p.2) p.1 else 0) =
      ({p : ℝ × Ω | p.1 ∈ Icc a b}).indicator
        (fun p : ℝ × Ω => probeD R Xe (fun u => S.U j u p.2) p.1) := by
    funext p
    by_cases hp : p.1 ∈ Icc a b
    · have hxe : Xe p.1 = X' p.1 := extendByZero_eq hp
      rw [ite_eq_left hp, Set.indicator_of_mem (s := {p : ℝ × Ω | p.1 ∈ Icc a b}) hp]
      simp [probeD, probeB, hxe]
    · rw [ite_eq_right hp, Set.indicator_of_notMem (s := {p : ℝ × Ω | p.1 ∈ Icc a b}) hp]
  rw [hEq]
  exact hind

/-! ### Measurability of the hit event -/

/-- Joint measurability of the signed hit function
`(t,ω) ↦ probeR X (Y_j(·,ω)) t - 10 * probeD R X' (U_j(·,ω)) t`, restricted to `[a,b]`. -/
lemma measurable_probeHitFunction_restrict
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (R : ℝ) (j : Fin N)
    {a b : ℝ} (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun p : ℝ × Ω =>
      if p.1 ∈ Icc a b then
        probeR X (fun u => S.Y j u p.2) p.1 -
          10 * probeD R X' (fun u => S.U j u p.2) p.1
      else 0) := by
  have hA := measurable_probeR_joint_restrict S X hX j
  have hD := measurable_probeD_joint_restrict S R X' hX' j
  have h : Measurable (fun p : ℝ × Ω =>
      (if p.1 ∈ Icc a b then probeR X (fun u => S.Y j u p.2) p.1 else 0) -
        10 * (if p.1 ∈ Icc a b then probeD R X' (fun u => S.U j u p.2) p.1 else 0)) :=
    hA.sub (hD.const_mul 10)
  have hEq : (fun p : ℝ × Ω =>
        if p.1 ∈ Icc a b then
          probeR X (fun u => S.Y j u p.2) p.1 -
            10 * probeD R X' (fun u => S.U j u p.2) p.1
        else 0) =
      fun p : ℝ × Ω =>
        (if p.1 ∈ Icc a b then probeR X (fun u => S.Y j u p.2) p.1 else 0) -
          10 * (if p.1 ∈ Icc a b then probeD R X' (fun u => S.U j u p.2) p.1 else 0) := by
    funext p
    by_cases hp : p.1 ∈ Icc a b <;> simp [hp]
  rw [hEq]
  exact h

/-- **Measurability of the hit event.**  For a closed interval `[a,b] ⊆ [0,T]`, a fixed
characteristic `j` and deterministic probe paths `X, X'` continuous on `[a,b]`, the event that
`probeR ≤ 10 * probeD` at some time of `[a,b]` is measurable. -/
theorem measurableSet_probeHit
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (R : ℝ) (j : Fin N)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T) (hR : 0 < R)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    MeasurableSet {ω : Ω | ∃ t ∈ Icc a b,
      probeR X (fun u => S.Y j u ω) t ≤ 10 * probeD R X' (fun u => S.U j u ω) t} := by
  let f : ℝ → Ω → ℝ := fun t ω =>
    probeR X (fun u => S.Y j u ω) t - 10 * probeD R X' (fun u => S.U j u ω) t
  have hEvent : {ω : Ω | ∃ t ∈ Icc a b,
        probeR X (fun u => S.Y j u ω) t ≤ 10 * probeD R X' (fun u => S.U j u ω) t} =
      {ω : Ω | ∃ t ∈ Icc a b, f t ω ≤ 0} := by
    ext ω
    constructor <;> rintro ⟨t, ht, hle⟩ <;> refine ⟨t, ht, ?_⟩
    · simp only [f] at hle ⊢
      linarith
    · simp only [f] at hle ⊢
      linarith
  rw [hEvent]
  rcases lt_or_eq_of_le hab with hlt | hEq
  · -- nondegenerate interval: reduce the existential to a countable infimum
    have hcont : ∀ ω, ContinuousOn (fun t => f t ω) (Icc a b) := by
      intro ω
      have hYcont : ContinuousOn (fun t => S.Y j t ω) (Icc a b) :=
        (S.continuousOn_Y j ω).mono hsub
      have hUcont : ContinuousOn (fun t => S.U j t ω) (Icc a b) :=
        (S.continuousOn_U j ω).mono hsub
      have hRcont := continuousOn_probeR hX hYcont
      have hDcont := continuousOn_probeD (R := R) hR hX' hUcont
      have hsub := hRcont.sub ((continuousOn_const (c := (10 : ℝ))).mul hDcont)
      convert hsub using 1
    have hset : {ω : Ω | ∃ t ∈ Icc a b, f t ω ≤ 0} =
        {ω : Ω | (⨅ q : {q : ℚ // (q : ℝ) ∈ Icc a b}, f (q : ℝ) ω) ≤ 0} := by
      ext ω
      exact exists_le_iff_iInf_rat_le hlt (hcont ω) 0
    rw [hset]
    have hFmeas : Measurable (fun p : ℝ × Ω =>
        if p.1 ∈ Icc a b then
          probeR X (fun u => S.Y j u p.2) p.1 -
            10 * probeD R X' (fun u => S.U j u p.2) p.1
        else 0) := measurable_probeHitFunction_restrict S X X' R j hX hX'
    have hXe_meas : Measurable (extendByZero X a b) := measurable_extendByZero hX
    have hX'e_meas : Measurable (extendByZero X' a b) := measurable_extendByZero hX'
    have hMeasQ : ∀ q : {q : ℚ // (q : ℝ) ∈ Icc a b},
        Measurable (fun ω : Ω => f (q : ℝ) ω) := by
      intro q
      have hRj := measurable_probeR_joint S (extendByZero X a b) hXe_meas j
      have hDj := measurable_probeD_joint S R (extendByZero X' a b) hX'e_meas j
      have hcompconst : Measurable (fun ω : Ω => ((q : ℝ), ω)) :=
        measurable_const.prodMk measurable_id
      have h1 := hRj.comp hcompconst
      have h2 := hDj.comp hcompconst
      have hsub : Measurable (fun ω : Ω =>
          probeR (extendByZero X a b) (fun u => S.Y j u ω) (q : ℝ) -
            10 * probeD R (extendByZero X' a b) (fun u => S.U j u ω) (q : ℝ)) :=
        h1.sub (h2.const_mul 10)
      convert hsub using 1
      funext ω
      have hqmem : (q : ℝ) ∈ Icc a b := q.2
      simp [f, probeR, probeD, probeB, extendByZero_eq hqmem]
    have hgmeas : Measurable (fun ω : Ω =>
        ⨅ q : {q : ℚ // (q : ℝ) ∈ Icc a b}, f (q : ℝ) ω) :=
      Measurable.iInf hMeasQ
    exact measurableSet_le hgmeas measurable_const
  · -- degenerate interval `[b,b]`: evaluate at the single time
    have hset : {ω : Ω | ∃ t ∈ Icc a b, f t ω ≤ 0} = {ω : Ω | f b ω ≤ 0} := by
      rw [hEq]
      ext ω
      constructor
      · rintro ⟨t, ht, hle⟩
        have htb : t = b := le_antisymm ht.2 ht.1
        simpa [htb] using hle
      · intro hle
        exact ⟨b, by simp, hle⟩
    rw [hset]
    have hfmeas : Measurable (fun ω : Ω => f b ω) := by
      simp only [f]
      exact (S.measurable_probeR X j b).sub
        (measurable_const.mul (S.measurable_probeD R X' j b))
    exact measurableSet_le hfmeas measurable_const

/-! ### Measurability of the hitting count -/

/-- The cardinality of `probeHits` as a finite sum of indicator functions. -/
lemma probeHits_card_eq_sum (X X' : ℝ → R3) {N : ℕ} (Y U : Fin N → ℝ → R3) (R : ℝ)
    (J' : Set ℝ) :
    ((probeHits X X' Y U R J').card : ℝ) =
      ∑ j : Fin N,
        if (∃ t ∈ J', probeR X (Y j) t ≤ 10 * probeD R X' (U j) t) then (1 : ℝ) else 0 := by
  classical
  unfold probeHits
  rw [Finset.natCast_card_filter]

/-- **Measurability of the hitting count.** -/
lemma measurable_probeHits_card
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (R : ℝ)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T) (hR : 0 < R)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun ω : Ω =>
      ((probeHits X X' (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R (Icc a b)).card : ℝ)) := by
  have hfun : (fun ω : Ω =>
        ((probeHits X X' (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R (Icc a b)).card : ℝ)) =
      fun ω : Ω => ∑ j : Fin N,
        if (∃ t ∈ Icc a b,
          probeR X (fun u => S.Y j u ω) t ≤
            10 * probeD R X' (fun u => S.U j u ω) t) then (1 : ℝ) else 0 := by
    funext ω
    exact probeHits_card_eq_sum X X' (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R (Icc a b)
  rw [hfun]
  refine Finset.measurable_sum Finset.univ ?_
  intro j _
  have hset : MeasurableSet {ω : Ω | ∃ t ∈ Icc a b,
      probeR X (fun u => S.Y j u ω) t ≤ 10 * probeD R X' (fun u => S.U j u ω) t} :=
    measurableSet_probeHit S X X' R j hab hsub hR hX hX'
  exact Measurable.ite hset (measurable_const (a := (1 : ℝ))) (measurable_const (a := (0 : ℝ)))

/-- Pointwise congruence of `probeR` in its deterministic path. -/
lemma probeR_congr_point {X₁ X₂ Y : ℝ → R3} {t : ℝ} (h : X₁ t = X₂ t) :
    probeR X₁ Y t = probeR X₂ Y t := by
  simp [probeR, h]

/-- Pointwise congruence of `probeB` in its deterministic path. -/
lemma probeB_congr_point {R : ℝ} {X₁ X₂ U : ℝ → R3} {t : ℝ} (h : X₁ t = X₂ t) :
    probeB R X₁ U t = probeB R X₂ U t := by
  simp [probeB, h]

/-- Pointwise congruence of `probeD` in its deterministic path. -/
lemma probeD_congr_point {R : ℝ} {X₁ X₂ U : ℝ → R3} {t : ℝ} (h : X₁ t = X₂ t) :
    probeD R X₁ U t = probeD R X₂ U t := by
  simp [probeD, probeB, h]

/-! ### Parameterized-integral measurability -/

/-- Integrating a jointly measurable function over the time variable gives a measurable
function of the parameter. -/
lemma measurable_integral_of_joint_measurable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (F : Ω × ℝ → E) (hF : Measurable F) :
    Measurable (fun ω : Ω => ∫ t, F (ω, t) ∂volume) := by
  have hsm : StronglyMeasurable (Function.uncurry (fun (ω : Ω) (t : ℝ) => F (ω, t))) :=
    hF.stronglyMeasurable
  exact (hsm.integral_prod_right (ν := volume)).measurable

/-- Parameterized measurability of an integral of an `if`-guarded jointly measurable
integrand. -/
lemma measurable_integral_ite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Ω × ℝ → Prop) (hP : MeasurableSet {p : Ω × ℝ | P p})
    (G : Ω × ℝ → E) (hG : Measurable G) :
    Measurable (fun ω : Ω => ∫ t, if P (ω, t) then G (ω, t) else (0 : E) ∂volume) := by
  have hFG : Measurable (fun p : Ω × ℝ => if P p then G p else (0 : E)) :=
    Measurable.ite (f := G) (g := fun _ : Ω × ℝ => (0 : E)) hP hG
      (measurable_const (a := (0 : E)))
  exact measurable_integral_of_joint_measurable
    (fun p : Ω × ℝ => if P p then G p else (0 : E)) hFG

/-- If a measurable family of integrands agrees on a measurable family of sets with a second
integrand, the corresponding set integrals are measurable. -/
lemma measurable_setIntegral_of_ite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Ω × ℝ → Prop) (hP : MeasurableSet {p : Ω × ℝ | P p})
    (G : Ω × ℝ → E) (hG : Measurable G)
    (g : Ω × ℝ → E) (s : Ω → Set ℝ)
    (hs : ∀ ω, {t : ℝ | P (ω, t)} = s ω)
    (hs_meas : ∀ ω, MeasurableSet (s ω))
    (hGg : ∀ ω, ∀ t ∈ s ω, G (ω, t) = g (ω, t)) :
    Measurable (fun ω : Ω => ∫ t in s ω, g (ω, t)) := by
  have hite : Measurable (fun ω : Ω =>
      ∫ t, if P (ω, t) then G (ω, t) else (0 : E) ∂volume) :=
    measurable_integral_ite P hP G hG
  have heq : (fun ω : Ω => ∫ t, if P (ω, t) then G (ω, t) else (0 : E) ∂volume) =
      fun ω : Ω => ∫ t in s ω, g (ω, t) := by
    funext ω
    rw [← integral_indicator (hs_meas ω)]
    congr 1
    funext t
    by_cases h : t ∈ s ω
    · have hP' : P (ω, t) := by
        have h' : t ∈ {t : ℝ | P (ω, t)} := by
          rw [hs ω]
          exact h
        exact h'
      simp [Set.indicator_of_mem h, hP', hGg ω t h]
    · have hP' : ¬ P (ω, t) := by
        intro hPt
        have h' : t ∈ s ω := by
          rw [← hs ω]
          exact hPt
        exact h h'
      simp [Set.indicator_of_notMem h, hP']
  rw [← heq]
  exact hite

/-- **Measurability of the raw singular integral over a cutoff domain.**  For a deterministic
probe `(X,X')` continuous on `[a,b]`, a characteristic `j`, and any cutoff `c`, the function
`ω ↦ ∫_{[a,b] ∩ {d / c ≤ r}} r^{-ν} dt` is measurable. -/
lemma measurable_probeRawIntegral_div
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R c : ℝ) (ν : ℕ)
    {a b : ℝ} (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun ω : Ω =>
      probeRawIntegral X (fun t => S.Y j t ω)
        (Icc a b ∩ {t | probeD R X' (fun u => S.U j u ω) t / c ≤
          probeR X (fun u => S.Y j u ω) t}) ν) := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX
  have hX'e : Measurable X'e := measurable_extendByZero hX'
  have hRmap : Measurable (fun p : Ω × ℝ => probeR Xe (fun u => S.Y j u p.1) p.2) :=
    measurable_probeR_joint_swap S Xe hXe j
  have hDmap : Measurable (fun p : Ω × ℝ => probeD R X'e (fun u => S.U j u p.1) p.2) :=
    measurable_probeD_joint_swap S R X'e hX'e j
  let P : Ω × ℝ → Prop := fun p =>
    p.2 ∈ Icc a b ∧
      probeD R X'e (fun u => S.U j u p.1) p.2 / c ≤ probeR Xe (fun u => S.Y j u p.1) p.2
  have hPmeas : MeasurableSet {p : Ω × ℝ | P p} := by
    have hIcc : MeasurableSet {p : Ω × ℝ | p.2 ∈ Icc a b} :=
      measurableSet_Icc.preimage measurable_snd
    have hcond : MeasurableSet {p : Ω × ℝ |
        probeD R X'e (fun u => S.U j u p.1) p.2 / c ≤
          probeR Xe (fun u => S.Y j u p.1) p.2} :=
      measurableSet_le (hDmap.div_const c) hRmap
    exact hIcc.inter hcond
  let G : Ω × ℝ → ℝ := fun p =>
    (probeR Xe (fun u => S.Y j u p.1) p.2 ^ ν)⁻¹
  have hGmeas : Measurable G := by
    dsimp [G]
    exact (hRmap.pow_const ν).inv
  let s : Ω → Set ℝ := fun ω =>
    Icc a b ∩ {t | probeD R X' (fun u => S.U j u ω) t / c ≤
      probeR X (fun u => S.Y j u ω) t}
  let g : Ω × ℝ → ℝ := fun p =>
    (probeR X (fun u => S.Y j u p.1) p.2 ^ ν)⁻¹
  have hs : ∀ ω, {t : ℝ | P (ω, t)} = s ω := by
    intro ω
    ext t
    constructor
    · rintro ⟨htIcc, htcond⟩
      have hXe_eq : Xe t = X t := extendByZero_eq (X := X) htIcc
      have hX'e_eq : X'e t = X' t := extendByZero_eq (X := X') htIcc
      refine ⟨htIcc, ?_⟩
      rwa [probeD_congr_point hX'e_eq, probeR_congr_point hXe_eq] at htcond
    · rintro ⟨htIcc, htcond⟩
      have hXe_eq : Xe t = X t := extendByZero_eq (X := X) htIcc
      have hX'e_eq : X'e t = X' t := extendByZero_eq (X := X') htIcc
      refine ⟨htIcc, ?_⟩
      rwa [probeD_congr_point hX'e_eq, probeR_congr_point hXe_eq]
  have hs_meas : ∀ ω, MeasurableSet (s ω) := by
    intro ω
    have hsec : MeasurableSet {t : ℝ | P (ω, t)} :=
      hPmeas.preimage ((measurable_const (a := ω)).prodMk measurable_id)
    rw [← hs ω]
    exact hsec
  have hGg : ∀ ω, ∀ t ∈ s ω, G (ω, t) = g (ω, t) := by
    intro ω t ht
    have htIcc : t ∈ Icc a b := ht.1
    have hXe_eq : Xe t = X t := extendByZero_eq (X := X) htIcc
    simp [G, g, probeR, hXe_eq]
  have hmeas : Measurable (fun ω : Ω => ∫ t in s ω, g (ω, t)) :=
    measurable_setIntegral_of_ite P hPmeas G hGmeas g s hs hs_meas hGg
  simpa [s, g, probeRawIntegral] using hmeas

/-- Measurability of the raw integral over the single-characteristic domain
`[a,b] ∩ {d / 2 ≤ r}`. -/
lemma measurable_probeRawIntegral_singleDomain
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R : ℝ) (ν : ℕ)
    {a b : ℝ} (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun ω : Ω =>
      probeRawIntegral X (fun t => S.Y j t ω)
        (Icc a b ∩ {t | probeD R X' (fun u => S.U j u ω) t / 2 ≤
          probeR X (fun u => S.Y j u ω) t}) ν) :=
  measurable_probeRawIntegral_div S X X' j R 2 ν hX hX'

/-- Measurability of the raw integral over the singular domain `[a,b] ∩ {d ≤ r}`. -/
lemma measurable_probeRawIntegral_singularDomain
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R : ℝ) (ν : ℕ)
    {a b : ℝ} (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun ω : Ω =>
      probeRawIntegral X (fun t => S.Y j t ω)
        (Icc a b ∩ {t | probeD R X' (fun u => S.U j u ω) t ≤
          probeR X (fun u => S.Y j u ω) t}) ν) := by
  simpa [div_one] using
    measurable_probeRawIntegral_div S X X' j R 1 ν hX hX'

/-- Measurability of `probeSingularIntegral` on a fixed interval `[a,b]`. -/
lemma measurable_probeSingularIntegral
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R : ℝ) (ν : ℕ)
    {a b : ℝ} (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun ω : Ω =>
      probeSingularIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) ν) := by
  simpa [probeSingularIntegral] using
    measurable_probeRawIntegral_singularDomain S X X' j R ν hX hX'

/-- Measurability of `probeRawIntegral` over `probeSingleDomain`. -/
lemma measurable_probeRawIntegral_singleDomain'
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R : ℝ) (ν : ℕ)
    {s : ℝ} (hX : ContinuousOn X (Icc 0 s)) (hX' : ContinuousOn X' (Icc 0 s)) :
    Measurable (fun ω : Ω =>
      probeRawIntegral X (fun t => S.Y j t ω)
        (probeSingleDomain X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R s) ν) := by
  simpa [probeSingleDomain] using
    measurable_probeRawIntegral_singleDomain (S := S) (X := X) (X' := X') j R ν
      (a := 0) (b := s) hX hX'

/-- Measurability of the Coulomb kernel. -/
lemma measurable_coulombK : Measurable (coulombK : R3 → R3) := by
  unfold coulombK
  fun_prop

/-- **Measurability of the restricted field integral.** -/
lemma measurable_probeFieldIntegral
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R : ℝ)
    {a b : ℝ} (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun ω : Ω =>
      probeFieldIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b)) := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX
  have hX'e : Measurable X'e := measurable_extendByZero hX'
  have hRmap : Measurable (fun p : Ω × ℝ => probeR Xe (fun u => S.Y j u p.1) p.2) :=
    measurable_probeR_joint_swap S Xe hXe j
  have hDmap : Measurable (fun p : Ω × ℝ => probeD R X'e (fun u => S.U j u p.1) p.2) :=
    measurable_probeD_joint_swap S R X'e hX'e j
  have hYmap : Measurable (fun p : Ω × ℝ => S.Y j p.2 p.1) :=
    (S.measurable_Y_joint j).comp measurable_swap
  have hXet : Measurable (fun p : Ω × ℝ => Xe p.2) := hXe.comp measurable_snd
  let P : Ω × ℝ → Prop := fun p =>
    p.2 ∈ Icc a b ∧
      probeD R X'e (fun u => S.U j u p.1) p.2 ≤ probeR Xe (fun u => S.Y j u p.1) p.2
  have hPmeas : MeasurableSet {p : Ω × ℝ | P p} := by
    have hIcc : MeasurableSet {p : Ω × ℝ | p.2 ∈ Icc a b} :=
      measurableSet_Icc.preimage measurable_snd
    have hcond : MeasurableSet {p : Ω × ℝ |
        probeD R X'e (fun u => S.U j u p.1) p.2 ≤
          probeR Xe (fun u => S.Y j u p.1) p.2} :=
      measurableSet_le hDmap hRmap
    exact hIcc.inter hcond
  let G : Ω × ℝ → R3 := fun p => coulombK (Xe p.2 - S.Y j p.2 p.1)
  have hGmeas : Measurable G := by
    dsimp [G]
    exact measurable_coulombK.comp (hXet.sub hYmap)
  let s : Ω → Set ℝ := fun ω =>
    Icc a b ∩ {t | probeD R X' (fun u => S.U j u ω) t ≤
      probeR X (fun u => S.Y j u ω) t}
  let g : Ω × ℝ → R3 := fun p => coulombK (X p.2 - S.Y j p.2 p.1)
  have hs : ∀ ω, {t : ℝ | P (ω, t)} = s ω := by
    intro ω
    ext t
    constructor
    · rintro ⟨htIcc, htcond⟩
      have hXe_eq : Xe t = X t := extendByZero_eq (X := X) htIcc
      have hX'e_eq : X'e t = X' t := extendByZero_eq (X := X') htIcc
      refine ⟨htIcc, ?_⟩
      rwa [probeD_congr_point hX'e_eq, probeR_congr_point hXe_eq] at htcond
    · rintro ⟨htIcc, htcond⟩
      have hXe_eq : Xe t = X t := extendByZero_eq (X := X) htIcc
      have hX'e_eq : X'e t = X' t := extendByZero_eq (X := X') htIcc
      refine ⟨htIcc, ?_⟩
      rwa [probeD_congr_point hX'e_eq, probeR_congr_point hXe_eq]
  have hs_meas : ∀ ω, MeasurableSet (s ω) := by
    intro ω
    have hsec : MeasurableSet {t : ℝ | P (ω, t)} :=
      hPmeas.preimage ((measurable_const (a := ω)).prodMk measurable_id)
    rw [← hs ω]
    exact hsec
  have hGg : ∀ ω, ∀ t ∈ s ω, G (ω, t) = g (ω, t) := by
    intro ω t ht
    have htIcc : t ∈ Icc a b := ht.1
    have hXe_eq : Xe t = X t := extendByZero_eq (X := X) htIcc
    simp [G, g, Xe, hXe_eq]
  have hmeas : Measurable (fun ω : Ω => ∫ t in s ω, g (ω, t)) :=
    measurable_setIntegral_of_ite P hPmeas G hGmeas g s hs hs_meas hGg
  simpa [s, g, probeFieldIntegral] using hmeas

/-- **Measurability of `probeSingleBounds`.**  For fixed deterministic probes `X, X'` continuous
on `[0,s]`, the event that the deterministic single-characteristic bounds `(eq:single)` hold for
all characteristics is measurable (a finite intersection over `Fin N`). -/
lemma measurableSet_probeSingleBounds
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3)
    (R s C : ℝ) (hX : ContinuousOn X (Icc 0 s)) (hX' : ContinuousOn X' (Icc 0 s)) :
    MeasurableSet {ω : Ω |
      probeSingleBounds X X' (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R s C} := by
  classical
  have hfun2 : ∀ j : Fin N,
      Measurable (fun ω : Ω => probeRawIntegral X (fun t => S.Y j t ω)
        (probeSingleDomain X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R s) 2) :=
    fun j => measurable_probeRawIntegral_singleDomain' S X X' j R 2 hX hX'
  have hfun3 : ∀ j : Fin N,
      Measurable (fun ω : Ω => probeRawIntegral X (fun t => S.Y j t ω)
        (probeSingleDomain X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R s) 3) :=
    fun j => measurable_probeRawIntegral_singleDomain' S X X' j R 3 hX hX'
  have hset : {ω : Ω | probeSingleBounds X X' (fun j t => S.Y j t ω)
      (fun j t => S.U j t ω) R s C} =
      ⋂ j : Fin N,
        {ω : Ω | probeRawIntegral X (fun t => S.Y j t ω)
            (probeSingleDomain X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R s) 2 ≤
          C * probeLog N / R} ∩
        {ω : Ω | probeRawIntegral X (fun t => S.Y j t ω)
            (probeSingleDomain X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R s) 3 ≤
          C * probeLog N / R ^ 2} := by
    ext ω
    simp [probeSingleBounds]
  rw [hset]
  refine MeasurableSet.iInter ?_
  intro j
  refine MeasurableSet.inter ?_ ?_
  · exact measurableSet_le (hfun2 j) measurable_const
  · exact measurableSet_le (hfun3 j) measurable_const

/-- **Measurability of the fixed-interval window bounds.**  For fixed deterministic probes
`X = TG.x i`, `X' = TG.v i` and a fixed closed test interval `[a,b] ⊆ [0,T]`, the conjunction of
the bounds `(eq:count)`, `(eq:abs)` and `(eq:signed)` over all characteristics is measurable. -/
lemma measurableSet_probeWindowBounds_fixed
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (R C : ℝ)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T) (hR : 0 < R)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    MeasurableSet {ω : Ω |
      ((probeHits X X' (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R (Icc a b)).card : ℝ) ≤
          C * (N : ℝ) * R ^ 2 * probeH N ∧
        (N : ℝ)⁻¹ * (∑ j : Fin N,
            probeSingularIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω)
              R (Icc a b) 2) ≤ C * probeH N ∧
        (N : ℝ)⁻¹ * (∑ j : Fin N,
            probeSingularIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω)
              R (Icc a b) 3) ≤ C * probeLog N * probeH N ∧
        ‖(N : ℝ)⁻¹ • (∑ j : Fin N,
              probeFieldIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω)
                R (Icc a b)) -
            ∫ t in Icc a b, B.E t (X t)‖ ≤ C * R * probeLog N * probeH N} := by
  classical
  have hcard : Measurable (fun ω : Ω =>
      ((probeHits X X' (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R (Icc a b)).card : ℝ)) :=
    measurable_probeHits_card S X X' R hab hsub hR hX hX'
  have hsum2 : Measurable (fun ω : Ω =>
      ∑ j : Fin N, probeSingularIntegral X X' (fun t => S.Y j t ω)
        (fun t => S.U j t ω) R (Icc a b) 2) := by
    refine Finset.measurable_sum Finset.univ ?_
    intro j _
    exact measurable_probeSingularIntegral S X X' j R 2 hX hX'
  have hsum3 : Measurable (fun ω : Ω =>
      ∑ j : Fin N, probeSingularIntegral X X' (fun t => S.Y j t ω)
        (fun t => S.U j t ω) R (Icc a b) 3) := by
    refine Finset.measurable_sum Finset.univ ?_
    intro j _
    exact measurable_probeSingularIntegral S X X' j R 3 hX hX'
  have hfield : Measurable (fun ω : Ω =>
      ∑ j : Fin N, probeFieldIntegral X X' (fun t => S.Y j t ω)
        (fun t => S.U j t ω) R (Icc a b)) := by
    refine Finset.measurable_sum Finset.univ ?_
    intro j _
    exact measurable_probeFieldIntegral S X X' j R hX hX'
  have hA : MeasurableSet {ω : Ω |
      ((probeHits X X' (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R (Icc a b)).card : ℝ) ≤
        C * (N : ℝ) * R ^ 2 * probeH N} :=
    measurableSet_le hcard (measurable_const (a := C * (N : ℝ) * R ^ 2 * probeH N))
  have hBmeas : Measurable (fun ω : Ω =>
      (N : ℝ)⁻¹ * (∑ j : Fin N, probeSingularIntegral X X' (fun t => S.Y j t ω)
        (fun t => S.U j t ω) R (Icc a b) 2)) :=
    measurable_const.mul hsum2
  have hB : MeasurableSet {ω : Ω |
      (N : ℝ)⁻¹ * (∑ j : Fin N, probeSingularIntegral X X' (fun t => S.Y j t ω)
        (fun t => S.U j t ω) R (Icc a b) 2) ≤ C * probeH N} :=
    measurableSet_le hBmeas (measurable_const (a := C * probeH N))
  have hCmeas : Measurable (fun ω : Ω =>
      (N : ℝ)⁻¹ * (∑ j : Fin N, probeSingularIntegral X X' (fun t => S.Y j t ω)
        (fun t => S.U j t ω) R (Icc a b) 3)) :=
    measurable_const.mul hsum3
  have hCset : MeasurableSet {ω : Ω |
      (N : ℝ)⁻¹ * (∑ j : Fin N, probeSingularIntegral X X' (fun t => S.Y j t ω)
        (fun t => S.U j t ω) R (Icc a b) 3) ≤ C * probeLog N * probeH N} :=
    measurableSet_le hCmeas (measurable_const (a := C * probeLog N * probeH N))
  have hDmeas : Measurable (fun ω : Ω =>
      ‖(N : ℝ)⁻¹ • (∑ j : Fin N, probeFieldIntegral X X' (fun t => S.Y j t ω)
          (fun t => S.U j t ω) R (Icc a b)) -
        ∫ t in Icc a b, B.E t (X t)‖) := by
    have hscaled : Measurable (fun ω : Ω =>
        (N : ℝ)⁻¹ • (∑ j : Fin N, probeFieldIntegral X X' (fun t => S.Y j t ω)
          (fun t => S.U j t ω) R (Icc a b))) :=
      hfield.const_smul ((N : ℝ)⁻¹)
    exact (hscaled.sub (measurable_const (a := ∫ t in Icc a b, B.E t (X t)))).norm
  have hD : MeasurableSet {ω : Ω |
      ‖(N : ℝ)⁻¹ • (∑ j : Fin N, probeFieldIntegral X X' (fun t => S.Y j t ω)
          (fun t => S.U j t ω) R (Icc a b)) -
        ∫ t in Icc a b, B.E t (X t)‖ ≤ C * R * probeLog N * probeH N} :=
    measurableSet_le hDmeas (measurable_const (a := C * R * probeLog N * probeH N))
  have hset : {ω : Ω |
      ((probeHits X X' (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R (Icc a b)).card : ℝ) ≤
          C * (N : ℝ) * R ^ 2 * probeH N ∧
        (N : ℝ)⁻¹ * (∑ j : Fin N,
            probeSingularIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω)
              R (Icc a b) 2) ≤ C * probeH N ∧
        (N : ℝ)⁻¹ * (∑ j : Fin N,
            probeSingularIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω)
              R (Icc a b) 3) ≤ C * probeLog N * probeH N ∧
        ‖(N : ℝ)⁻¹ • (∑ j : Fin N,
              probeFieldIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω)
                R (Icc a b)) -
            ∫ t in Icc a b, B.E t (X t)‖ ≤ C * R * probeLog N * probeH N} =
      {ω : Ω |
        ((probeHits X X' (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R (Icc a b)).card : ℝ) ≤
          C * (N : ℝ) * R ^ 2 * probeH N} ∩
      ({ω : Ω |
        (N : ℝ)⁻¹ * (∑ j : Fin N, probeSingularIntegral X X' (fun t => S.Y j t ω)
          (fun t => S.U j t ω) R (Icc a b) 2) ≤ C * probeH N} ∩
      ({ω : Ω |
        (N : ℝ)⁻¹ * (∑ j : Fin N, probeSingularIntegral X X' (fun t => S.Y j t ω)
          (fun t => S.U j t ω) R (Icc a b) 3) ≤ C * probeLog N * probeH N} ∩
      {ω : Ω |
        ‖(N : ℝ)⁻¹ • (∑ j : Fin N, probeFieldIntegral X X' (fun t => S.Y j t ω)
            (fun t => S.U j t ω) R (Icc a b)) -
          ∫ t in Icc a b, B.E t (X t)‖ ≤ C * R * probeLog N * probeH N})) := by
    ext ω
    simp
  rw [hset]
  exact hA.inter (hB.inter (hCset.inter hD))

end Section1
end CoulombR3
