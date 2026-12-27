import CoulombR3.Section1.ProbeGrid
import CoulombR3.Section1.Prob.Bernstein
import CoulombR3.Section1.RadialIntegral
import CoulombR3.Section1.ProbeFubini

/-!
# Section 1.3, Step 2: concentration for a fixed deterministic probe and interval

This file formalizes Step 2 of the proof of Proposition `p:test` (`s:probe`) of
*The mean-field limit for the three-dimensional Coulomb system with independent initial data*.

Fix a deterministic probe member `(TG, i)` at scale `R`, a prefix `[0, s]`, and a closed
interval `J' = [a, b] ⊆ [0, s]` of length at most `2 h` (`h = probeH N`).  (The paper's vector
uses the hit threshold `20 d`; the file below states it with `10 d`, exactly the set `probeHits`
of `probeWindowBounds`.)
The paper considers the sample average over `j = 1, ..., N` of the four-component random vector
\[
  \left(R^{-1}\mathbf 1_{\{\exists t \in J',\ r_j(t)\le 10 d_j(t)\}},\;
        \int_{J'\cap\{r_j \ge d_j/2\}} r_j^{-2},\;
        R\int_{J'\cap\{r_j \ge d_j/2\}} r_j^{-3},\;
        \int_{J'\cap\{r_j \ge d_j\}} K(X-Y_j)\right).
\]
It proves that, for suitable universal constants `C, c > 0` and all sufficiently large `N`,
there is a measurable event of probability at least
`1 - C * exp(-c * N * R^2 * h / L)` on which the sample averages satisfy the four bounds of
Proposition `p:test`, restated (for this fixed interval) by `probeIntervalBounds` below.

The present file proves the following pieces completely:

* the general i.i.d. Bernstein reductions `bernstein_upper_tail_iid_of_mean`,
  `bernstein_two_sided_tail_iid_of_mean` and `probe_iid_tail_of_second_moment`;
* the `PhasePoint`-space versions of the four Step 2 functionals and the transfer of the
  `Ω`-based measurability lemmas via `canonicalSample`;
* the dyadic-shell machinery for `b ∈ [√R, 1]`;
* **`probeHit_probability_le`**: the `O(R^2 h)` hitting-probability estimate obtained by summing
  the grid estimate `(eq:grid)` over dyadic shells.
* **`probeSingularIntegral_le_raw_half`**: the deterministic comparison of the `{r ≥ d}` and
   `{r ≥ d/2}` domains.
* the **`20 d` hit strengthening** needed by the Step 3 vector and Step 4 transfer:
  `probeHit20Var` (with `measurable_probeHit20Var`), `probeHit20_probability_le`
  (`P{∃t, r ≤ 20d} ≤ C R² h`), `probeHit20Var_mean_and_second`,
  `probeHit20_iid_tail`, `probeHits20`, `probeHits20_card_eq_sum`,
  `sum_probeHit20Var_eq`, and `probeHit20_concentration` (the sample-average count bound).
  These require the mild extra scale conditions `R ≤ 1/4` and
  `2 R (log N)² ≤ √R`, both automatic in the paper's scale range for large `N`.
* **`probeAVar_mean_le`**: the mean bound `E A = O(h)`, via
  `CharacteristicSample.integral_probeRawIntegral_div_swap`, the phase-space density
  reduction, and the radial `r⁻²` bound `integral_phaseDensity_inv_norm_sq_le`.
  Auxiliary lemmas: `probeAVar_eq_cutIntegral`,
  `probeCutIntegrandPhase_sq_integral_le`, `ae_mem_support_phaseDensity`.

* **`probeAVar_mean_and_second`** and **`probeThirdVar_mean_and_second`** are proved:
  `E A = O(h)`, `E A^2 = O(h L)`, `E[R∫r^{-3}] = O(R L h)` and its second moment `O(h L)`.
  The proofs use the phase-space `r⁻²` bound, the dyadic shell partition `probeShell_sum_eq`,
  the per-shell ordered-impulse square `probeShell_pointwise_sq`, weighted Cauchy-Schwarz, and
  the shell expectation theorem `CharacteristicSample.integral_probeShellCutIntegrand_le`.

The remaining analytic inputs are isolated as explicit lemmas (currently with `sorry`):

* `probeFieldVar_mean_and_second`: mean agrees with `∫E` up to `O(hR)` (omitted-ball /
  velocity-splitting estimate), second moment `O(hL)`;
* `probeConcentration`: the assembly of the above into the concentration event.

The main theorem is stated in a form directly usable to build the final `probeGood` event in
the uniformity step (Step 3 of the paper), where one takes a union over a finite list of
representative probes and grid intervals.
-/

open scoped BigOperators Classical
open MeasureTheory ProbabilityTheory Set
open CoulombR3.Section1.Prob

namespace CoulombR3
namespace Section1

universe u

/-! ### General i.i.d. Bernstein reductions -/

/-- Upper-tail Bernstein inequality for an i.i.d. family with common mean `m`, in the form
needed for a sum of `N` variables: the deviation is measured on `∑ X i` and the variance is
the centered second moment divided by the number of terms. -/
lemma bernstein_upper_tail_iid_of_mean {ι Ω : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {X : ι → Ω → ℝ} {m v b t : ℝ}
    (hn : 0 < Fintype.card ι) (hv : 0 < v) (hb : 0 ≤ b)
    (hindep : iIndepFun X μ) (j : ι)
    (hident : ∀ i, IdentDistrib (X i) (X j) μ μ)
    (hcenter : μ[X j] = m)
    (hvar : ∫ ω, (X j ω - m) ^ 2 ∂μ ≤ v)
    (hbound : ∀ᵐ ω ∂μ, |X j ω - m| ≤ b)
    (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i, X i ω - (Fintype.card ι : ℝ) * m} ≤
      Real.exp (-(t ^ 2) / (2 * ((Fintype.card ι : ℝ) * v + b * t / 3))) := by
  haveI : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let Y : ι → Ω → ℝ := fun i ω => X i ω - m
  have hYindep : iIndepFun Y μ := by
    have h := hindep.comp (fun _ => fun x : ℝ => x - m)
      (fun _ => measurable_id.sub measurable_const)
    simpa [Y, Function.comp_def] using h
  have hYident : ∀ i, IdentDistrib (Y i) (Y j) μ μ := by
    intro i
    have h := (hident i).comp (u := fun x : ℝ => x - m) (by fun_prop)
    simpa [Y, Function.comp_def] using h
  have hXaemeas : AEMeasurable (X j) μ := (hident j).aemeasurable_fst
  have hYaemeas : AEMeasurable (Y j) μ :=
    hXaemeas.sub_const m
  have hintY : Integrable (Y j) μ :=
    Integrable.of_bound hYaemeas.aestronglyMeasurable b hbound
  have hintX : Integrable (X j) μ := by
    have hXeq : X j = fun ω => Y j ω + m := by
      funext ω
      simp [Y]
    rw [hXeq]
    exact hintY.add (integrable_const m)
  have hYcenter : μ[Y j] = 0 := by
    change ∫ ω, Y j ω ∂μ = 0
    have hsub : ∫ ω, Y j ω ∂μ = ∫ ω, X j ω ∂μ - ∫ ω, m ∂μ := by
      rw [show Y j = fun ω => X j ω - m from rfl, integral_sub hintX (integrable_const m)]
    rw [hsub]
    simp [hcenter]
  have hYvar : ∫ ω, (Y j ω) ^ 2 ∂μ ≤ v := by
    simpa [Y] using hvar
  have hYbound : ∀ᵐ ω ∂μ, |Y j ω| ≤ b := by
    simpa [Y] using hbound
  have hmain := bernstein_upper_tail_iid hn hv hb hYindep j hYident hYcenter hYvar hYbound ht
  have hset : {ω | t ≤ ∑ i, Y i ω} =
      {ω | t ≤ ∑ i, X i ω - (Fintype.card ι : ℝ) * m} := by
    ext ω
    simp [Y, Finset.sum_sub_distrib]
  rw [← hset]
  exact hmain

/-- Two-sided Bernstein inequality for an i.i.d. family with common mean `m`. -/
lemma bernstein_two_sided_tail_iid_of_mean {ι Ω : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {X : ι → Ω → ℝ} {m v b t : ℝ}
    (hn : 0 < Fintype.card ι) (hv : 0 < v) (hb : 0 ≤ b)
    (hindep : iIndepFun X μ) (j : ι)
    (hident : ∀ i, IdentDistrib (X i) (X j) μ μ)
    (hcenter : μ[X j] = m)
    (hvar : ∫ ω, (X j ω - m) ^ 2 ∂μ ≤ v)
    (hbound : ∀ᵐ ω ∂μ, |X j ω - m| ≤ b)
    (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i, X i ω - (Fintype.card ι : ℝ) * m|} ≤
      2 * Real.exp (-(t ^ 2) / (2 * ((Fintype.card ι : ℝ) * v + b * t / 3))) := by
  haveI : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let Y : ι → Ω → ℝ := fun i ω => X i ω - m
  have hYindep : iIndepFun Y μ := by
    have h := hindep.comp (fun _ => fun x : ℝ => x - m)
      (fun _ => measurable_id.sub measurable_const)
    simpa [Y, Function.comp_def] using h
  have hYident : ∀ i, IdentDistrib (Y i) (Y j) μ μ := by
    intro i
    have h := (hident i).comp (u := fun x : ℝ => x - m) (by fun_prop)
    simpa [Y, Function.comp_def] using h
  have hXaemeas : AEMeasurable (X j) μ := (hident j).aemeasurable_fst
  have hYaemeas : AEMeasurable (Y j) μ := hXaemeas.sub_const m
  have hintY : Integrable (Y j) μ :=
    Integrable.of_bound hYaemeas.aestronglyMeasurable b hbound
  have hintX : Integrable (X j) μ := by
    have hXeq : X j = fun ω => Y j ω + m := by
      funext ω
      simp [Y]
    rw [hXeq]
    exact hintY.add (integrable_const m)
  have hYcenter : μ[Y j] = 0 := by
    change ∫ ω, Y j ω ∂μ = 0
    have hsub : ∫ ω, Y j ω ∂μ = ∫ ω, X j ω ∂μ - ∫ ω, m ∂μ := by
      rw [show Y j = fun ω => X j ω - m from rfl, integral_sub hintX (integrable_const m)]
    rw [hsub]
    simp [hcenter]
  have hYvar : ∫ ω, (Y j ω) ^ 2 ∂μ ≤ v := by simpa [Y] using hvar
  have hYbound : ∀ᵐ ω ∂μ, |Y j ω| ≤ b := by simpa [Y] using hbound
  have hupper : μ.real {ω | t ≤ ∑ i, Y i ω} ≤
      Real.exp (-(t ^ 2) / (2 * ((Fintype.card ι : ℝ) * v + b * t / 3))) :=
    bernstein_upper_tail_iid hn hv hb hYindep j hYident hYcenter hYvar hYbound ht
  have hlower : μ.real {ω | ∑ i, Y i ω ≤ -t} ≤
      Real.exp (-(t ^ 2) / (2 * ((Fintype.card ι : ℝ) * v + b * t / 3))) := by
    let Z : ι → Ω → ℝ := fun i ω => -Y i ω
    have hZindep : iIndepFun Z μ := by
      have h := hYindep.comp (fun _ => fun x : ℝ => -x) (fun _ => measurable_neg)
      simpa [Z, Function.comp_def] using h
    have hZident : ∀ i, IdentDistrib (Z i) (Z j) μ μ := by
      intro i
      have h := (hYident i).comp (u := fun x : ℝ => -x) (by fun_prop)
      simpa [Z, Function.comp_def] using h
    have hZcenter : μ[Z j] = 0 := by
      change ∫ ω, -Y j ω ∂μ = 0
      rw [integral_neg, hYcenter, neg_zero]
    have hZvar : ∫ ω, (Z j ω) ^ 2 ∂μ ≤ v := by
      simpa [Z] using hYvar
    have hZbound : ∀ᵐ ω ∂μ, |Z j ω| ≤ b := by
      simpa [Z] using hYbound
    have h := bernstein_upper_tail_iid hn hv hb hZindep j hZident hZcenter hZvar hZbound ht
    have hset : {ω | t ≤ ∑ i, Z i ω} = {ω | ∑ i, Y i ω ≤ -t} := by
      ext ω
      have hsum : ∑ i, Z i ω = -∑ i, Y i ω := by
        simp [Z, Finset.sum_neg_distrib]
      rw [Set.mem_setOf_eq, Set.mem_setOf_eq, hsum]
      constructor <;> intro h' <;> linarith
    rw [← hset]
    exact h
  have hset : {ω | t ≤ |∑ i, X i ω - (Fintype.card ι : ℝ) * m|} =
      {ω | t ≤ ∑ i, Y i ω} ∪ {ω | ∑ i, Y i ω ≤ -t} := by
    ext ω
    have hsum : ∑ i, Y i ω = ∑ i, X i ω - (Fintype.card ι : ℝ) * m := by
      simp [Y, Finset.sum_sub_distrib]
    rw [Set.mem_setOf_eq, Set.mem_union, Set.mem_setOf_eq, Set.mem_setOf_eq, hsum]
    constructor
    · intro h'
      rcases le_total 0 (∑ i, X i ω - (Fintype.card ι : ℝ) * m) with h0 | h0
      · rw [abs_of_nonneg h0] at h'
        exact Or.inl h'
      · rw [abs_of_nonpos h0] at h'
        exact Or.inr (by linarith)
    · rintro (h' | h')
      · have h0 : 0 ≤ ∑ i, X i ω - (Fintype.card ι : ℝ) * m := le_trans ht h'
        rwa [abs_of_nonneg h0]
      · have h0 : ∑ i, X i ω - (Fintype.card ι : ℝ) * m ≤ 0 := le_trans h' (by linarith)
        rw [abs_of_nonpos h0]
        linarith
  calc μ.real {ω | t ≤ |∑ i, X i ω - (Fintype.card ι : ℝ) * m|}
      = μ.real ({ω | t ≤ ∑ i, Y i ω} ∪ {ω | ∑ i, Y i ω ≤ -t}) := by rw [hset]
    _ ≤ μ.real {ω | t ≤ ∑ i, Y i ω} + μ.real {ω | ∑ i, Y i ω ≤ -t} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(t ^ 2) / (2 * ((Fintype.card ι : ℝ) * v + b * t / 3))) +
        Real.exp (-(t ^ 2) / (2 * ((Fintype.card ι : ℝ) * v + b * t / 3))) :=
        add_le_add hupper hlower
    _ = 2 * Real.exp (-(t ^ 2) / (2 * ((Fintype.card ι : ℝ) * v + b * t / 3))) := by
        linarith

/-- The canonical one-point sample with initial law `f 0` and `Z 0 = id`.  It is used only to
transfer the `Ω`-based measurability lemmas of `ProbeMeasurable` to `PhasePoint`-based
functionals of the flow. -/
noncomputable def canonicalSample (B : VlasovBackground) :
    CharacteristicSample B 1 PhasePoint where
  P := phaseDensity (B.f 0)
  hP := B.hf_prob 0 ⟨le_rfl, B.hT.le⟩
  Z := fun _ z => z
  hZ_meas := fun _ => measurable_id
  hZ_iIndep := by
    haveI := B.hf_prob 0 ⟨le_rfl, B.hT.le⟩
    exact iIndepFun.of_subsingleton
  hZ_law := fun _ => by simp

/-- First component of the Step 2 random vector, as a function of the initial phase point: the
normalized indicator that the characteristic hits `{r ≤ 10 d}` during `J'`. -/
noncomputable def probeHitVar (B : VlasovBackground) (X X' : ℝ → R3) (R : ℝ)
    (J' : Set ℝ) (z : PhasePoint) : ℝ :=
  if (∃ t ∈ J', probeR X (fun u => (B.Φ u z).1) t ≤
      10 * probeD R X' (fun u => (B.Φ u z).2) t) then R⁻¹ else 0

/-- The `20 d` version of the first component, used by the paper's Step 3 vector and Step 4
transfer. -/
noncomputable def probeHit20Var (B : VlasovBackground) (X X' : ℝ → R3) (R : ℝ)
    (J' : Set ℝ) (z : PhasePoint) : ℝ :=
  if (∃ t ∈ J', probeR X (fun u => (B.Φ u z).1) t ≤
      20 * probeD R X' (fun u => (B.Φ u z).2) t) then R⁻¹ else 0

/-- Second component of the Step 2 random vector, as a function of the initial phase point:
`A = ∫_{J' ∩ {r ≥ d/2}} r^{-2}`. -/
noncomputable def probeAVar (B : VlasovBackground) (X X' : ℝ → R3) (R : ℝ)
    (J' : Set ℝ) (z : PhasePoint) : ℝ :=
  probeRawIntegral X (fun u => (B.Φ u z).1)
    (J' ∩ {t | probeD R X' (fun u => (B.Φ u z).2) t / 2 ≤
      probeR X (fun u => (B.Φ u z).1) t}) 2

/-- Third component of the Step 2 random vector, as a function of the initial phase point:
`R ∫_{J' ∩ {r ≥ d/2}} r^{-3}`. -/
noncomputable def probeThirdVar (B : VlasovBackground) (X X' : ℝ → R3) (R : ℝ)
    (J' : Set ℝ) (z : PhasePoint) : ℝ :=
  R * probeRawIntegral X (fun u => (B.Φ u z).1)
    (J' ∩ {t | probeD R X' (fun u => (B.Φ u z).2) t / 2 ≤
      probeR X (fun u => (B.Φ u z).1) t}) 3

/-- Fourth component of the Step 2 random vector, as a function of the initial phase point:
`∫_{J' ∩ {r ≥ d}} K(X - Y)`. -/
noncomputable def probeFieldVar (B : VlasovBackground) (X X' : ℝ → R3) (R : ℝ)
    (J' : Set ℝ) (z : PhasePoint) : R3 :=
  probeFieldIntegral X X' (fun u => (B.Φ u z).1) (fun u => (B.Φ u z).2) R J'

lemma measurable_probeHitVar (B : VlasovBackground) (X X' : ℝ → R3) (R : ℝ)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T) (hR : 0 < R)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun z : PhasePoint => probeHitVar B X X' R (Icc a b) z) := by
  have hset := measurableSet_probeHit (canonicalSample B) X X' R (0 : Fin 1)
    hab hsub hR hX hX'
  have hset' : MeasurableSet {z : PhasePoint |
      ∃ t ∈ Icc a b, probeR X (fun u => (B.Φ u z).1) t ≤
        10 * probeD R X' (fun u => (B.Φ u z).2) t} := by
    simpa [canonicalSample, CharacteristicSample.Y, CharacteristicSample.U] using hset
  unfold probeHitVar
  exact Measurable.ite hset' measurable_const measurable_const

lemma measurable_probeAVar (B : VlasovBackground) (X X' : ℝ → R3) (R : ℝ)
    {a b : ℝ} (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun z : PhasePoint => probeAVar B X X' R (Icc a b) z) := by
  have h := measurable_probeRawIntegral_singleDomain (canonicalSample B) X X' (0 : Fin 1)
    R 2 hX hX'
  simpa [probeAVar, canonicalSample, CharacteristicSample.Y, CharacteristicSample.U] using h

lemma measurable_probeThirdVar (B : VlasovBackground) (X X' : ℝ → R3) (R : ℝ)
    {a b : ℝ} (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun z : PhasePoint => probeThirdVar B X X' R (Icc a b) z) := by
  have h := measurable_probeRawIntegral_singleDomain (canonicalSample B) X X' (0 : Fin 1)
    R 3 hX hX'
  have h' : Measurable (fun z : PhasePoint =>
      probeRawIntegral X (fun u => (B.Φ u z).1)
        (Icc a b ∩ {t | probeD R X' (fun u => (B.Φ u z).2) t / 2 ≤
          probeR X (fun u => (B.Φ u z).1) t}) 3) := by
    simpa [canonicalSample, CharacteristicSample.Y, CharacteristicSample.U] using h
  unfold probeThirdVar
  exact measurable_const.mul h'

lemma measurable_probeFieldVar (B : VlasovBackground) (X X' : ℝ → R3) (R : ℝ)
    {a b : ℝ} (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun z : PhasePoint => probeFieldVar B X X' R (Icc a b) z) := by
  have h := measurable_probeFieldIntegral (canonicalSample B) X X' (0 : Fin 1) R hX hX'
  simpa [probeFieldVar, canonicalSample, CharacteristicSample.Y, CharacteristicSample.U] using h

/-- Joint measurability of the signed hit function
`(t,ω) ↦ probeR X (Y_j(·,ω)) t - c * probeD R X' (U_j(·,ω)) t`, restricted to `[a,b]`. -/
lemma measurable_probeHitFunction_restrict_const
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (R : ℝ) (j : Fin N) (c : ℝ)
    {a b : ℝ} (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun p : ℝ × Ω =>
      if p.1 ∈ Icc a b then
        probeR X (fun u => S.Y j u p.2) p.1 -
          c * probeD R X' (fun u => S.U j u p.2) p.1
      else 0) := by
  have hA := measurable_probeR_joint_restrict S X hX j
  have hD := measurable_probeD_joint_restrict S R X' hX' j
  have h : Measurable (fun p : ℝ × Ω =>
      (if p.1 ∈ Icc a b then probeR X (fun u => S.Y j u p.2) p.1 else 0) -
        c * (if p.1 ∈ Icc a b then probeD R X' (fun u => S.U j u p.2) p.1 else 0)) :=
    hA.sub (hD.const_mul c)
  have hEq : (fun p : ℝ × Ω =>
        if p.1 ∈ Icc a b then
          probeR X (fun u => S.Y j u p.2) p.1 -
            c * probeD R X' (fun u => S.U j u p.2) p.1
        else 0) =
      fun p : ℝ × Ω =>
        (if p.1 ∈ Icc a b then probeR X (fun u => S.Y j u p.2) p.1 else 0) -
          c * (if p.1 ∈ Icc a b then probeD R X' (fun u => S.U j u p.2) p.1 else 0) := by
    funext p
    by_cases hp : p.1 ∈ Icc a b <;> simp [hp]
  rw [hEq]
  exact h

/-- **Measurability of the general-threshold hit event.**  For a closed interval
`[a,b] ⊆ [0,T]`, a fixed characteristic `j`, deterministic probe paths `X, X'` continuous on
`[a,b]`, and any threshold multiplier `c`, the event that `probeR ≤ c * probeD` at some time of
`[a,b]` is measurable. -/
theorem measurableSet_probeHit_const
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (R : ℝ) (j : Fin N) (c : ℝ)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T) (hR : 0 < R)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    MeasurableSet {ω : Ω | ∃ t ∈ Icc a b,
      probeR X (fun u => S.Y j u ω) t ≤ c * probeD R X' (fun u => S.U j u ω) t} := by
  let f : ℝ → Ω → ℝ := fun t ω =>
    probeR X (fun u => S.Y j u ω) t - c * probeD R X' (fun u => S.U j u ω) t
  have hEvent : {ω : Ω | ∃ t ∈ Icc a b,
        probeR X (fun u => S.Y j u ω) t ≤ c * probeD R X' (fun u => S.U j u ω) t} =
      {ω : Ω | ∃ t ∈ Icc a b, f t ω ≤ 0} := by
    ext ω
    constructor <;> rintro ⟨t, ht, hle⟩ <;> refine ⟨t, ht, ?_⟩
    · simp only [f] at hle ⊢
      linarith
    · simp only [f] at hle ⊢
      linarith
  rw [hEvent]
  rcases lt_or_eq_of_le hab with hlt | hEq
  · have hcont : ∀ ω, ContinuousOn (fun t => f t ω) (Icc a b) := by
      intro ω
      have hYcont : ContinuousOn (fun t => S.Y j t ω) (Icc a b) :=
        (S.continuousOn_Y j ω).mono hsub
      have hUcont : ContinuousOn (fun t => S.U j t ω) (Icc a b) :=
        (S.continuousOn_U j ω).mono hsub
      have hRcont := continuousOn_probeR hX hYcont
      have hDcont := continuousOn_probeD (R := R) hR hX' hUcont
      have hsub' := hRcont.sub ((continuousOn_const (c := c)).mul hDcont)
      convert hsub' using 1
    have hset : {ω : Ω | ∃ t ∈ Icc a b, f t ω ≤ 0} =
        {ω : Ω | (⨅ q : {q : ℚ // (q : ℝ) ∈ Icc a b}, f (q : ℝ) ω) ≤ 0} := by
      ext ω
      exact exists_le_iff_iInf_rat_le hlt (hcont ω) 0
    rw [hset]
    have hFmeas : Measurable (fun p : ℝ × Ω =>
        if p.1 ∈ Icc a b then
          probeR X (fun u => S.Y j u p.2) p.1 -
            c * probeD R X' (fun u => S.U j u p.2) p.1
        else 0) := measurable_probeHitFunction_restrict_const S X X' R j c hX hX'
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
      have hsub2 : Measurable (fun ω : Ω =>
          probeR (extendByZero X a b) (fun u => S.Y j u ω) (q : ℝ) -
            c * probeD R (extendByZero X' a b) (fun u => S.U j u ω) (q : ℝ)) :=
        h1.sub (h2.const_mul c)
      convert hsub2 using 1
      funext ω
      have hqmem : (q : ℝ) ∈ Icc a b := q.2
      simp [f, probeR, probeD, probeB, extendByZero_eq hqmem]
    have hgmeas : Measurable (fun ω : Ω =>
        ⨅ q : {q : ℚ // (q : ℝ) ∈ Icc a b}, f (q : ℝ) ω) :=
      Measurable.iInf hMeasQ
    exact measurableSet_le hgmeas measurable_const
  · have hset : {ω : Ω | ∃ t ∈ Icc a b, f t ω ≤ 0} = {ω : Ω | f b ω ≤ 0} := by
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
        ((S.measurable_probeD R X' j b).const_mul c)
    exact measurableSet_le hfmeas measurable_const

lemma measurable_probeHit20Var (B : VlasovBackground) (X X' : ℝ → R3) (R : ℝ)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T) (hR : 0 < R)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun z : PhasePoint => probeHit20Var B X X' R (Icc a b) z) := by
  have hset := measurableSet_probeHit_const (canonicalSample B) X X' R (0 : Fin 1)
    (20 : ℝ) hab hsub hR hX hX'
  have hset' : MeasurableSet {z : PhasePoint |
      ∃ t ∈ Icc a b, probeR X (fun u => (B.Φ u z).1) t ≤
        20 * probeD R X' (fun u => (B.Φ u z).2) t} := by
    simpa [canonicalSample, CharacteristicSample.Y, CharacteristicSample.U] using hset
  unfold probeHit20Var
  exact Measurable.ite hset' measurable_const measurable_const

/-- Two-sided Bernstein bound for a scalar functional of the initial phase point, assuming only a
second-moment bound and a deterministic boundedness bound.  The mean is left as the actual
integral; the deviation is measured on the sum over `j : Fin N`. -/
lemma probe_iid_tail_of_second_moment {B : VlasovBackground} {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (S : CharacteristicSample B N Ω) {g : PhasePoint → ℝ}
    (hg : Measurable g) (j0 : Fin N) {v Bnd t : ℝ} (hN : 0 < N) (hv : 0 < v) (hBnd : 0 ≤ Bnd)
    (hsec : ∫ ω, (g (S.Z j0 ω)) ^ 2 ∂S.P ≤ v)
    (hbound : ∀ᵐ ω ∂S.P, |g (S.Z j0 ω)| ≤ Bnd)
    (ht : 0 ≤ t) :
    S.P.real {ω : Ω | t ≤ |∑ j : Fin N, g (S.Z j ω) -
        (N : ℝ) * (S.P[fun ω => g (S.Z j0 ω)])|} ≤
      2 * Real.exp (-(t ^ 2) / (2 * ((N : ℝ) * v + (2 * Bnd) * t / 3))) := by
  haveI : IsProbabilityMeasure S.P := S.hP
  let X : Fin N → Ω → ℝ := fun j ω => g (S.Z j ω)
  have hXmeas : ∀ j : Fin N, Measurable (X j) := fun j => hg.comp (S.hZ_meas j)
  have hindep : iIndepFun X S.P := by
    simpa [X, Function.comp_def] using S.iIndepFun_comp g hg
  have hident : ∀ i : Fin N, IdentDistrib (X i) (X j0) S.P S.P := by
    intro i
    simpa [X, Function.comp_def] using S.identDistrib_comp g hg i j0
  let m : ℝ := S.P[fun ω => g (S.Z j0 ω)]
  have hcenter : S.P[X j0] = m := rfl
  have hvar : ∫ ω, (X j0 ω - m) ^ 2 ∂S.P ≤ v := by
    have hvar_eq : ∫ ω, (X j0 ω - m) ^ 2 ∂S.P = variance (X j0) S.P := by
      rw [variance_eq_integral (hXmeas j0).aemeasurable]
    rw [hvar_eq]
    have h := variance_le_expectation_sq (μ := S.P) (X := X j0)
      (hXmeas j0).aestronglyMeasurable
    have hsq : S.P[(X j0) ^ 2] = ∫ ω, (X j0 ω) ^ 2 ∂S.P := rfl
    rw [hsq] at h
    refine h.trans ?_
    simpa [X] using hsec
  have hbound' : ∀ᵐ ω ∂S.P, |X j0 ω - m| ≤ 2 * Bnd := by
    have habs_int : |∫ ω, X j0 ω ∂S.P| ≤ ∫ ω, |X j0 ω| ∂S.P :=
      abs_integral_le_integral_abs
    have hint_abs : Integrable (fun ω => |X j0 ω|) S.P := by
      refine Integrable.of_bound (hXmeas j0).abs.aestronglyMeasurable Bnd ?_
      filter_upwards [hbound] with ω hω
      simpa [X, Real.norm_eq_abs] using hω
    have hm_abs : |m| ≤ Bnd := by
      calc |m| = |∫ ω, X j0 ω ∂S.P| := rfl
        _ ≤ ∫ ω, |X j0 ω| ∂S.P := habs_int
        _ ≤ ∫ _ω, Bnd ∂S.P :=
            integral_mono_ae hint_abs (integrable_const Bnd)
              (by filter_upwards [hbound] with ω hω; simpa [X] using hω)
        _ = Bnd := by simp
    filter_upwards [hbound] with ω hω
    have hX : |X j0 ω| ≤ Bnd := by simpa [X] using hω
    calc |X j0 ω - m| ≤ |X j0 ω| + |m| := abs_sub _ _
      _ ≤ Bnd + Bnd := add_le_add hX hm_abs
      _ = 2 * Bnd := by ring
  have htail := bernstein_two_sided_tail_iid_of_mean (μ := S.P) (X := X) (m := m) (v := v)
    (b := 2 * Bnd) (t := t) (by simpa using hN) hv (by positivity) hindep j0 hident
    hcenter hvar hbound' ht
  simpa [X, m, Fintype.card_fin] using htail

/-! ### Dyadic shells for the cutoff `b` -/

/-- Largest dyadic shell index used in the decomposition of `b ∈ [√R, 1]`. -/
noncomputable def probeShellK (R : ℝ) : ℕ :=
  Nat.floor (Real.logb 2 (1 / Real.sqrt R))

/-- The dyadic scale `Q = 2 ^ (-k)`. -/
noncomputable def probeShellQ (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

lemma probeShellQ_pos (k : ℕ) : 0 < probeShellQ k := by
  unfold probeShellQ
  positivity

lemma probeShellQ_le_one (k : ℕ) : probeShellQ k ≤ 1 := by
  unfold probeShellQ
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma probeShellQ_succ (k : ℕ) : probeShellQ (k + 1) = probeShellQ k / 2 := by
  unfold probeShellQ
  rw [pow_succ]
  ring

lemma probeShellK_Q_ge {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) :
    Real.sqrt R ≤ probeShellQ (probeShellK R) := by
  unfold probeShellK probeShellQ
  have hsqrtpos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
  have hx_nonneg : 0 ≤ Real.logb 2 (1 / Real.sqrt R) := by
    have hx_ge1 : 1 ≤ 1 / Real.sqrt R := by
      rw [one_le_div hsqrtpos]
      exact Real.sqrt_le_one.mpr hR1
    exact Real.logb_nonneg (b := 2) (by norm_num : (1 : ℝ) < 2) hx_ge1
  have hfloor_le : (Nat.floor (Real.logb 2 (1 / Real.sqrt R)) : ℝ) ≤
      Real.logb 2 (1 / Real.sqrt R) := Nat.floor_le hx_nonneg
  have hpow : (2 : ℝ) ^ (Nat.floor (Real.logb 2 (1 / Real.sqrt R)) : ℝ) ≤
      (2 : ℝ) ^ (Real.logb 2 (1 / Real.sqrt R)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by exact_mod_cast hfloor_le)
  rw [Real.rpow_natCast,
    Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hsqrtpos)] at hpow
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ Nat.floor (Real.logb 2 (1 / Real.sqrt R)) := by
    positivity
  have hinv : (1 / Real.sqrt R)⁻¹ ≤ ((2 : ℝ) ^
      Nat.floor (Real.logb 2 (1 / Real.sqrt R)))⁻¹ :=
    inv_anti₀ hpos2 hpow
  have hsqrtinv : (1 / Real.sqrt R)⁻¹ = Real.sqrt R := by
    rw [one_div, inv_inv]
  have hpowinv : ((2 : ℝ) ^ Nat.floor (Real.logb 2 (1 / Real.sqrt R)))⁻¹ =
      probeShellQ (probeShellK R) := by
    unfold probeShellQ probeShellK
    rw [← inv_pow]
    norm_num
  rwa [hsqrtinv, hpowinv] at hinv

lemma probeShellK_Q_succ_lt {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) :
    probeShellQ (probeShellK R + 1) < Real.sqrt R := by
  unfold probeShellK probeShellQ
  have hsqrtpos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
  have hx_nonneg : 0 ≤ Real.logb 2 (1 / Real.sqrt R) := by
    have hx_ge1 : 1 ≤ 1 / Real.sqrt R := by
      rw [one_le_div hsqrtpos]
      exact Real.sqrt_le_one.mpr hR1
    exact Real.logb_nonneg (b := 2) (by norm_num : (1 : ℝ) < 2) hx_ge1
  have hlt : Real.logb 2 (1 / Real.sqrt R) <
      (Nat.floor (Real.logb 2 (1 / Real.sqrt R)) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hpow : (2 : ℝ) ^ (Real.logb 2 (1 / Real.sqrt R)) <
      (2 : ℝ) ^ ((Nat.floor (Real.logb 2 (1 / Real.sqrt R)) : ℝ) + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
  rw [Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hsqrtpos),
    show ((Nat.floor (Real.logb 2 (1 / Real.sqrt R)) : ℝ) + 1) =
      ((Nat.floor (Real.logb 2 (1 / Real.sqrt R)) + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast] at hpow
  let e : ℝ := (2 : ℝ) ^ (Nat.floor (Real.logb 2 (1 / Real.sqrt R)) + 1)
  have hepos : 0 < e := by
    dsimp [e]
    positivity
  have hinv : e⁻¹ < (1 / Real.sqrt R)⁻¹ :=
    inv_strictAnti₀ (one_div_pos.mpr hsqrtpos) hpow
  have he_inv : e⁻¹ = probeShellQ (probeShellK R + 1) := by
    dsimp [e, probeShellQ, probeShellK]
    rw [← inv_pow]
    rw [show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num]
  have hinv' : probeShellQ (probeShellK R + 1) < (1 / Real.sqrt R)⁻¹ := by
    simpa [he_inv] using hinv
  have hsqrtinv : (1 / Real.sqrt R)⁻¹ = Real.sqrt R := by
    rw [one_div, inv_inv]
  rwa [hsqrtinv] at hinv'

lemma probeShell_cover {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) :
    ∀ b ∈ Icc (Real.sqrt R) 1, ∃ k ≤ probeShellK R,
      probeShellQ (k + 1) < b ∧ b ≤ probeShellQ k := by
  intro b hb
  have hK := probeShellK_Q_ge hR0 hR1
  have hKsucc := probeShellK_Q_succ_lt hR0 hR1
  have hExist : ∃ n : ℕ, probeShellQ (n + 1) < b :=
    ⟨probeShellK R, lt_of_lt_of_le hKsucc hb.1⟩
  refine ⟨Nat.find hExist,
    Nat.find_min' hExist (m := probeShellK R) (lt_of_lt_of_le hKsucc hb.1),
    Nat.find_spec hExist, ?_⟩
  by_cases hk0 : Nat.find hExist = 0
  · rw [hk0]
    have hQ0 : probeShellQ 0 = 1 := by simp [probeShellQ]
    rw [hQ0]
    exact hb.2
  · have hkpos : 0 < Nat.find hExist := Nat.pos_of_ne_zero hk0
    have hlt : Nat.find hExist - 1 < Nat.find hExist := Nat.sub_one_lt hk0
    have hnot : ¬ probeShellQ (Nat.find hExist - 1 + 1) < b :=
      Nat.find_min hExist hlt
    rw [Nat.sub_add_cancel hkpos] at hnot
    exact not_lt.mp hnot

private lemma probeSumRangeTwoPow (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 : ℝ) ^ k = (2 : ℝ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

private lemma probeSumRangeHalfPow (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
  rw [h]
  have hnn : 0 ≤ 2 * (1 / 2 : ℝ) ^ n := by positivity
  linarith

private lemma probeShellQ_inv (k : ℕ) :
    (probeShellQ k)⁻¹ = (2 : ℝ) ^ k := by
  unfold probeShellQ
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, inv_inv]

private lemma probeShellK_le_inv_sqrt {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) :
    (probeShellK R : ℝ) ≤ 1 / Real.sqrt R := by
  have hsqrtpos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
  have hinv : (probeShellQ (probeShellK R))⁻¹ ≤ (Real.sqrt R)⁻¹ :=
    inv_anti₀ hsqrtpos (probeShellK_Q_ge hR0 hR1)
  rw [probeShellQ_inv] at hinv
  rw [← one_div] at hinv
  have hcast : (probeShellK R : ℝ) ≤ (2 : ℝ) ^ (probeShellK R) := by
    have hnat : probeShellK R ≤ 2 ^ probeShellK R := (Nat.lt_two_pow_self).le
    exact_mod_cast hnat
  exact hcast.trans hinv

private lemma two_pow_probeShellK_le {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) :
    (2 : ℝ) ^ (probeShellK R) ≤ 1 / Real.sqrt R := by
  have hsqrtpos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
  have hinv : (probeShellQ (probeShellK R))⁻¹ ≤ (Real.sqrt R)⁻¹ :=
    inv_anti₀ hsqrtpos (probeShellK_Q_ge hR0 hR1)
  rw [probeShellQ_inv, ← one_div] at hinv
  exact hinv

/-- **The hitting probability is `O(R^2 h)`.**  This is the sum of the grid estimate `(eq:grid)`
over the dyadic shells `Q = 2^{-k}` covering `b ∈ [√R, 1]`.  It controls the first component of
the Step 2 random vector. -/
lemma probeHit_probability_le (B : VlasovBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        R * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt R →
        0 ≤ s → s ≤ B.T →
        ∀ {k : ℕ} (TG : TestGroup k) (i : Fin k),
          IsProbeMember B N k_star R s TG i →
          ∀ (j : Fin N) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
          S.P.real {ω : Ω | ∃ t ∈ Icc a b,
              probeR (TG.x i) (fun u => S.Y j u ω) t ≤
                10 * probeD R (TG.v i) (fun u => S.U j u ω) t} ≤
            C * R ^ 2 * probeH N := by
  obtain ⟨Cgrid, hCgrid_pos, hgrid⟩ := probeGrid_hitting_probability B k_star
  refine ⟨Cgrid * 8000 * 8, by positivity, ?_⟩
  intro N hN Ω _ S R s hR0 hR1 hRlow hRL h0s hsB k TG i hIs j a b h0a hab hbs hlen
  have hNge1 : 1 < N := by omega
  haveI : IsProbabilityMeasure S.P := S.hP
  have hsqrtpos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
  have hLge1 : 1 ≤ Real.log (N : ℝ) := by
    have hExp : Real.exp 1 < (N : ℝ) := by
      have h1 := Real.exp_one_lt_d9
      have hN' : (256 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    exact le_of_lt ((Real.lt_log_iff_exp_lt (show (0 : ℝ) < (N : ℝ) by positivity)).mpr hExp)
  have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hLge1
  have hsqrt_le_h : Real.sqrt R ≤ probeH N := by
    have h1 : Real.sqrt R * (Real.log (N : ℝ)) ^ 2 ≤ 1 := by
      have h2 : (Real.sqrt R * (Real.log (N : ℝ)) ^ 2) * Real.sqrt R ≤
          1 * Real.sqrt R := by
        calc (Real.sqrt R * (Real.log (N : ℝ)) ^ 2) * Real.sqrt R =
              (Real.sqrt R * Real.sqrt R) * (Real.log (N : ℝ)) ^ 2 := by ring
          _ = R * (Real.log (N : ℝ)) ^ 2 := by rw [Real.mul_self_sqrt hR0.le]
          _ ≤ Real.sqrt R := hRL
          _ = 1 * Real.sqrt R := by ring
      exact le_of_mul_le_mul_right h2 hsqrtpos
    have hsqrt_le_inv : Real.sqrt R ≤ 1 / (Real.log (N : ℝ)) ^ 2 :=
      (le_div_iff₀ (pow_pos hLpos 2)).mpr h1
    have hpow_le : (Real.log (N : ℝ)) ^ (4 / 5 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le hLge1 (show (4 / 5 : ℝ) ≤ 2 by norm_num)
      simpa [Real.rpow_two] using h
    have h_inv_le : 1 / (Real.log (N : ℝ)) ^ 2 ≤ probeH N := by
      have h1' : ((Real.log (N : ℝ)) ^ 2)⁻¹ ≤
          ((Real.log (N : ℝ)) ^ (4 / 5 : ℝ))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hLpos _) hpow_le
      have h2' : ((Real.log (N : ℝ)) ^ (4 / 5 : ℝ))⁻¹ = probeH N := by
        unfold probeH probeLog
        rw [Real.rpow_neg hLpos.le]
      simpa [one_div, h2'] using h1'
    exact hsqrt_le_inv.trans h_inv_le
  have hh_le_one : probeH N ≤ 1 := by
    unfold probeH
    have h := Real.rpow_le_rpow_of_exponent_le hLge1
      (show (-(4 / 5 : ℝ)) ≤ 0 by norm_num)
    simpa [probeLog] using h
  have hR_le_h : R ≤ probeH N := by
    calc R = (Real.sqrt R) ^ 2 := (Real.sq_sqrt hR0.le).symm
      _ ≤ (probeH N) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg R) hsqrt_le_h 2
      _ ≤ probeH N := by nlinarith [probeH_pos hNge1, hh_le_one]
  have hQK_ge := probeShellK_Q_ge hR0 hR1
  have hQKsucc_lt := probeShellK_Q_succ_lt hR0 hR1
  have hcover := probeShell_cover hR0 hR1
  let Hk : ℕ → Set Ω := fun k => {ω : Ω | ∃ t ∈ Icc a b,
      probeShellQ (k + 1) < probeB R (TG.v i) (fun u => S.U j u ω) t ∧
      probeB R (TG.v i) (fun u => S.U j u ω) t ≤ probeShellQ k ∧
      probeR (TG.x i) (fun u => S.Y j u ω) t ≤ 20 * R / probeShellQ k}
  have hsub : {ω : Ω | ∃ t ∈ Icc a b,
        probeR (TG.x i) (fun u => S.Y j u ω) t ≤
          10 * probeD R (TG.v i) (fun u => S.U j u ω) t} ⊆
      ⋃ k ∈ Finset.range (probeShellK R + 1), Hk k := by
    intro ω hω
    obtain ⟨t, ht, hr⟩ := hω
    have hbt_ge : Real.sqrt R ≤
        probeB R (TG.v i) (fun u => S.U j u ω) t :=
      probeB_ge_sqrt hR1 (TG.v i) (fun u => S.U j u ω) t
    have hbt_le : probeB R (TG.v i) (fun u => S.U j u ω) t ≤ 1 :=
      probeB_le_one R (TG.v i) (fun u => S.U j u ω) t
    obtain ⟨k, hkK, hQlt, hQge⟩ := hcover _ ⟨hbt_ge, hbt_le⟩
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le hkK), ?_⟩⟩
    refine ⟨t, ht, hQlt, hQge, ?_⟩
    have hd : probeD R (TG.v i) (fun u => S.U j u ω) t =
        R / probeB R (TG.v i) (fun u => S.U j u ω) t := rfl
    rw [hd] at hr
    have hbtpos := probeB_pos hR0 (TG.v i) (fun u => S.U j u ω) t
    have hineq : 10 * (R / probeB R (TG.v i) (fun u => S.U j u ω) t) ≤
        20 * R / probeShellQ k := by
      have hRdiv : R / probeB R (TG.v i) (fun u => S.U j u ω) t ≤
          2 * R / probeShellQ k := by
        have hQhalf : probeShellQ k / 2 <
            probeB R (TG.v i) (fun u => S.U j u ω) t := by
          rwa [probeShellQ_succ] at hQlt
        rw [div_le_div_iff₀ hbtpos (probeShellQ_pos k)]
        nlinarith [hQhalf, hR0]
      have h10 := mul_le_mul_of_nonneg_left hRdiv (by norm_num : (0 : ℝ) ≤ 10)
      calc 10 * (R / probeB R (TG.v i) (fun u => S.U j u ω) t)
          ≤ 10 * (2 * R / probeShellQ k) := h10
        _ = 20 * R / probeShellQ k := by ring
    exact le_trans hr hineq
  have hHk_le : ∀ k ∈ Finset.range (probeShellK R + 1),
      S.P.real (Hk k) ≤
        Cgrid * (1 + (probeShellQ k)⁻¹ +
            probeH N * probeShellQ k / (20 * R / probeShellQ k)) *
          (probeShellQ k) ^ 3 * (20 * R / probeShellQ k) ^ 3 := by
    intro k hk
    have hkK : k ≤ probeShellK R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hQk_ge : Real.sqrt R ≤ probeShellQ k := by
      refine hQK_ge.trans ?_
      unfold probeShellQ
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hkK
    have hRQ : R * (Real.log (N : ℝ)) ^ 2 ≤ probeShellQ k := hRL.trans hQk_ge
    have hQpos := probeShellQ_pos k
    have hQle1 := probeShellQ_le_one k
    have hp_pos : 0 < 20 * R / probeShellQ k := by positivity
    have hset : Hk k = {ω : Ω | ∃ t ∈ Icc a b,
        probeShellQ k / 2 < probeB R (TG.v i) (fun u => S.U j u ω) t ∧
        probeB R (TG.v i) (fun u => S.U j u ω) t ≤ probeShellQ k ∧
        probeR (TG.x i) (fun u => S.Y j u ω) t ≤ 20 * R / probeShellQ k} := by
      ext ω
      constructor
      · rintro ⟨t, ht, hlt, hle, hr⟩
        exact ⟨t, ht, by rwa [probeShellQ_succ] at hlt, hle, hr⟩
      · rintro ⟨t, ht, hlt, hle, hr⟩
        exact ⟨t, ht, by rwa [probeShellQ_succ], hle, hr⟩
    rw [hset]
    exact hgrid hN S R s hR0 hR1 h0s hsB hRlow TG i hIs j a b h0a hab hbs hlen
      hQpos hQle1 hRQ hp_pos
  have hsum_le : S.P.real {ω : Ω | ∃ t ∈ Icc a b,
        probeR (TG.x i) (fun u => S.Y j u ω) t ≤
          10 * probeD R (TG.v i) (fun u => S.U j u ω) t} ≤
      ∑ k ∈ Finset.range (probeShellK R + 1),
        Cgrid * (1 + (probeShellQ k)⁻¹ +
            probeH N * probeShellQ k / (20 * R / probeShellQ k)) *
          (probeShellQ k) ^ 3 * (20 * R / probeShellQ k) ^ 3 := by
    calc S.P.real {ω : Ω | ∃ t ∈ Icc a b,
          probeR (TG.x i) (fun u => S.Y j u ω) t ≤
            10 * probeD R (TG.v i) (fun u => S.U j u ω) t}
        ≤ S.P.real (⋃ k ∈ Finset.range (probeShellK R + 1), Hk k) :=
          measureReal_mono (μ := S.P) hsub (measure_ne_top S.P _)
      _ ≤ ∑ k ∈ Finset.range (probeShellK R + 1), S.P.real (Hk k) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ _ := Finset.sum_le_sum hHk_le
  have hterm : ∀ k : ℕ,
      Cgrid * (1 + (probeShellQ k)⁻¹ +
          probeH N * probeShellQ k / (20 * R / probeShellQ k)) *
        (probeShellQ k) ^ 3 * (20 * R / probeShellQ k) ^ 3 =
      Cgrid * 8000 * R ^ 3 *
        (1 + (probeShellQ k)⁻¹ + probeH N * (probeShellQ k) ^ 2 / (20 * R)) := by
    intro k
    have hQpos := probeShellQ_pos k
    have hcube : (probeShellQ k) ^ 3 * (20 * R / probeShellQ k) ^ 3 = 8000 * R ^ 3 := by
      field_simp [ne_of_gt hQpos]
      ring
    have hratio : probeH N * probeShellQ k / (20 * R / probeShellQ k) =
        probeH N * (probeShellQ k) ^ 2 / (20 * R) := by
      field_simp [ne_of_gt hQpos, ne_of_gt hR0]
    rw [hratio]
    calc Cgrid * (1 + (probeShellQ k)⁻¹ + probeH N * (probeShellQ k) ^ 2 / (20 * R)) *
          (probeShellQ k) ^ 3 * (20 * R / probeShellQ k) ^ 3
        = Cgrid * (1 + (probeShellQ k)⁻¹ + probeH N * (probeShellQ k) ^ 2 / (20 * R)) *
            ((probeShellQ k) ^ 3 * (20 * R / probeShellQ k) ^ 3) := by ring
      _ = Cgrid * (1 + (probeShellQ k)⁻¹ + probeH N * (probeShellQ k) ^ 2 / (20 * R)) *
            (8000 * R ^ 3) := by rw [hcube]
      _ = Cgrid * 8000 * R ^ 3 *
            (1 + (probeShellQ k)⁻¹ + probeH N * (probeShellQ k) ^ 2 / (20 * R)) := by ring
  have hsum_bound : ∑ k ∈ Finset.range (probeShellK R + 1),
        (1 + (probeShellQ k)⁻¹ + probeH N * (probeShellQ k) ^ 2 / (20 * R))
      ≤ 3 / Real.sqrt R + 1 + probeH N / (10 * R) := by
    have hsum_one : ∑ k ∈ Finset.range (probeShellK R + 1), (1 : ℝ) =
        (probeShellK R : ℝ) + 1 := by simp
    have hsum_inv : ∑ k ∈ Finset.range (probeShellK R + 1),
        (probeShellQ k)⁻¹ ≤ 2 / Real.sqrt R := by
      simp_rw [probeShellQ_inv]
      rw [probeSumRangeTwoPow]
      have h2K := two_pow_probeShellK_le hR0 hR1
      have hpow : (2 : ℝ) ^ (probeShellK R + 1) =
          2 * (2 : ℝ) ^ (probeShellK R) := by rw [pow_succ]; ring
      rw [hpow]
      have h2K' : 2 * (2 : ℝ) ^ (probeShellK R) ≤ 2 / Real.sqrt R := by
        calc 2 * (2 : ℝ) ^ (probeShellK R) ≤ 2 * (1 / Real.sqrt R) := by gcongr
          _ = 2 / Real.sqrt R := by ring
      linarith
    have hsum_sq : ∑ k ∈ Finset.range (probeShellK R + 1),
        (probeShellQ k) ^ 2 ≤ 2 := by
      calc ∑ k ∈ Finset.range (probeShellK R + 1), (probeShellQ k) ^ 2
          ≤ ∑ k ∈ Finset.range (probeShellK R + 1), probeShellQ k := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [sq]
            exact mul_le_of_le_one_right (probeShellQ_pos k).le (probeShellQ_le_one k)
        _ ≤ 2 := probeSumRangeHalfPow (probeShellK R + 1)
    have hsum_split :
        ∑ k ∈ Finset.range (probeShellK R + 1),
          (1 + (probeShellQ k)⁻¹ + probeH N * (probeShellQ k) ^ 2 / (20 * R)) =
        (∑ k ∈ Finset.range (probeShellK R + 1), (1 : ℝ)) +
          (∑ k ∈ Finset.range (probeShellK R + 1), (probeShellQ k)⁻¹) +
          (probeH N / (20 * R)) *
            (∑ k ∈ Finset.range (probeShellK R + 1), (probeShellQ k) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsum_split, hsum_one]
    have hK := probeShellK_le_inv_sqrt hR0 hR1
    have hRatio : probeH N / (20 * R) * 2 = probeH N / (10 * R) := by
      field_simp [ne_of_gt hR0]
      ring
    have hRatio_nonneg : 0 ≤ probeH N / (20 * R) :=
      div_nonneg (probeH_pos hNge1).le (by positivity)
    have hsq_mul : probeH N / (20 * R) *
        (∑ k ∈ Finset.range (probeShellK R + 1), (probeShellQ k) ^ 2) ≤
        probeH N / (20 * R) * 2 :=
      mul_le_mul_of_nonneg_left hsum_sq hRatio_nonneg
    rw [hRatio] at hsq_mul
    have hKinv : (probeShellK R : ℝ) +
        (∑ k ∈ Finset.range (probeShellK R + 1), (probeShellQ k)⁻¹) ≤
        3 / Real.sqrt R := by
      have h := add_le_add hK hsum_inv
      have h3 : (1 / Real.sqrt R) + (2 / Real.sqrt R) = 3 / Real.sqrt R := by ring
      linarith
    calc (probeShellK R : ℝ) + 1 +
          (∑ k ∈ Finset.range (probeShellK R + 1), (probeShellQ k)⁻¹) +
          probeH N / (20 * R) *
            (∑ k ∈ Finset.range (probeShellK R + 1), (probeShellQ k) ^ 2)
        ≤ (probeShellK R : ℝ) + 1 +
          (∑ k ∈ Finset.range (probeShellK R + 1), (probeShellQ k)⁻¹) +
          probeH N / (10 * R) := by linarith [hsq_mul]
      _ ≤ 3 / Real.sqrt R + 1 + probeH N / (10 * R) := by linarith [hKinv]
  have hfinal : Cgrid * 8000 * R ^ 3 *
        (3 / Real.sqrt R + 1 + probeH N / (10 * R)) ≤
      Cgrid * 8000 * 8 * R ^ 2 * probeH N := by
    have halg : (3 / Real.sqrt R + 1 + probeH N / (10 * R)) * R ^ 3 =
        3 * R ^ 2 * Real.sqrt R + R ^ 3 + probeH N * R ^ 2 / 10 := by
      set s : ℝ := Real.sqrt R with hs
      have hspos : 0 < s := by rw [hs]; exact hsqrtpos
      have hs2 : R = s ^ 2 := by rw [hs]; exact (Real.sq_sqrt hR0.le).symm
      rw [hs2]
      field_simp [ne_of_gt hspos]
    have hR2pos : 0 ≤ R ^ 2 := by positivity
    have hbound : 3 * R ^ 2 * Real.sqrt R + R ^ 3 + probeH N * R ^ 2 / 10 ≤
        5 * R ^ 2 * probeH N := by
      have h1 : 3 * R ^ 2 * Real.sqrt R ≤ 3 * R ^ 2 * probeH N := by
        gcongr
      have h2 : R ^ 3 ≤ R ^ 2 * probeH N := by
        calc R ^ 3 = R ^ 2 * R := by ring
          _ ≤ R ^ 2 * probeH N := by gcongr
      have h3 : probeH N * R ^ 2 / 10 ≤ probeH N * R ^ 2 := by
        have : 0 ≤ probeH N * R ^ 2 :=
          mul_nonneg (probeH_pos hNge1).le (sq_nonneg R)
        nlinarith
      nlinarith
    calc Cgrid * 8000 * R ^ 3 *
          (3 / Real.sqrt R + 1 + probeH N / (10 * R))
        = Cgrid * 8000 *
            (3 * R ^ 2 * Real.sqrt R + R ^ 3 + probeH N * R ^ 2 / 10) := by
          calc Cgrid * 8000 * R ^ 3 *
              (3 / Real.sqrt R + 1 + probeH N / (10 * R))
              = Cgrid * 8000 * ((3 / Real.sqrt R + 1 + probeH N / (10 * R)) * R ^ 3) := by ring
            _ = Cgrid * 8000 *
                (3 * R ^ 2 * Real.sqrt R + R ^ 3 + probeH N * R ^ 2 / 10) := by rw [halg]
      _ ≤ Cgrid * 8000 * (5 * R ^ 2 * probeH N) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ ≤ Cgrid * 8000 * 8 * R ^ 2 * probeH N := by
          have : Cgrid * 8000 * (5 * R ^ 2 * probeH N) =
              5 * (Cgrid * 8000 * R ^ 2 * probeH N) := by ring
          rw [this]
          have hnonneg : 0 ≤ Cgrid * 8000 * R ^ 2 * probeH N :=
            mul_nonneg (mul_nonneg (mul_nonneg hCgrid_pos.le (by norm_num)) (sq_nonneg R))
              (probeH_pos hNge1).le
          nlinarith
  calc S.P.real {ω : Ω | ∃ t ∈ Icc a b,
        probeR (TG.x i) (fun u => S.Y j u ω) t ≤
          10 * probeD R (TG.v i) (fun u => S.U j u ω) t}
      ≤ ∑ k ∈ Finset.range (probeShellK R + 1),
          Cgrid * (1 + (probeShellQ k)⁻¹ +
              probeH N * probeShellQ k / (20 * R / probeShellQ k)) *
            (probeShellQ k) ^ 3 * (20 * R / probeShellQ k) ^ 3 := hsum_le
    _ = Cgrid * 8000 * R ^ 3 * ∑ k ∈ Finset.range (probeShellK R + 1),
          (1 + (probeShellQ k)⁻¹ + probeH N * (probeShellQ k) ^ 2 / (20 * R)) := by
        simp_rw [hterm, ← Finset.mul_sum]
    _ ≤ Cgrid * 8000 * R ^ 3 * (3 / Real.sqrt R + 1 + probeH N / (10 * R)) := by
        exact mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ ≤ Cgrid * 8000 * 8 * R ^ 2 * probeH N := hfinal

/-- The cutoff at scale `4 R` is at least twice the cutoff at scale `R`. -/
lemma two_mul_probeD_le_probeD_four (X' U : ℝ → R3) {R : ℝ} (hR : 0 < R) (t : ℝ) :
    2 * probeD R X' U t ≤ probeD (4 * R) X' U t := by
  have hsqrt4 : Real.sqrt (4 * R) = 2 * Real.sqrt R := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  unfold probeD probeB
  rw [hsqrt4]
  set v : ℝ := ‖X' t - U t‖
  set M : ℝ := max (Real.sqrt R) v
  have hRsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hMpos : 0 < M := lt_of_lt_of_le hRsqrt_pos (le_max_left _ _)
  have hmax2 : max (2 * Real.sqrt R) v ≤ 2 * M := by
    refine max_le ?_ ?_
    · have := le_max_left (Real.sqrt R) v
      nlinarith
    · have := le_max_right (Real.sqrt R) v
      nlinarith
  have hmin : min 1 (max (2 * Real.sqrt R) v) ≤ 2 * min 1 M := by
    rcases le_total M 1 with hM1 | hM1
    · rw [min_eq_right (a := (1 : ℝ)) (b := M) hM1]
      by_cases hM2 : M ≤ 1 / 2
      · have hmax2le1 : max (2 * Real.sqrt R) v ≤ 1 := by nlinarith
        rw [min_eq_right (a := (1 : ℝ)) (b := max (2 * Real.sqrt R) v) hmax2le1]
        nlinarith
      · have hLHS : min 1 (max (2 * Real.sqrt R) v) ≤ 1 := min_le_left _ _
        have hRHS : 1 ≤ 2 * M := by linarith
        linarith
    · have hMge1 : 1 ≤ M := hM1
      rw [min_eq_left (a := (1 : ℝ)) (b := M) hMge1]
      have hLHS := min_le_left (1 : ℝ) (max (2 * Real.sqrt R) v)
      linarith
  have hbpos : 0 < min (1 : ℝ) M := lt_min zero_lt_one hMpos
  have hb4pos : 0 < min (1 : ℝ) (max (2 * Real.sqrt R) v) := by
    refine lt_min zero_lt_one ?_
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * Real.sqrt R) (le_max_left _ _)
  rw [show 2 * (R / min (1 : ℝ) M) = (2 * R) / min (1 : ℝ) M by ring]
  rw [div_le_div_iff₀ hbpos hb4pos]
  nlinarith [hmin, hR]

/-- **The `20 d` hitting-probability estimate**, deduced from the `10 d` estimate at scale `4 R`
(using `20 d_R ≤ 10 d_{4R}`).  It requires the mild extra scale conditions
`R ≤ 1/4` and `2 R (log N)^2 ≤ √R`, both automatic in the scale range of Proposition `p:test`
for large `N`. -/
lemma probeHit20_probability_le (B : VlasovBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 / 4 →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        2 * (R * (Real.log (N : ℝ)) ^ 2) ≤ Real.sqrt R →
        0 ≤ s → s ≤ B.T →
        ∀ {k : ℕ} (TG : TestGroup k) (i : Fin k),
          IsProbeMember B N k_star R s TG i →
          ∀ (j : Fin N) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
          S.P.real {ω : Ω | ∃ t ∈ Icc a b,
              probeR (TG.x i) (fun u => S.Y j u ω) t ≤
                20 * probeD R (TG.v i) (fun u => S.U j u ω) t} ≤
            C * R ^ 2 * probeH N := by
  obtain ⟨C10, hC10_pos, h10⟩ := probeHit_probability_le B k_star
  refine ⟨16 * C10, by positivity, ?_⟩
  intro N hN Ω _ S R s hR0 hRle hRlow hRL2 h0s hsB k TG i hIs j a b h0a hab hbs hlen
  haveI : IsProbabilityMeasure S.P := S.hP
  have hsqrt4 : Real.sqrt (4 * R) = 2 * Real.sqrt R := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hR4pos : 0 < 4 * R := by positivity
  have hR4le : 4 * R ≤ 1 := by linarith
  have hR4low : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 4 * R := by
    have h4 : R ≤ 4 * R := by linarith
    exact hRlow.trans h4
  have hR4RL : (4 * R) * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt (4 * R) := by
    rw [hsqrt4]
    nlinarith [hRL2]
  have hmem4 : IsProbeMember B N k_star (4 * R) s TG i := by
    rcases hIs with ⟨hk, hnet⟩
    simp only [IsNetGroup] at hnet
    rcases hnet with ⟨hTN, hTt, hL0, hC0, hEmax, hG, hcls, hF, hg⟩
    refine ⟨hk, ?_⟩
    simp only [IsNetGroup]
    refine ⟨hTN, hTt, hL0, hC0, hEmax, hG, hcls, hF, ?_⟩
    intro i' t ht
    have hL2nn : 0 ≤ (Real.log (N : ℝ)) ^ 2 := sq_nonneg _
    have hRle4 : R ≤ 4 * R := by linarith
    have hmono := mul_le_mul_of_nonneg_right hRle4 hL2nn
    exact (hg i' t ht).trans hmono
  have h4 := h10 hN S (4 * R) s hR4pos hR4le hR4low hR4RL h0s hsB TG i hmem4
    j a b h0a hab hbs hlen
  have hsub : {ω : Ω | ∃ t ∈ Icc a b,
        probeR (TG.x i) (fun u => S.Y j u ω) t ≤
          20 * probeD R (TG.v i) (fun u => S.U j u ω) t} ⊆
      {ω : Ω | ∃ t ∈ Icc a b,
        probeR (TG.x i) (fun u => S.Y j u ω) t ≤
          10 * probeD (4 * R) (TG.v i) (fun u => S.U j u ω) t} := by
    intro ω hω
    obtain ⟨t, ht, hr⟩ := hω
    refine ⟨t, ht, ?_⟩
    have hd := two_mul_probeD_le_probeD_four (TG.v i) (fun u => S.U j u ω) hR0 t
    have h20 : 20 * probeD R (TG.v i) (fun u => S.U j u ω) t ≤
        10 * probeD (4 * R) (TG.v i) (fun u => S.U j u ω) t := by linarith
    exact le_trans hr h20
  have hmono := measureReal_mono (μ := S.P) hsub (measure_ne_top S.P _)
  have hbound : S.P.real {ω : Ω | ∃ t ∈ Icc a b,
        probeR (TG.x i) (fun u => S.Y j u ω) t ≤
          10 * probeD (4 * R) (TG.v i) (fun u => S.U j u ω) t} ≤
      C10 * (4 * R) ^ 2 * probeH N := h4
  calc S.P.real {ω : Ω | ∃ t ∈ Icc a b,
        probeR (TG.x i) (fun u => S.Y j u ω) t ≤
          20 * probeD R (TG.v i) (fun u => S.U j u ω) t}
      ≤ C10 * (4 * R) ^ 2 * probeH N := hmono.trans hbound
    _ = 16 * C10 * R ^ 2 * probeH N := by ring

/-- Integrals of the `20 d` hit functional: its mean is `R^{-1}` times the hit probability and
its second moment is `R^{-2}` times the hit probability. -/
lemma probeHit20Var_integral_eq
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (R : ℝ) (j : Fin N)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T) (hR : 0 < R)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    (∫ ω, probeHit20Var B X X' R (Icc a b) (S.Z j ω) ∂S.P =
        R⁻¹ * S.P.real {ω : Ω | ∃ t ∈ Icc a b,
          probeR X (fun u => S.Y j u ω) t ≤ 20 * probeD R X' (fun u => S.U j u ω) t}) ∧
    (∫ ω, (probeHit20Var B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P =
        (R⁻¹) ^ 2 * S.P.real {ω : Ω | ∃ t ∈ Icc a b,
          probeR X (fun u => S.Y j u ω) t ≤ 20 * probeD R X' (fun u => S.U j u ω) t}) := by
  let H : Set Ω := {ω : Ω | ∃ t ∈ Icc a b,
    probeR X (fun u => S.Y j u ω) t ≤ 20 * probeD R X' (fun u => S.U j u ω) t}
  have hHmeas : MeasurableSet H :=
    measurableSet_probeHit_const S X X' R j (20 : ℝ) hab hsub hR hX hX'
  have hval : ∀ ω : Ω, probeHit20Var B X X' R (Icc a b) (S.Z j ω) =
      if ω ∈ H then R⁻¹ else 0 := by
    intro ω
    simp [probeHit20Var, H, CharacteristicSample.Y, CharacteristicSample.U]
  have hfun1 : (fun ω => probeHit20Var B X X' R (Icc a b) (S.Z j ω)) =
      H.indicator (fun _ => R⁻¹) := by
    funext ω
    exact hval ω
  have hfun2 : (fun ω => (probeHit20Var B X X' R (Icc a b) (S.Z j ω)) ^ 2) =
      H.indicator (fun _ => (R⁻¹) ^ 2) := by
    funext ω
    rw [hval ω]
    by_cases h : ω ∈ H <;> simp [h]
  constructor
  · rw [hfun1, integral_indicator_const (R⁻¹) hHmeas]
    simp only [smul_eq_mul]
    ring
  · rw [hfun2, integral_indicator_const ((R⁻¹) ^ 2) hHmeas]
    simp only [smul_eq_mul]
    ring

/-- Mean and second moment of the `20 d` hit functional: `E = O(R h)` and
`E (X^2) = O(h)`. -/
lemma probeHit20Var_mean_and_second (B : VlasovBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 / 4 →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        2 * (R * (Real.log (N : ℝ)) ^ 2) ≤ Real.sqrt R →
        0 ≤ s → s ≤ B.T →
        ∀ {k : ℕ} (TG : TestGroup k) (i : Fin k),
          IsProbeMember B N k_star R s TG i →
          ∀ (j : Fin N) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
            (∫ ω, probeHit20Var B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω) ∂S.P ≤
                C * R * probeH N) ∧
            (∫ ω, (probeHit20Var B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P ≤
                C * probeH N) := by
  obtain ⟨C20, hC20_pos, h20⟩ := probeHit20_probability_le B k_star
  refine ⟨C20, hC20_pos, ?_⟩
  intro N hN Ω _ S R s hR0 hRle hRlow hRL2 h0s hsB k TG i hIs j a b h0a hab hbs hlen
  haveI : IsProbabilityMeasure S.P := S.hP
  rcases hIs with ⟨hk, hnet⟩
  have hIs' : IsProbeMember B N k_star R s TG i := ⟨hk, hnet⟩
  simp only [IsNetGroup] at hnet
  rcases hnet with ⟨hTN, hTt, hL0, hC0, hEmax, hG, hcls, hF, hg⟩
  have hXcont : ContinuousOn (TG.x i) (Icc a b) := by
    have h : ContinuousOn (TG.x i) (Icc (0 : ℝ) s) := by
      simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hx_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hX'cont : ContinuousOn (TG.v i) (Icc a b) := by
    have h : ContinuousOn (TG.v i) (Icc (0 : ℝ) s) := by
      simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hv_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hsub : Icc a b ⊆ Icc (0 : ℝ) B.T :=
    fun t ht => ⟨h0a.trans ht.1, (ht.2.trans hbs).trans hsB⟩
  let H : Set Ω := {ω : Ω | ∃ t ∈ Icc a b,
    probeR (TG.x i) (fun u => S.Y j u ω) t ≤
      20 * probeD R (TG.v i) (fun u => S.U j u ω) t}
  have hint := probeHit20Var_integral_eq S (TG.x i) (TG.v i) R j hab hsub hR0 hXcont hX'cont
  have hprob := h20 hN S R s hR0 hRle hRlow hRL2 h0s hsB TG i hIs' j a b h0a hab hbs hlen
  constructor
  · have h1 : (∫ ω, probeHit20Var B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω) ∂S.P) =
        R⁻¹ * S.P.real H := by simpa [H] using hint.1
    rw [h1]
    calc R⁻¹ * S.P.real H ≤ R⁻¹ * (C20 * R ^ 2 * probeH N) :=
          mul_le_mul_of_nonneg_left hprob (by positivity)
      _ = C20 * R * probeH N := by
          field_simp [ne_of_gt hR0]
  · have h2 : (∫ ω, (probeHit20Var B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P) =
        (R⁻¹) ^ 2 * S.P.real H := by simpa [H] using hint.2
    rw [h2]
    calc (R⁻¹) ^ 2 * S.P.real H ≤ (R⁻¹) ^ 2 * (C20 * R ^ 2 * probeH N) :=
          mul_le_mul_of_nonneg_left hprob (by positivity)
      _ = C20 * probeH N := by
          field_simp [ne_of_gt hR0]

private lemma probeLog_ge_one {N : ℕ} (hN : 256 ≤ N) : 1 ≤ probeLog N := by
  have hExp : Real.exp 1 < (N : ℝ) := by
    have h1 := Real.exp_one_lt_d9
    have hN' : (256 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlog : 1 ≤ Real.log (N : ℝ) :=
    le_of_lt ((Real.lt_log_iff_exp_lt (show (0 : ℝ) < (N : ℝ) by positivity)).mpr hExp)
  simpa [probeLog] using hlog

/-- **i.i.d. Bernstein tail for the `20 d` hit functional.**  The deviation is measured on the
sum of `N` copies at `t = N R h`; the variance bound is `C h` and the deterministic bound is
`R⁻¹`. -/
lemma probeHit20_iid_tail (B : VlasovBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 / 4 →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        2 * (R * (Real.log (N : ℝ)) ^ 2) ≤ Real.sqrt R →
        0 ≤ s → s ≤ B.T →
        ∀ {k : ℕ} (TG : TestGroup k) (i : Fin k),
          IsProbeMember B N k_star R s TG i →
          ∀ (j0 : Fin N) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
            S.P.real {ω : Ω | (N : ℝ) * R * probeH N ≤
                |∑ j : Fin N, probeHit20Var B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω) -
                  (N : ℝ) * (S.P[fun ω =>
                    probeHit20Var B (TG.x i) (TG.v i) R (Icc a b) (S.Z j0 ω)])|} ≤
              C * Real.exp (-(c * (N : ℝ) * R ^ 2 * probeH N / probeLog N)) := by
  obtain ⟨C20, hC20_pos, h20⟩ := probeHit20Var_mean_and_second B k_star
  let c0 : ℝ := 1 / (2 * (C20 + 2 / 3))
  have hc0_pos : 0 < c0 := by positivity
  refine ⟨2, by norm_num, c0, hc0_pos, ?_⟩
  intro N hN Ω _ S R s hR0 hRle hRlow hRL2 h0s hsB k TG i hIs j0 a b h0a hab hbs hlen
  haveI : IsProbabilityMeasure S.P := S.hP
  have hNpos : 0 < N := by omega
  have hNge1 : 1 < N := by omega
  have hhpos : 0 < probeH N := probeH_pos hNge1
  have hLpos : 0 < probeLog N := probeLog_pos hNge1
  rcases hIs with ⟨hk, hnet⟩
  have hIs' : IsProbeMember B N k_star R s TG i := ⟨hk, hnet⟩
  simp only [IsNetGroup] at hnet
  rcases hnet with ⟨hTN, hTt, hL0, hC0, hEmax, hG, hcls, hF, hg⟩
  have hXcont : ContinuousOn (TG.x i) (Icc a b) := by
    have h : ContinuousOn (TG.x i) (Icc (0 : ℝ) s) := by
      simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hx_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hX'cont : ContinuousOn (TG.v i) (Icc a b) := by
    have h : ContinuousOn (TG.v i) (Icc (0 : ℝ) s) := by
      simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hv_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hsub : Icc a b ⊆ Icc (0 : ℝ) B.T :=
    fun t ht => ⟨h0a.trans ht.1, (ht.2.trans hbs).trans hsB⟩
  let g : PhasePoint → ℝ := probeHit20Var B (TG.x i) (TG.v i) R (Icc a b)
  have hg : Measurable g := measurable_probeHit20Var B (TG.x i) (TG.v i) R
    hab hsub hR0 hXcont hX'cont
  have hsec : ∫ ω, (g (S.Z j0 ω)) ^ 2 ∂S.P ≤ C20 * probeH N := by
    have h := (h20 hN S R s hR0 hRle hRlow hRL2 h0s hsB TG i hIs' j0 a b h0a hab hbs hlen).2
    simpa [g] using h
  have hbound : ∀ᵐ ω ∂S.P, |g (S.Z j0 ω)| ≤ R⁻¹ := by
    filter_upwards with ω
    change |(if (∃ t ∈ Icc a b,
        probeR (TG.x i) (fun u => (B.Φ u (S.Z j0 ω)).1) t ≤
          20 * probeD R (TG.v i) (fun u => (B.Φ u (S.Z j0 ω)).2) t)
      then R⁻¹ else 0)| ≤ R⁻¹
    split_ifs
    · rw [abs_of_nonneg (inv_nonneg.mpr hR0.le)]
    · rw [abs_zero]
      exact inv_nonneg.mpr hR0.le
  have htail := probe_iid_tail_of_second_moment (v := C20 * probeH N) (Bnd := R⁻¹)
    (t := (N : ℝ) * R * probeH N) S hg j0 hNpos (by positivity) (by positivity) hsec hbound
    (by positivity)
  have hexp_pos : ((N : ℝ) * R * probeH N) ^ 2 /
        (2 * ((N : ℝ) * (C20 * probeH N) +
          (2 * R⁻¹) * ((N : ℝ) * R * probeH N) / 3)) =
      c0 * (N : ℝ) * R ^ 2 * probeH N := by
    dsimp [c0]
    field_simp [ne_of_gt hR0, ne_of_gt hhpos, ne_of_gt hC20_pos]
  have hexp : -((N : ℝ) * R * probeH N) ^ 2 /
        (2 * ((N : ℝ) * (C20 * probeH N) +
          (2 * R⁻¹) * ((N : ℝ) * R * probeH N) / 3)) =
      -(c0 * (N : ℝ) * R ^ 2 * probeH N) := by
    rw [show -((N : ℝ) * R * probeH N) ^ 2 /
          (2 * ((N : ℝ) * (C20 * probeH N) +
            (2 * R⁻¹) * ((N : ℝ) * R * probeH N) / 3)) =
        -(((N : ℝ) * R * probeH N) ^ 2 /
          (2 * ((N : ℝ) * (C20 * probeH N) +
            (2 * R⁻¹) * ((N : ℝ) * R * probeH N) / 3))) by ring]
    rw [hexp_pos]
  rw [hexp] at htail
  refine htail.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hLge1 : 1 ≤ probeLog N := probeLog_ge_one hN
  have hXnn : 0 ≤ c0 * (N : ℝ) * R ^ 2 * probeH N := by positivity
  have hdiv : c0 * (N : ℝ) * R ^ 2 * probeH N / probeLog N ≤
      c0 * (N : ℝ) * R ^ 2 * probeH N := by
    rw [div_le_iff₀ hLpos]
    nlinarith [hLge1, hXnn]
  linarith

/-- The set of indices hitting `{r ≤ 20 d}` during `J'`. -/
noncomputable def probeHits20 (X X' : ℝ → R3) {N : ℕ} (Y U : Fin N → ℝ → R3) (R : ℝ)
    (J' : Set ℝ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun j : Fin N =>
    ∃ t ∈ J', probeR X (Y j) t ≤ 20 * probeD R X' (U j) t)

lemma probeHits20_card_eq_sum (X X' : ℝ → R3) {N : ℕ} (Y U : Fin N → ℝ → R3) (R : ℝ)
    (J' : Set ℝ) :
    ((probeHits20 X X' Y U R J').card : ℝ) =
      ∑ j : Fin N,
        if (∃ t ∈ J', probeR X (Y j) t ≤ 20 * probeD R X' (U j) t) then (1 : ℝ) else 0 := by
  classical
  unfold probeHits20
  rw [Finset.natCast_card_filter]

lemma sum_probeHit20Var_eq (B : VlasovBackground) (X X' : ℝ → R3) {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (S : CharacteristicSample B N Ω) (R : ℝ) (J' : Set ℝ) (ω : Ω) :
    (∑ j : Fin N, probeHit20Var B X X' R J' (S.Z j ω)) =
      R⁻¹ * ((probeHits20 X X' (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R J').card : ℝ) := by
  rw [probeHits20_card_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : ∃ t ∈ J', probeR X (fun u => S.Y j u ω) t ≤
      20 * probeD R X' (fun u => S.U j u ω) t
  · have h' : ∃ t ∈ J', probeR X (fun u => (B.Φ u (S.Z j ω)).1) t ≤
        20 * probeD R X' (fun u => (B.Φ u (S.Z j ω)).2) t := by
      simpa [CharacteristicSample.Y, CharacteristicSample.U] using h
    simp [probeHit20Var, h, h']
  · have h' : ¬ ∃ t ∈ J', probeR X (fun u => (B.Φ u (S.Z j ω)).1) t ≤
        20 * probeD R X' (fun u => (B.Φ u (S.Z j ω)).2) t := by
      intro hh
      exact h (by simpa [CharacteristicSample.Y, CharacteristicSample.U] using hh)
    simp [probeHit20Var, h, h']

/-- **Sample-average concentration for the `20 d` hit count.**  On an event of probability
`≥ 1 - C exp(-c N R² h / L)` the number of indices hitting `{r ≤ 20 d}` is at most
`C N R² h`. -/
theorem probeHit20_concentration (B : VlasovBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 / 4 →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        2 * (R * (Real.log (N : ℝ)) ^ 2) ≤ Real.sqrt R →
        0 ≤ s → s ≤ B.T →
        ∀ {k : ℕ} (TG : TestGroup k) (i : Fin k),
          IsProbeMember B N k_star R s TG i →
          ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
            ∃ E : Set Ω, MeasurableSet E ∧
              S.P.real E ≥
                1 - C * Real.exp (-(c * (N : ℝ) * R ^ 2 * probeH N / probeLog N)) ∧
              ∀ ω ∈ E,
                ((probeHits20 (TG.x i) (TG.v i) (fun j t => S.Y j t ω)
                    (fun j t => S.U j t ω) R (Icc a b)).card : ℝ) ≤
                  C * (N : ℝ) * R ^ 2 * probeH N := by
  obtain ⟨Ciid, hCiid_pos, ciid, hciid_pos, htail⟩ := probeHit20_iid_tail B k_star
  obtain ⟨Cms, hCms_pos, hms⟩ := probeHit20Var_mean_and_second B k_star
  let C : ℝ := max Ciid (Cms + 1)
  have hCpos : 0 < C := lt_of_lt_of_le hCiid_pos (le_max_left _ _)
  refine ⟨C, hCpos, ciid, hciid_pos, ?_⟩
  intro N hN Ω _ S R s hR0 hRle hRlow hRL2 h0s hsB k TG i hIs a b h0a hab hbs hlen
  haveI : IsProbabilityMeasure S.P := S.hP
  have hNpos : 0 < N := by omega
  have hNge1 : 1 < N := by omega
  let jref : Fin N := ⟨0, hNpos⟩
  let g : Fin N → Ω → ℝ := fun j ω =>
    probeHit20Var B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω)
  let m : ℝ := S.P[fun ω => g jref ω]
  let Bad : Set Ω := {ω : Ω | (N : ℝ) * R * probeH N ≤
    |∑ j : Fin N, g j ω - (N : ℝ) * m|}
  let E : Set Ω := Badᶜ
  rcases hIs with ⟨hk, hnet⟩
  have hIs' : IsProbeMember B N k_star R s TG i := ⟨hk, hnet⟩
  simp only [IsNetGroup] at hnet
  rcases hnet with ⟨hTN, hTt, hL0, hC0, hEmax, hG, hcls, hF, hg⟩
  have hXcont : ContinuousOn (TG.x i) (Icc a b) := by
    have h : ContinuousOn (TG.x i) (Icc (0 : ℝ) s) := by
      simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hx_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hX'cont : ContinuousOn (TG.v i) (Icc a b) := by
    have h : ContinuousOn (TG.v i) (Icc (0 : ℝ) s) := by
      simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hv_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hsub : Icc a b ⊆ Icc (0 : ℝ) B.T :=
    fun t ht => ⟨h0a.trans ht.1, (ht.2.trans hbs).trans hsB⟩
  have hgmeas : ∀ j : Fin N, Measurable (fun ω => g j ω) := by
    intro j
    exact (measurable_probeHit20Var B (TG.x i) (TG.v i) R hab hsub hR0 hXcont hX'cont).comp
      (S.hZ_meas j)
  have hsum_meas : Measurable (fun ω : Ω => ∑ j : Fin N, g j ω) :=
    Finset.measurable_sum Finset.univ (fun j _ => hgmeas j)
  have hBadmeas : MeasurableSet Bad := by
    have hmeas : Measurable (fun ω : Ω => |∑ j : Fin N, g j ω - (N : ℝ) * m|) :=
      (hsum_meas.sub measurable_const).abs
    exact measurableSet_le measurable_const hmeas
  have hEmeas : MeasurableSet E := hBadmeas.compl
  have hbad_bound := htail hN S R s hR0 hRle hRlow hRL2 h0s hsB TG i hIs' jref a b
    h0a hab hbs hlen
  have hPbad : S.P.real Bad ≤
      Ciid * Real.exp (-(ciid * (N : ℝ) * R ^ 2 * probeH N / probeLog N)) := by
    simpa [Bad, g, m] using hbad_bound
  have hP_E : S.P.real E ≥
      1 - C * Real.exp (-(ciid * (N : ℝ) * R ^ 2 * probeH N / probeLog N)) := by
    have hcompl := measureReal_compl (μ := S.P) hBadmeas
    have hEeq : S.P.real E = 1 - S.P.real Bad := by simpa [E] using hcompl
    rw [hEeq]
    have hExp_pos : 0 < Real.exp (-(ciid * (N : ℝ) * R ^ 2 * probeH N / probeLog N)) :=
      Real.exp_pos _
    have hCge : Ciid ≤ C := le_max_left _ _
    have hmul : Ciid * Real.exp (-(ciid * (N : ℝ) * R ^ 2 * probeH N / probeLog N)) ≤
        C * Real.exp (-(ciid * (N : ℝ) * R ^ 2 * probeH N / probeLog N)) :=
      mul_le_mul_of_nonneg_right hCge hExp_pos.le
    linarith
  refine ⟨E, hEmeas, hP_E, ?_⟩
  intro ω hω
  have hnot : ¬ ((N : ℝ) * R * probeH N ≤ |∑ j : Fin N, g j ω - (N : ℝ) * m|) := by
    simpa [E, Bad] using hω
  have hlt : |∑ j : Fin N, g j ω - (N : ℝ) * m| < (N : ℝ) * R * probeH N :=
    lt_of_not_ge hnot
  have hsum_le : ∑ j : Fin N, g j ω ≤ (N : ℝ) * m + (N : ℝ) * R * probeH N := by
    have h1 : ∑ j : Fin N, g j ω - (N : ℝ) * m ≤
        |∑ j : Fin N, g j ω - (N : ℝ) * m| := le_abs_self _
    linarith
  have hm_bound : m ≤ Cms * R * probeH N := by
    have h := (hms hN S R s hR0 hRle hRlow hRL2 h0s hsB TG i hIs' jref a b h0a hab hbs hlen).1
    simpa [m, g] using h
  have hNm : (N : ℝ) * m ≤ (N : ℝ) * (Cms * R * probeH N) :=
    mul_le_mul_of_nonneg_left hm_bound (by positivity)
  have hsum_le2 : ∑ j : Fin N, g j ω ≤
      (N : ℝ) * (Cms * R * probeH N) + (N : ℝ) * R * probeH N := by linarith
  have hcard_eq : ((probeHits20 (TG.x i) (TG.v i) (fun j t => S.Y j t ω)
      (fun j t => S.U j t ω) R (Icc a b)).card : ℝ) =
      R * ∑ j : Fin N, g j ω := by
    rw [sum_probeHit20Var_eq B (TG.x i) (TG.v i) S R (Icc a b) ω]
    field_simp [ne_of_gt hR0]
  rw [hcard_eq]
  have hCge : Cms + 1 ≤ C := le_max_right _ _
  calc R * ∑ j : Fin N, g j ω
      ≤ R * ((N : ℝ) * (Cms * R * probeH N) + (N : ℝ) * R * probeH N) :=
        mul_le_mul_of_nonneg_left hsum_le2 hR0.le
    _ = (Cms + 1) * (N : ℝ) * R ^ 2 * probeH N := by ring
    _ ≤ C * (N : ℝ) * R ^ 2 * probeH N :=
        by
          have hbase : (Cms + 1) * (N : ℝ) * R ^ 2 ≤ C * (N : ℝ) * R ^ 2 := by
            have h1 : (Cms + 1) * (N : ℝ) ≤ C * (N : ℝ) :=
              mul_le_mul_of_nonneg_right hCge (by positivity : (0 : ℝ) ≤ N)
            exact mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ R ^ 2)
          exact mul_le_mul_of_nonneg_right hbase
            (probeH_pos hNge1).le

/-- The singular integral over the smaller domain `{r ≥ d}` is at most the integral over the
larger domain `{r ≥ d/2}` used in the Step 2 variance estimates. -/
lemma probeSingularIntegral_le_raw_half
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R : ℝ) (ν : ℕ)
    {a b : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) (ω : Ω) :
    probeSingularIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) ν ≤
      probeRawIntegral X (fun t => S.Y j t ω)
        (Icc a b ∩ {t | probeD R X' (fun u => S.U j u ω) t / 2 ≤
          probeR X (fun t => S.Y j t ω) t}) ν := by
  let Y : ℝ → R3 := fun t => S.Y j t ω
  let U : ℝ → R3 := fun t => S.U j t ω
  let r : ℝ → ℝ := fun t => probeR X Y t
  let d : ℝ → ℝ := fun t => probeD R X' U t
  have hY : ContinuousOn Y (Icc a b) := (S.continuousOn_Y j ω).mono hsub
  have hU : ContinuousOn U (Icc a b) := (S.continuousOn_U j ω).mono hsub
  have hr_cont : ContinuousOn r (Icc a b) := continuousOn_probeR hX hY
  have hd_cont : ContinuousOn d (Icc a b) := continuousOn_probeD hR0 hX' hU
  let D1 : Set ℝ := Icc a b ∩ {t | d t ≤ r t}
  let D2 : Set ℝ := Icc a b ∩ {t | d t / 2 ≤ r t}
  have hsubD : D1 ⊆ D2 := by
    intro t ht
    refine ⟨ht.1, ?_⟩
    have hdpos : 0 ≤ d t := (probeD_pos hR0 X' U t).le
    exact le_trans (by linarith : d t / 2 ≤ d t) ht.2
  let r_ext : ℝ → ℝ := (Icc a b).piecewise r (fun _ : ℝ => 0)
  let d2_ext : ℝ → ℝ := (Icc a b).piecewise (fun t => d t / 2) (fun _ : ℝ => 0)
  have hr_ext_meas : Measurable r_ext := by
    dsimp [r_ext]
    exact hr_cont.measurable_piecewise (g := fun _ : ℝ => 0)
      continuousOn_const measurableSet_Icc
  have hd2_cont : ContinuousOn (fun t => d t / 2) (Icc a b) := hd_cont.div_const 2
  have hd2_ext_meas : Measurable d2_ext := by
    dsimp [d2_ext]
    exact hd2_cont.measurable_piecewise (g := fun _ : ℝ => 0)
      continuousOn_const measurableSet_Icc
  have hr_ext_eq : ∀ t ∈ Icc a b, r_ext t = r t := by
    intro t ht; simp [r_ext, ht]
  have hd2_ext_eq : ∀ t ∈ Icc a b, d2_ext t = d t / 2 := by
    intro t ht; simp [d2_ext, ht]
  have hD2meas : MeasurableSet D2 := by
    have hset : D2 = {t : ℝ | t ∈ Icc a b ∧ d2_ext t ≤ r_ext t} := by
      ext t
      constructor
      · rintro ⟨ht, hle⟩
        refine ⟨ht, ?_⟩
        rw [hd2_ext_eq t ht, hr_ext_eq t ht]
        exact hle
      · rintro ⟨ht, hle⟩
        refine ⟨ht, ?_⟩
        rw [hd2_ext_eq t ht, hr_ext_eq t ht] at hle
        exact hle
    rw [hset]
    exact measurableSet_Icc.inter (measurableSet_le hd2_ext_meas hr_ext_meas)
  let f : ℝ → ℝ := fun t => (r t ^ ν)⁻¹
  have hf_ext_meas : Measurable (fun t : ℝ => (r_ext t ^ ν)⁻¹) :=
    (hr_ext_meas.pow_const ν).inv
  have hf_ae : AEStronglyMeasurable f (volume.restrict D2) := by
    have hdecomp : f =ᵐ[volume.restrict D2] (fun t : ℝ => (r_ext t ^ ν)⁻¹) := by
      filter_upwards [ae_restrict_mem hD2meas] with t ht
      have htIcc : t ∈ Icc a b := ht.1
      simp [f, hr_ext_eq t htIcc]
    exact (aestronglyMeasurable_congr hdecomp).mpr hf_ext_meas.aestronglyMeasurable
  have hf_bound : ∀ᵐ t ∂(volume.restrict D2), ‖f t‖ ≤ (2 / R) ^ ν := by
    filter_upwards [ae_restrict_mem hD2meas] with t ht
    have htIcc : t ∈ Icc a b := ht.1
    have hd_ge : R ≤ d t := le_probeD hR0 X' U t
    have hr_ge : R / 2 ≤ r t := by
      have h1 : d t / 2 ≥ R / 2 := by linarith
      exact le_trans h1 ht.2
    have hr_nn : 0 ≤ r t := probeR_nonneg X Y t
    have hpow_ge : (R / 2) ^ ν ≤ r t ^ ν :=
      pow_le_pow_left₀ (by positivity) hr_ge ν
    have hinv_le : (r t ^ ν)⁻¹ ≤ ((R / 2) ^ ν)⁻¹ :=
      inv_anti₀ (pow_pos (by positivity) ν) hpow_ge
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr_nn ν))]
    refine hinv_le.trans ?_
    rw [div_pow, div_pow, inv_div]
  have hint : IntegrableOn f D2 := by
    have hvolIcc : volume (Icc a b) ≠ ⊤ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hD2vol : volume D2 ≠ ⊤ :=
      measure_ne_top_of_subset (fun t ht => ht.1) hvolIcc
    haveI : IsFiniteMeasure (volume.restrict D2) := by
      constructor
      rw [Measure.restrict_apply_univ]
      exact lt_top_iff_ne_top.mpr hD2vol
    exact Integrable.of_bound hf_ae ((2 / R) ^ ν) hf_bound
  have hf_nonneg : 0 ≤ᵐ[volume.restrict D2] f :=
    Filter.Eventually.of_forall fun t =>
      inv_nonneg.mpr (pow_nonneg (probeR_nonneg X Y t) ν)
  have hmono := setIntegral_mono_set (μ := volume) (f := f) (s := D1) (t := D2)
    hint hf_nonneg hsubD.eventuallySubset
  simpa [probeSingularIntegral, probeRawIntegral, D1, D2, f, r, d, Y, U] using hmono

set_option maxHeartbeats 1200000 in
/-- The `A` functional as an integral of the bounded cut integrand from `ProbeFubini`. -/
lemma probeAVar_eq_cutIntegral
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R : ℝ)
    {a b : ℝ} (hR : 0 < R) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) (ω : Ω) :
    probeAVar B X X' R (Icc a b) (S.Z j ω) =
      ∫ t in Icc a b, CharacteristicSample.probeCutIntegrand S (extendByZero X a b)
        (extendByZero X' a b) j R 2 2 (ω, t) := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  let r : ℝ → ℝ := fun t => probeR X (fun u => S.Y j u ω) t
  let d : ℝ → ℝ := fun t => probeD R X' (fun u => S.U j u ω) t
  have hY : ContinuousOn (fun t => S.Y j t ω) (Icc a b) :=
    (S.continuousOn_Y j ω).mono hsub
  have hU : ContinuousOn (fun t => S.U j t ω) (Icc a b) :=
    (S.continuousOn_U j ω).mono hsub
  have hr_cont : ContinuousOn r (Icc a b) := continuousOn_probeR hX hY
  have hd_cont : ContinuousOn d (Icc a b) := continuousOn_probeD hR hX' hU
  let D : Set ℝ := Icc a b ∩ {t | d t / 2 ≤ r t}
  let r_ext : ℝ → ℝ := (Icc a b).piecewise r (fun _ : ℝ => 0)
  let d2_ext : ℝ → ℝ := (Icc a b).piecewise (fun t => d t / 2) (fun _ : ℝ => 0)
  have hr_ext_meas : Measurable r_ext := by
    dsimp [r_ext]
    exact hr_cont.measurable_piecewise (g := fun _ : ℝ => 0)
      continuousOn_const measurableSet_Icc
  have hd2_ext_meas : Measurable d2_ext := by
    dsimp [d2_ext]
    have hd2_cont : ContinuousOn (fun t => d t / 2) (Icc a b) := hd_cont.div_const 2
    exact hd2_cont.measurable_piecewise (g := fun _ : ℝ => 0)
      continuousOn_const measurableSet_Icc
  have hr_ext_eq : ∀ t ∈ Icc a b, r_ext t = r t := by
    intro t ht; simp [r_ext, ht]
  have hd2_ext_eq : ∀ t ∈ Icc a b, d2_ext t = d t / 2 := by
    intro t ht; simp [d2_ext, ht]
  have hDmeas : MeasurableSet D := by
    have hset : D = {t : ℝ | t ∈ Icc a b ∧ d2_ext t ≤ r_ext t} := by
      ext t
      constructor
      · rintro ⟨ht, hle⟩
        refine ⟨ht, ?_⟩
        rw [hd2_ext_eq t ht, hr_ext_eq t ht]
        exact hle
      · rintro ⟨ht, hle⟩
        refine ⟨ht, ?_⟩
        rw [hd2_ext_eq t ht, hr_ext_eq t ht] at hle
        exact hle
    rw [hset]
    exact measurableSet_Icc.inter (measurableSet_le hd2_ext_meas hr_ext_meas)
  let f : ℝ → ℝ := fun t => (r t ^ 2)⁻¹
  have hcut : ∀ t ∈ Icc a b, CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t) =
      if d t / 2 ≤ r t then f t else 0 := by
    intro t ht
    have hXe_eq : Xe t = X t := extendByZero_eq (X := X) ht
    have hX'e_eq : X'e t = X' t := extendByZero_eq (X := X') ht
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t = probeR X (fun u => S.Y j u ω) t :=
      probeR_congr_point hXe_eq
    have hD_eq : probeD R X'e (fun u => S.U j u ω) t =
        probeD R X' (fun u => S.U j u ω) t := probeD_congr_point hX'e_eq
    simp [CharacteristicSample.probeCutIntegrand, r, d, f, hR_eq, hD_eq]
  have h1 : (∫ t in Icc a b, CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t)) =
      ∫ t in D, f t := by
    rw [← integral_indicator measurableSet_Icc]
    have hcongr : (Icc a b).indicator (fun t =>
          CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t)) = D.indicator f := by
      funext t
      by_cases ht : t ∈ Icc a b
      · by_cases hc : d t / 2 ≤ r t
        · simp [D, ht, hc, hcut t ht]
        · simp [D, ht, hc, hcut t ht]
      · simp [D, ht]
    rw [hcongr, integral_indicator hDmeas]
  have h3 : probeAVar B X X' R (Icc a b) (S.Z j ω) = ∫ t in D, f t := by
    simp [probeAVar, probeRawIntegral, CharacteristicSample.Y, CharacteristicSample.U, D, r, d, f]
  exact h3.trans h1.symm

lemma probeRawIntegral_eq_cutIntegral
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R : ℝ) (ν : ℕ)
    {a b : ℝ} (hR : 0 < R) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) (ω : Ω) :
    probeRawIntegral X (fun u => S.Y j u ω)
      (Icc a b ∩ {t | probeD R X' (fun u => S.U j u ω) t / 2 ≤
        probeR X (fun u => S.Y j u ω) t}) ν =
      ∫ t in Icc a b, CharacteristicSample.probeCutIntegrand S (extendByZero X a b)
        (extendByZero X' a b) j R 2 ν (ω, t) := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  let r : ℝ → ℝ := fun t => probeR X (fun u => S.Y j u ω) t
  let d : ℝ → ℝ := fun t => probeD R X' (fun u => S.U j u ω) t
  have hY : ContinuousOn (fun t => S.Y j t ω) (Icc a b) :=
    (S.continuousOn_Y j ω).mono hsub
  have hU : ContinuousOn (fun t => S.U j t ω) (Icc a b) :=
    (S.continuousOn_U j ω).mono hsub
  have hr_cont : ContinuousOn r (Icc a b) := continuousOn_probeR hX hY
  have hd_cont : ContinuousOn d (Icc a b) := continuousOn_probeD hR hX' hU
  let D : Set ℝ := Icc a b ∩ {t | d t / 2 ≤ r t}
  let r_ext : ℝ → ℝ := (Icc a b).piecewise r (fun _ : ℝ => 0)
  let d2_ext : ℝ → ℝ := (Icc a b).piecewise (fun t => d t / 2) (fun _ : ℝ => 0)
  have hr_ext_meas : Measurable r_ext := by
    dsimp [r_ext]
    exact hr_cont.measurable_piecewise (g := fun _ : ℝ => 0)
      continuousOn_const measurableSet_Icc
  have hd2_ext_meas : Measurable d2_ext := by
    dsimp [d2_ext]
    have hd2_cont : ContinuousOn (fun t => d t / 2) (Icc a b) := hd_cont.div_const 2
    exact hd2_cont.measurable_piecewise (g := fun _ : ℝ => 0)
      continuousOn_const measurableSet_Icc
  have hr_ext_eq : ∀ t ∈ Icc a b, r_ext t = r t := by
    intro t ht; simp [r_ext, ht]
  have hd2_ext_eq : ∀ t ∈ Icc a b, d2_ext t = d t / 2 := by
    intro t ht; simp [d2_ext, ht]
  have hDmeas : MeasurableSet D := by
    have hset : D = {t : ℝ | t ∈ Icc a b ∧ d2_ext t ≤ r_ext t} := by
      ext t
      constructor
      · rintro ⟨ht, hle⟩
        refine ⟨ht, ?_⟩
        rw [hd2_ext_eq t ht, hr_ext_eq t ht]
        exact hle
      · rintro ⟨ht, hle⟩
        refine ⟨ht, ?_⟩
        rw [hd2_ext_eq t ht, hr_ext_eq t ht] at hle
        exact hle
    rw [hset]
    exact measurableSet_Icc.inter (measurableSet_le hd2_ext_meas hr_ext_meas)
  let f : ℝ → ℝ := fun t => (r t ^ ν)⁻¹
  have hcut : ∀ t ∈ Icc a b, CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 ν (ω, t) =
      if d t / 2 ≤ r t then f t else 0 := by
    intro t ht
    have hXe_eq : Xe t = X t := extendByZero_eq (X := X) ht
    have hX'e_eq : X'e t = X' t := extendByZero_eq (X := X') ht
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t = probeR X (fun u => S.Y j u ω) t :=
      probeR_congr_point hXe_eq
    have hD_eq : probeD R X'e (fun u => S.U j u ω) t =
        probeD R X' (fun u => S.U j u ω) t := probeD_congr_point hX'e_eq
    simp [CharacteristicSample.probeCutIntegrand, r, d, f, hR_eq, hD_eq]
  have h1 : (∫ t in Icc a b, CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 ν (ω, t)) =
      ∫ t in D, f t := by
    rw [← integral_indicator measurableSet_Icc]
    have hcongr : (Icc a b).indicator (fun t =>
          CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 ν (ω, t)) = D.indicator f := by
      funext t
      by_cases ht : t ∈ Icc a b
      · by_cases hc : d t / 2 ≤ r t
        · simp [D, ht, hc, hcut t ht]
        · simp [D, ht, hc, hcut t ht]
      · simp [D, ht]
    rw [hcongr, integral_indicator hDmeas]
  have h3 : probeRawIntegral X (fun u => S.Y j u ω)
      (Icc a b ∩ {t | probeD R X' (fun u => S.U j u ω) t / 2 ≤
        probeR X (fun u => S.Y j u ω) t}) ν = ∫ t in D, f t := by
    simp [probeRawIntegral, CharacteristicSample.Y, CharacteristicSample.U, D, r, d, f]
  exact h3.trans h1.symm

lemma ae_mem_support_phaseDensity (B : VlasovBackground) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) B.T) :
    ∀ᵐ z ∂(phaseDensity (B.f t)), ‖z.1‖ + ‖z.2‖ ≤ B.C0 := by
  let support : Set PhasePoint := {z | ‖z.1‖ + ‖z.2‖ ≤ B.C0}
  have hs : MeasurableSet support :=
    measurableSet_le (measurable_fst.norm.add measurable_snd.norm) measurable_const
  have hzero : phaseDensity (B.f t) supportᶜ = 0 := by
    rw [phaseDensity, withDensity_apply _ hs.compl]
    refine setLIntegral_eq_zero hs.compl (fun z hz => ?_)
    have hnot : ¬ ‖z.1‖ + ‖z.2‖ ≤ B.C0 := by simpa [support] using hz
    have hft : B.f t z = 0 := by
      by_contra h
      exact hnot (B.hf_support t ht z h)
    simp [hft]
  rw [ae_iff]
  simpa [support, Set.compl_setOf, not_le] using hzero

set_option maxHeartbeats 1200000 in
/-- The one-time `r^{-2}` expectation of the cut integrand is bounded by a radial constant. -/
lemma probeCutIntegrandPhase_sq_integral_le
    (B : VlasovBackground) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T)
    (X X' : ℝ → R3) (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) :
    (∫ z, CharacteristicSample.probeCutIntegrandPhase X X' R 2 2 t z
        ∂(phaseDensity (B.f t)))
      ≤ B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) *
          (32 * unitBallVolumeR3 * (‖X t‖ + B.C0)) := by
  classical
  haveI : IsProbabilityMeasure (phaseDensity (B.f t)) := B.hf_prob t ht
  let x : R3 := X t
  let Ebig : Set PhasePoint := {z : PhasePoint | R / 2 ≤ ‖x - z.1‖ ∧
    ‖z.1‖ ≤ B.C0 ∧ ‖z.2‖ ≤ B.C0}
  let g : PhasePoint → ℝ := CharacteristicSample.probeCutIntegrandPhase X X' R 2 2 t
  let h : PhasePoint → ℝ := fun z => if ‖z.1‖ + ‖z.2‖ ≤ B.C0 then g z else 0
  have hEbig_meas : MeasurableSet Ebig := by
    have hcont1 : Continuous (fun z : PhasePoint => ‖x - z.1‖) := by fun_prop
    have hcont2 : Continuous (fun z : PhasePoint => ‖z.1‖) := by fun_prop
    have hcont3 : Continuous (fun z : PhasePoint => ‖z.2‖) := by fun_prop
    exact (measurableSet_le measurable_const hcont1.measurable).inter
      ((measurableSet_le hcont2.measurable measurable_const).inter
        (measurableSet_le hcont3.measurable measurable_const))
  have hsupp_meas : MeasurableSet {z : PhasePoint | ‖z.1‖ + ‖z.2‖ ≤ B.C0} :=
    measurableSet_le (measurable_fst.norm.add measurable_snd.norm) measurable_const
  have hg_meas : Measurable g := CharacteristicSample.measurable_probeCutIntegrandPhase X X' R 2 2 t
  have hh_meas : Measurable h := by
    have hite : h = fun z => if z ∈ {z : PhasePoint | ‖z.1‖ + ‖z.2‖ ≤ B.C0} then g z else 0 := by
      funext z; simp [h]
    rw [hite]
    exact Measurable.ite hsupp_meas hg_meas measurable_const
  have hgr_meas : Measurable (fun z : PhasePoint => (‖x - z.1‖ ^ 2)⁻¹) := by
    have h1 : Measurable (fun z : PhasePoint => ‖x - z.1‖) := by
      have : Continuous (fun z : PhasePoint => ‖x - z.1‖) := by fun_prop
      exact this.measurable
    exact (h1.pow_const 2).inv
  have hpoint : ∀ z : PhasePoint, h z ≤
      Ebig.indicator (fun z : PhasePoint => (‖x - z.1‖ ^ 2)⁻¹) z := by
    intro z
    by_cases hsup : ‖z.1‖ + ‖z.2‖ ≤ B.C0
    · have hz1 : ‖z.1‖ ≤ B.C0 :=
        le_trans (le_add_of_nonneg_right (norm_nonneg _)) hsup
      have hz2 : ‖z.2‖ ≤ B.C0 :=
        le_trans (le_add_of_nonneg_left (norm_nonneg _)) hsup
      by_cases hcond : probeD R X' (fun _ => z.2) t / 2 ≤ probeR X (fun _ => z.1) t
      · have hgval : g z = (‖x - z.1‖ ^ 2)⁻¹ := by
          simp only [g, CharacteristicSample.probeCutIntegrandPhase]
          rw [if_pos hcond]
          simp [probeR, x]
        have hdge : R ≤ probeD R X' (fun _ => z.2) t :=
          le_probeD hR X' (fun _ => z.2) t
        have hrge : R / 2 ≤ ‖x - z.1‖ := by
          have h1 : probeR X (fun _ => z.1) t = ‖x - z.1‖ := by simp [probeR, x]
          linarith
        have hmem : z ∈ Ebig := ⟨hrge, hz1, hz2⟩
        rw [Set.indicator_of_mem hmem]
        simp [h, hsup, hgval]
      · have hg0 : g z = 0 := by
          simp only [g, CharacteristicSample.probeCutIntegrandPhase]
          rw [if_neg hcond]
        have hz0 : h z = 0 := by simp [h, hsup, hg0]
        rw [hz0]
        by_cases hmem : z ∈ Ebig
        · rw [Set.indicator_of_mem hmem]
          positivity
        · rw [Set.indicator_of_notMem hmem]
    · have hz0 : h z = 0 := by simp [h, hsup]
      rw [hz0]
      by_cases hmem : z ∈ Ebig
      · rw [Set.indicator_of_mem hmem]
        positivity
      · rw [Set.indicator_of_notMem hmem]
  have hh_int : Integrable h (phaseDensity (B.f t)) := by
    refine Integrable.of_bound hh_meas.aestronglyMeasurable ((2 / R) ^ 2) ?_
    filter_upwards with z
    have hnonneg : 0 ≤ (2 / R) ^ 2 := by positivity
    by_cases hsup : ‖z.1‖ + ‖z.2‖ ≤ B.C0
    · by_cases hcond : probeD R X' (fun _ => z.2) t / 2 ≤
          probeR X (fun _ => z.1) t
      · have hval : h z = (‖x - z.1‖ ^ 2)⁻¹ := by
          rw [show h z = g z by simp [h, hsup]]
          simp only [g, CharacteristicSample.probeCutIntegrandPhase]
          rw [if_pos hcond]
          simp [probeR, x]
        rw [hval, Real.norm_of_nonneg (by positivity)]
        have hdge : R ≤ probeD R X' (fun _ => z.2) t :=
          le_probeD hR X' (fun _ => z.2) t
        have hrge : R / 2 ≤ ‖x - z.1‖ := by
          have h1 : probeR X (fun _ => z.1) t = ‖x - z.1‖ := by simp [probeR, x]
          linarith
        have hpow : (R / 2) ^ 2 ≤ ‖x - z.1‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hrge 2
        calc (‖x - z.1‖ ^ 2)⁻¹ ≤ ((R / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) hpow
          _ = (2 / R) ^ 2 := by
            field_simp [ne_of_gt hR]
      · have hval : h z = 0 := by
          rw [show h z = g z by simp [h, hsup]]
          simp only [g, CharacteristicSample.probeCutIntegrandPhase]
          rw [if_neg hcond]
        rw [hval, norm_zero]
        positivity
    · have hval : h z = 0 := by simp [h, hsup]
      rw [hval, norm_zero]
      positivity
  have hrhs_int : Integrable
      (fun z : PhasePoint => Ebig.indicator (fun z : PhasePoint => (‖x - z.1‖ ^ 2)⁻¹) z)
      (phaseDensity (B.f t)) := by
    refine Integrable.of_bound
      (hgr_meas.indicator hEbig_meas).aestronglyMeasurable ((2 / R) ^ 2) ?_
    filter_upwards with z
    by_cases hmem : z ∈ Ebig
    · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg (by positivity)]
      have hpow : (R / 2) ^ 2 ≤ ‖x - z.1‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hmem.1 2
      calc (‖x - z.1‖ ^ 2)⁻¹ ≤ ((R / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) hpow
        _ = (2 / R) ^ 2 := by
          field_simp [ne_of_gt hR]
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      positivity
  have heq : (∫ z, g z ∂(phaseDensity (B.f t))) =
      ∫ z, h z ∂(phaseDensity (B.f t)) := by
    apply integral_congr_ae
    filter_upwards [ae_mem_support_phaseDensity B ht] with z hz
    simp [h, hz]
  have hmono : (∫ z, h z ∂(phaseDensity (B.f t))) ≤
      ∫ z, Ebig.indicator (fun z : PhasePoint => (‖x - z.1‖ ^ 2)⁻¹) z
        ∂(phaseDensity (B.f t)) :=
    integral_mono hh_int hrhs_int hpoint
  have hsR : R / 2 ≤ ‖x‖ + B.C0 := by
    have h0 : (0 : ℝ) ≤ ‖x‖ := norm_nonneg _
    have hC : (1 : ℝ) ≤ B.C0 := B.hC0
    linarith
  have hrad := integral_phaseDensity_inv_norm_sq_le B ht x 0 (C0 := B.C0) (Q := B.C0)
    (s := R / 2) (by positivity) (lt_of_lt_of_le zero_lt_one B.hC0)
    (by linarith [B.hC0]) hsR
  calc (∫ z, g z ∂(phaseDensity (B.f t)))
      = ∫ z, h z ∂(phaseDensity (B.f t)) := heq
    _ ≤ ∫ z, Ebig.indicator (fun z : PhasePoint => (‖x - z.1‖ ^ 2)⁻¹) z
          ∂(phaseDensity (B.f t)) := hmono
    _ = ∫ z in Ebig, (‖x - z.1‖ ^ 2)⁻¹ ∂(phaseDensity (B.f t)) := by
        rw [integral_indicator hEbig_meas]
    _ ≤ B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) *
          (32 * unitBallVolumeR3 * (‖x‖ + B.C0)) := by
        simpa [Ebig] using hrad

set_option maxHeartbeats 1200000 in
/-- Mean bound `E A = O(h)` for the `A` functional. -/
lemma probeAVar_mean_le (B : VlasovBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        R * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt R →
        0 ≤ s → s ≤ B.T →
        ∀ {k : ℕ} (TG : TestGroup k) (i : Fin k),
          IsProbeMember B N k_star R s TG i →
          ∀ (j : Fin N) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
            (∫ ω, probeAVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω) ∂S.P) ≤
              C * probeH N := by
  obtain ⟨C_ap, hCap_pos, hGM⟩ :=
    TestGroup.lemma_1_2 k_star B.L0 1 B.C0 B.Emax B.hL0 (by norm_num)
      (by linarith [B.hC0]) B.hEmax
  let Crad : ℝ := B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) *
      (32 * unitBallVolumeR3 * (C_ap + B.C0))
  have hCrad_nonneg : 0 ≤ Crad := by
    have hV := unitBallVolumeR3_nonneg
    have hC0 : 0 ≤ B.C0 := by linarith [B.hC0]
    have hCapC0 : 0 ≤ C_ap + B.C0 := by linarith [hCap_pos, hC0]
    dsimp [Crad]
    exact mul_nonneg
      (mul_nonneg B.hCf.le (mul_nonneg (pow_nonneg (by positivity) 3) hV))
      (mul_nonneg (mul_nonneg (by norm_num) hV) hCapC0)
  let C : ℝ := 2 * Crad + 2
  have hCpos : 0 < C := by
    have : 0 ≤ 2 * Crad := by positivity
    dsimp [C]
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro N hN Ω _ S R s hR0 hRle hRlow hRL2 h0s hsB k TG i hIs j a b h0a hab hbs hlen
  haveI : IsProbabilityMeasure S.P := S.hP
  rcases hIs with ⟨hk, hnet⟩
  simp only [IsNetGroup] at hnet
  rcases hnet with ⟨hTN, hTt, hL0, hC0, hEmax, hG, hcls, hF, hg⟩
  have hXcont : ContinuousOn (TG.x i) (Icc a b) := by
    have h : ContinuousOn (TG.x i) (Icc (0 : ℝ) s) := by
      simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hx_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hX'cont : ContinuousOn (TG.v i) (Icc a b) := by
    have h : ContinuousOn (TG.v i) (Icc (0 : ℝ) s) := by
      simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hv_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hsub : Icc a b ⊆ Icc (0 : ℝ) B.T :=
    fun t ht => ⟨h0a.trans ht.1, (ht.2.trans hbs).trans hsB⟩
  have hTGbound : ∀ t ∈ Icc a b, ‖TG.x i t‖ ≤ C_ap := by
    intro t ht
    have htJ : t ∈ TG.J := by
      have ht0s : t ∈ Icc (0 : ℝ) s := ⟨h0a.trans ht.1, ht.2.trans hbs⟩
      simpa [GroupSystem.J, TG.ht₀, hTt] using ht0s
    have h := (hGM k hk TG hL0 hG hC0 hEmax).1 i t htJ
    exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) h
  have hswap := CharacteristicSample.integral_probeRawIntegral_div_swap S (TG.x i) (TG.v i)
    j R 2 2 hab hsub hR0 (by norm_num) hXcont hX'cont
  have hAVar_eq : (∫ ω, probeAVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω) ∂S.P) =
      ∫ t in Icc a b, (∫ ω, CharacteristicSample.probeCutIntegrand S (TG.x i) (TG.v i)
        j R 2 2 (ω, t) ∂S.P) := by
    simpa [probeAVar, probeRawIntegral, CharacteristicSample.Y, CharacteristicSample.U] using hswap
  let Forig : ℝ → ℝ := fun t =>
    ∫ ω, CharacteristicSample.probeCutIntegrand S (TG.x i) (TG.v i) j R 2 2 (ω, t) ∂S.P
  let Xe : ℝ → R3 := extendByZero (TG.x i) a b
  let X'e : ℝ → R3 := extendByZero (TG.v i) a b
  have hXe : Measurable Xe := measurable_extendByZero hXcont
  have hX'e : Measurable X'e := measurable_extendByZero hX'cont
  have hgE : Measurable (CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 2) :=
    CharacteristicSample.measurable_probeCutIntegrand S Xe X'e j R 2 2 hXe hX'e
  let Fext : ℝ → ℝ := fun t =>
    ∫ ω, CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t) ∂S.P
  have hFext_strong : StronglyMeasurable Fext := by
    have h : StronglyMeasurable
        (fun t : ℝ => ∫ ω, CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 2
          (ω, t) ∂S.P) :=
      hgE.stronglyMeasurable.integral_prod_left' (μ := S.P)
    simpa [Fext] using h
  have hForig_eq : ∀ t ∈ Icc a b, Forig t = Fext t := by
    intro t ht
    apply integral_congr_ae
    filter_upwards with ω
    have hXe_eq : Xe t = TG.x i t := extendByZero_eq ht
    have hX'e_eq : X'e t = TG.v i t := extendByZero_eq ht
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t =
        probeR (TG.x i) (fun u => S.Y j u ω) t := by simp [probeR, hXe_eq]
    have hD_eq : probeD R X'e (fun u => S.U j u ω) t =
        probeD R (TG.v i) (fun u => S.U j u ω) t := by
      simp only [probeD]
      rw [probeB_congr_point hX'e_eq]
    simp only [CharacteristicSample.probeCutIntegrand, hR_eq, hD_eq]
  have hForig_ae : AEStronglyMeasurable Forig (volume.restrict (Icc a b)) := by
    have hcongr : Forig =ᵐ[volume.restrict (Icc a b)] Fext := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hForig_eq t ht
    exact (aestronglyMeasurable_congr hcongr).mpr hFext_strong.aestronglyMeasurable
  have hForig_norm : ∀ t : ℝ, ‖Forig t‖ ≤ (2 / R) ^ 2 := by
    intro t
    have h := norm_integral_le_of_norm_le_const (μ := S.P)
      (f := fun ω => CharacteristicSample.probeCutIntegrand S (TG.x i) (TG.v i) j R 2 2 (ω, t))
      (C := (2 / R) ^ 2)
      (Filter.Eventually.of_forall fun ω =>
        CharacteristicSample.norm_probeCutIntegrand_le S (TG.x i) (TG.v i) j hR0
          (by norm_num) 2 (ω, t))
    simpa [Forig] using h
  have hIccfin : volume (Icc a b) < ⊤ := measure_Icc_lt_top
  have hIccne : volume (Icc a b) ≠ ⊤ := hIccfin.ne
  haveI : IsFiniteMeasure (volume.restrict (Icc a b)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact hIccfin
  have hForig_int : IntegrableOn Forig (Icc a b) volume := by
    refine Integrable.of_bound hForig_ae ((2 / R) ^ 2) ?_
    filter_upwards with t
    exact hForig_norm t
  have hForig_bound : ∀ t ∈ Icc a b, Forig t ≤ Crad := by
    intro t ht
    have htT : t ∈ Icc (0 : ℝ) B.T :=
      ⟨h0a.trans ht.1, (ht.2.trans hbs).trans hsB⟩
    have hphase := CharacteristicSample.integral_probeCutIntegrand_eq_phaseDensity
      S (TG.x i) (TG.v i) j R 2 2 htT
    have hbound := probeCutIntegrandPhase_sq_integral_le B htT (TG.x i) (TG.v i) R hR0 hRle
    have hxm : ‖TG.x i t‖ ≤ C_ap := hTGbound t ht
    have hpre : 0 ≤ B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) *
        (32 * unitBallVolumeR3) := by
      have hV := unitBallVolumeR3_nonneg
      have hC0 : 0 ≤ B.C0 := by linarith [B.hC0]
      exact mul_nonneg
        (mul_nonneg B.hCf.le (mul_nonneg (pow_nonneg (by positivity) 3) hV))
        (mul_nonneg (by norm_num) hV)
    calc Forig t = ∫ z, CharacteristicSample.probeCutIntegrandPhase (TG.x i) (TG.v i)
          R 2 2 t z ∂(phaseDensity (B.f t)) := by simpa [Forig] using hphase
      _ ≤ B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) *
            (32 * unitBallVolumeR3 * (‖TG.x i t‖ + B.C0)) := hbound
      _ ≤ B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) *
            (32 * unitBallVolumeR3 * (C_ap + B.C0)) := by
        have h1 : B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) *
              (32 * unitBallVolumeR3 * (‖TG.x i t‖ + B.C0)) =
            (B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) * (32 * unitBallVolumeR3)) *
              (‖TG.x i t‖ + B.C0) := by ring
        have h2 : (B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) * (32 * unitBallVolumeR3)) *
              (C_ap + B.C0) =
            B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) *
              (32 * unitBallVolumeR3 * (C_ap + B.C0)) := by ring
        rw [h1, ← h2]
        exact mul_le_mul_of_nonneg_left (by linarith) hpre
      _ = Crad := rfl
  have hmono : (∫ t in Icc a b, Forig t) ≤ ∫ t in Icc a b, Crad :=
    setIntegral_mono_on (μ := volume) (s := Icc a b) (f := Forig)
      (g := fun _ => Crad) hForig_int (integrableOn_const (s := Icc a b) hIccne)
      measurableSet_Icc (fun t ht => hForig_bound t ht)
  calc (∫ ω, probeAVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω) ∂S.P)
      = ∫ t in Icc a b, Forig t := hAVar_eq
    _ ≤ ∫ t in Icc a b, Crad := hmono
    _ = Crad * (b - a) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab]
        ring
    _ ≤ Crad * (2 * probeH N) := by
        exact mul_le_mul_of_nonneg_left hlen hCrad_nonneg
    _ = (2 * Crad) * probeH N := by ring
    _ ≤ C * probeH N := by
        have hle : 2 * Crad ≤ C := by
          dsimp [C]
          linarith
        exact mul_le_mul_of_nonneg_right hle (probeH_pos (by omega)).le

/-- The shell-restricted cut integrand as a function on phase space at a fixed time. -/
noncomputable def probeConcentrationShellCutPhase (X X' : ℝ → R3) (R Q c : ℝ) (ν : ℕ)
    (t : ℝ) (z : PhasePoint) : ℝ :=
  if Q / 2 < probeB R X' (fun _ => z.2) t ∧ probeB R X' (fun _ => z.2) t ≤ Q then
    CharacteristicSample.probeCutIntegrandPhase X X' R c ν t z else 0

lemma measurable_probeConcentrationShellCutPhase (X X' : ℝ → R3) (R Q c : ℝ) (ν : ℕ)
    (t : ℝ) : Measurable (probeConcentrationShellCutPhase X X' R Q c ν t) := by
  unfold probeConcentrationShellCutPhase
  have hB : Measurable (fun z : PhasePoint => probeB R X' (fun _ => z.2) t) := by
    have hnorm : Measurable (fun z : PhasePoint => ‖X' t - z.2‖) :=
      (measurable_const.sub measurable_snd).norm
    have h1 : Measurable (fun _ : PhasePoint => (1 : ℝ)) := measurable_const
    have hsqrt : Measurable (fun _ : PhasePoint => Real.sqrt R) := measurable_const
    have hmin : Measurable (fun z : PhasePoint =>
        min (1 : ℝ) (max (Real.sqrt R) ‖X' t - z.2‖)) :=
      h1.min (hsqrt.max hnorm)
    simpa [probeB] using hmin
  have hset : MeasurableSet {z : PhasePoint |
      Q / 2 < probeB R X' (fun _ => z.2) t ∧ probeB R X' (fun _ => z.2) t ≤ Q} :=
    (measurableSet_lt measurable_const hB).inter (measurableSet_le hB measurable_const)
  exact Measurable.ite hset
    (CharacteristicSample.measurable_probeCutIntegrandPhase X X' R c ν t) measurable_const

/-- Reduction of the one-time shell expectation to the phase-space density. -/
lemma integral_probeConcentrationShellCut_eq_phaseDensity
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R Q c : ℝ) (ν : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T) :
    (∫ ω, CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂S.P)
      = ∫ z : PhasePoint, probeConcentrationShellCutPhase X X' R Q c ν t z
          ∂(phaseDensity (B.f t)) := by
  let φ : Ω → PhasePoint := fun ω => (S.Y j t ω, S.U j t ω)
  have hmap : Measure.map φ S.P = phaseDensity (B.f t) := S.law_at_time j ht
  have hφ : AEMeasurable φ S.P :=
    ((S.measurable_Y j t).prodMk (S.measurable_U j t)).aemeasurable
  have hmeas : AEStronglyMeasurable
      (probeConcentrationShellCutPhase X X' R Q c ν t) (Measure.map φ S.P) := by
    rw [hmap]
    exact (measurable_probeConcentrationShellCutPhase X X' R Q c ν t).aestronglyMeasurable
  have hfun : (∫ ω, CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂S.P)
      = ∫ ω, probeConcentrationShellCutPhase X X' R Q c ν t (φ ω) ∂S.P := by
    apply integral_congr_ae
    filter_upwards with ω
    simp [CharacteristicSample.probeShellCutIntegrand, probeConcentrationShellCutPhase,
      CharacteristicSample.probeCutIntegrand, CharacteristicSample.probeCutIntegrandPhase,
      φ, probeR, probeD, probeB]
    rfl
  rw [hfun, ← hmap]
  exact (integral_map hφ hmeas).symm

/-- Fubini swap for the shell-restricted cut integrand. -/
lemma integral_probeConcentrationShellCut_swap
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R Q c : ℝ) (ν : ℕ) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T) (hR : 0 < R) (hc : 0 < c)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    (∫ ω, ∫ t in Icc a b,
        CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂volume ∂S.P)
      = ∫ t in Icc a b, (∫ ω,
          CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂S.P) ∂volume := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX
  have hX'e : Measurable X'e := measurable_extendByZero hX'
  have hgmeas : Measurable
      (CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q c ν) :=
    CharacteristicSample.measurable_probeShellCutIntegrand S Xe X'e j R Q c ν hXe hX'e
  have hgbound : ∀ᵐ p ∂(S.P.prod volume),
      p.2 ∈ Icc a b → ‖CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q c ν p‖ ≤
        (c / R) ^ ν :=
    Filter.Eventually.of_forall fun p _ =>
      CharacteristicSample.norm_probeShellCutIntegrand_le S Xe X'e j hR hc ν p
  haveI : IsFiniteMeasure S.P := ⟨by rw [S.hP.measure_univ]; exact ENNReal.one_lt_top⟩
  have hIccfin : volume (Icc a b) < ⊤ := measure_Icc_lt_top
  have hswap := integral_integral_swap_probe_of_bounded S.P (J' := Icc a b)
    measurableSet_Icc hIccfin (CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q c ν)
    ((c / R) ^ ν) hgmeas hgbound
  have hcongr : ∀ t ∈ Icc a b, ∀ ω : Ω,
      CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) =
        CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) := by
    intro t ht ω
    have hXe_eq : Xe t = X t := extendByZero_eq ht
    have hX'e_eq : X'e t = X' t := extendByZero_eq ht
    have hB_eq : probeB R X'e (fun u => S.U j u ω) t =
        probeB R X' (fun u => S.U j u ω) t := by simp [probeB, hX'e_eq]
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t =
        probeR X (fun u => S.Y j u ω) t := by simp [probeR, hXe_eq]
    have hD_eq : probeD R X'e (fun u => S.U j u ω) t =
        probeD R X' (fun u => S.U j u ω) t := by
      simp only [probeD]
      rw [probeB_congr_point hX'e_eq]
    simp [CharacteristicSample.probeShellCutIntegrand, CharacteristicSample.probeCutIntegrand,
      hB_eq, hR_eq, hD_eq]
  have hL : (∫ ω, ∫ t in Icc a b,
        CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂volume ∂S.P)
      = ∫ ω, ∫ t in Icc a b,
        CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) ∂volume ∂S.P := by
    apply integral_congr_ae
    filter_upwards with ω
    exact setIntegral_congr_fun measurableSet_Icc (fun t ht => hcongr t ht ω)
  have hR' : (∫ t in Icc a b, (∫ ω,
        CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂S.P) ∂volume)
      = ∫ t in Icc a b, (∫ ω,
        CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) ∂S.P) ∂volume := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    apply integral_congr_ae
    filter_upwards with ω
    exact hcongr t ht ω
  calc (∫ ω, ∫ t in Icc a b,
        CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂volume ∂S.P)
      = ∫ ω, ∫ t in Icc a b,
        CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) ∂volume ∂S.P := hL
    _ = ∫ t in Icc a b, (∫ ω,
        CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) ∂S.P) ∂volume := hswap
    _ = ∫ t in Icc a b, (∫ ω,
        CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂S.P) ∂volume := hR'.symm

/-- Real-valued form of the ordered-impulse square inequality. -/
lemma ordered_impulse_sq_real {B : Set ℝ} (hB : MeasurableSet B)
    {r : ℝ → ℝ} (hr_meas : Measurable r) (hr_pos : ∀ t ∈ B, 0 < r t)
    {C₀ Q : ℝ} (hC₀ : 0 ≤ C₀) (hQ : 0 < Q)
    (hdist : ∀ p : ℝ, 0 < p → volume (B ∩ {t | r t ≤ p}) ≤
        ENNReal.ofReal (C₀ * p / Q))
    (hint2 : IntegrableOn (fun t => (r t ^ 2)⁻¹) B volume)
    (hint3 : IntegrableOn (fun t => (r t ^ 3)⁻¹) B volume) :
    (∫ t in B, (r t ^ 2)⁻¹) ^ 2 ≤ (8 * C₀ / Q) * ∫ t in B, (r t ^ 3)⁻¹ := by
  set A : ℝ := ∫ t in B, (r t ^ 2)⁻¹ with hA
  set C : ℝ := ∫ t in B, (r t ^ 3)⁻¹ with hC
  have hA_nonneg : 0 ≤ A := by
    rw [hA]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem hB] with t ht
    have hrr : 0 < r t := hr_pos t ht
    positivity
  have hC_nonneg : 0 ≤ C := by
    rw [hC]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem hB] with t ht
    have hrr : 0 < r t := hr_pos t ht
    positivity
  have h2_eq : ENNReal.ofReal A =
      ∫⁻ t in B, ENNReal.ofReal ((r t ^ 2)⁻¹) := by
    rw [hA]
    rw [ofReal_integral_eq_lintegral_ofReal hint2
      (by
        filter_upwards [ae_restrict_mem hB] with t ht
        have hrr : 0 < r t := hr_pos t ht
        positivity)]
  have h3_eq : ENNReal.ofReal C =
      ∫⁻ t in B, ENNReal.ofReal ((r t ^ 3)⁻¹) := by
    rw [hC]
    rw [ofReal_integral_eq_lintegral_ofReal hint3
      (by
        filter_upwards [ae_restrict_mem hB] with t ht
        have hrr : 0 < r t := hr_pos t ht
        positivity)]
  have hlin := ordered_impulse_lintegral_sq hB hr_meas hr_pos hC₀ hQ hdist
  have hsq : (ENNReal.ofReal A) ^ 2 =
      ENNReal.ofReal (A ^ 2) := by
    calc (ENNReal.ofReal A) ^ 2 = ENNReal.ofReal A * ENNReal.ofReal A := sq _
      _ = ENNReal.ofReal (A * A) := (ENNReal.ofReal_mul hA_nonneg).symm
      _ = ENNReal.ofReal (A ^ 2) := by ring_nf
  have hcoef_nonneg : 0 ≤ 8 * C₀ / Q := by positivity
  have hprod : ENNReal.ofReal (8 * C₀ / Q) * ENNReal.ofReal C =
      ENNReal.ofReal ((8 * C₀ / Q) * C) := (ENNReal.ofReal_mul hcoef_nonneg).symm
  have hle : ENNReal.ofReal (A ^ 2) ≤ ENNReal.ofReal ((8 * C₀ / Q) * C) := by
    rw [← hsq, h2_eq, ← hprod, h3_eq]
    exact hlin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hcoef_nonneg hC_nonneg)).mp hle

set_option maxHeartbeats 1200000 in
/-- Pointwise ordered-impulse-square estimate for one `b`-shell. -/
private lemma probeShell_pointwise_sq (B : VlasovBackground) (k_star : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 → 0 < s → s ≤ B.T →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        ∀ {k : ℕ} (TG : TestGroup k) (i : Fin k),
          IsProbeMember B N k_star R s TG i →
          ∀ (j : Fin N) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
          ∀ {Q : ℝ}, 0 < Q → Q ≤ 1 → Real.sqrt R ≤ Q →
            ∀ (ω : Ω),
              (∫ t in Icc a b,
                  CharacteristicSample.probeShellCutIntegrand S (TG.x i) (TG.v i) j R Q 2 2
                    (ω, t)) ^ 2 ≤
                (8 * C₀ / Q) *
                  ∫ t in Icc a b,
                    CharacteristicSample.probeShellCutIntegrand S (TG.x i) (TG.v i) j R Q 2 3
                      (ω, t) := by
  obtain ⟨C_dur, hC_dur_pos, hC_dur⟩ := probeShell_duration_of_isProbeMember B k_star
  let C₀ : ℝ := max C_dur 16
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) (le_max_right _ _)
  refine ⟨C₀, hC₀_pos, ?_⟩
  intro N hN Ω _ S R s hR0 hR1 hs0 hsB hRlow k TG i hIs j a b h0a hab hbs hlen Q hQ hQ1 hQlow ω
  haveI : IsProbabilityMeasure S.P := S.hP
  have hIs' : IsProbeMember B N k_star R s TG i := hIs
  rcases hIs with ⟨hk, hnet⟩
  simp only [IsNetGroup] at hnet
  rcases hnet with ⟨hTN, hTt, hL0, hC0, hEmax, hG, hcls, hF, hg⟩
  let X : ℝ → R3 := TG.x i
  let X' : ℝ → R3 := TG.v i
  have hX : ContinuousOn X (Icc a b) := by
    have h : ContinuousOn (TG.x i) (Icc (0 : ℝ) s) := by
      simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hx_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hX' : ContinuousOn X' (Icc a b) := by
    have h : ContinuousOn (TG.v i) (Icc (0 : ℝ) s) := by
      simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hv_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hY : ContinuousOn (fun t => S.Y j t ω) (Icc a b) :=
    (S.continuousOn_Y j ω).mono (fun t ht => ⟨h0a.trans ht.1, (ht.2.trans hbs).trans hsB⟩)
  have hU : ContinuousOn (fun t => S.U j t ω) (Icc a b) :=
    (S.continuousOn_U j ω).mono (fun t ht => ⟨h0a.trans ht.1, (ht.2.trans hbs).trans hsB⟩)
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX
  have hX'e : Measurable X'e := measurable_extendByZero hX'
  let r0 : ℝ → ℝ := fun t => probeR X (fun u => S.Y j u ω) t
  let r : ℝ → ℝ := (Icc a b).piecewise r0 (fun _ : ℝ => 0)
  have hr0_cont : ContinuousOn r0 (Icc a b) := continuousOn_probeR hX hY
  have hr_meas : Measurable r := by
    dsimp [r]
    exact hr0_cont.measurable_piecewise (g := fun _ : ℝ => 0)
      continuousOn_const measurableSet_Icc
  have hgmeas : Measurable
      (CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q 2 2) :=
    CharacteristicSample.measurable_probeShellCutIntegrand S Xe X'e j R Q 2 2 hXe hX'e
  have hv : Measurable (fun t : ℝ => (ω, t)) := measurable_const.prodMk measurable_id
  have hmeas_t : Measurable (fun t : ℝ =>
      CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q 2 2 (ω, t)) :=
    hgmeas.comp hv
  let Bset : Set ℝ := Icc a b ∩
    {t : ℝ | CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q 2 2 (ω, t) ≠ 0}
  have hBmeas : MeasurableSet Bset :=
    measurableSet_Icc.inter (hmeas_t (measurableSet_singleton (0 : ℝ)).compl)
  have hBsub : Bset ⊆ Icc a b := fun t ht => ht.1
  have hBset_spec : ∀ t ∈ Bset,
      Q / 2 < probeB R X'e (fun u => S.U j u ω) t ∧
      probeB R X'e (fun u => S.U j u ω) t ≤ Q ∧
      probeD R X'e (fun u => S.U j u ω) t / 2 ≤
        probeR Xe (fun u => S.Y j u ω) t := by
    intro t ht
    have hne : CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q 2 2 (ω, t) ≠ 0 :=
      ht.2
    unfold CharacteristicSample.probeShellCutIntegrand at hne
    by_cases hshell : Q / 2 < probeB R X'e (fun u => S.U j u ω) t ∧
        probeB R X'e (fun u => S.U j u ω) t ≤ Q
    · have hcutne : CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t) ≠ 0 := by
        simpa [hshell] using hne
      have hcut : probeD R X'e (fun u => S.U j u ω) t / 2 ≤
          probeR Xe (fun u => S.Y j u ω) t := by
        unfold CharacteristicSample.probeCutIntegrand at hcutne
        by_cases hc : probeD R X'e (fun u => S.U j u ω) t / 2 ≤
            probeR Xe (fun u => S.Y j u ω) t
        · exact hc
        · simp [hc] at hcutne
      exact ⟨hshell.1, hshell.2, hcut⟩
    · simp [hshell] at hne
  have hBset_lower : ∀ t ∈ Bset, R / (2 * Q) ≤ r t := by
    intro t ht
    have hspec := hBset_spec t ht
    have htI := ht.1
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t = r t := by
      have h1 : probeR Xe (fun u => S.Y j u ω) t =
          probeR X (fun u => S.Y j u ω) t := by
        simp [probeR, Xe, extendByZero_eq htI]
      have h2 : r t = probeR X (fun u => S.Y j u ω) t := by
        simp [r, r0, htI]
      rw [h1, h2]
    have hbpos := probeB_pos hR0 X'e (fun u => S.U j u ω) t
    have hb_le : probeB R X'e (fun u => S.U j u ω) t ≤ Q := hspec.2.1
    have hRQ : R / Q ≤ R / probeB R X'e (fun u => S.U j u ω) t := by
      rw [div_le_div_iff₀ hQ hbpos]
      nlinarith [hb_le, hR0.le]
    have hd : R / Q ≤ probeD R X'e (fun u => S.U j u ω) t := by
      simpa [probeD] using hRQ
    have h1 : R / (2 * Q) ≤ probeD R X'e (fun u => S.U j u ω) t / 2 := by
      have h := div_le_div_of_nonneg_right hd (by norm_num : (0 : ℝ) ≤ 2)
      convert h using 1
      ring
    have h2 : R / (2 * Q) ≤ probeR Xe (fun u => S.Y j u ω) t :=
      h1.trans hspec.2.2
    rwa [← hR_eq]
  have hBset_pos : ∀ t ∈ Bset, 0 < r t := by
    intro t ht
    have hlow := hBset_lower t ht
    have hpos : 0 < R / (2 * Q) := by positivity
    linarith
  have hBset_val2 : ∀ t ∈ Bset,
      CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q 2 2 (ω, t) =
        (r t ^ 2)⁻¹ := by
    intro t ht
    have hspec := hBset_spec t ht
    have htI := ht.1
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t = r t := by
      have h1 : probeR Xe (fun u => S.Y j u ω) t =
          probeR X (fun u => S.Y j u ω) t := by
        simp [probeR, Xe, extendByZero_eq htI]
      have h2 : r t = probeR X (fun u => S.Y j u ω) t := by
        simp [r, r0, htI]
      rw [h1, h2]
    rw [CharacteristicSample.probeShellCutIntegrand,
      if_pos ⟨hspec.1, hspec.2.1⟩, CharacteristicSample.probeCutIntegrand,
      if_pos hspec.2.2, hR_eq]
  have hBset_val3 : ∀ t ∈ Bset,
      CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q 2 3 (ω, t) =
        (r t ^ 3)⁻¹ := by
    intro t ht
    have hspec := hBset_spec t ht
    have htI := ht.1
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t = r t := by
      have h1 : probeR Xe (fun u => S.Y j u ω) t =
          probeR X (fun u => S.Y j u ω) t := by
        simp [probeR, Xe, extendByZero_eq htI]
      have h2 : r t = probeR X (fun u => S.Y j u ω) t := by
        simp [r, r0, htI]
      rw [h1, h2]
    rw [CharacteristicSample.probeShellCutIntegrand,
      if_pos ⟨hspec.1, hspec.2.1⟩, CharacteristicSample.probeCutIntegrand,
      if_pos hspec.2.2, hR_eq]
  have hBset_zero3 : ∀ t ∈ Icc a b, t ∉ Bset →
      CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q 2 3 (ω, t) = 0 := by
    intro t htI hnot
    have hzero2 : CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q 2 2
        (ω, t) = 0 := by
      by_contra h
      exact hnot ⟨htI, h⟩
    have hnotSC : ¬ (Q / 2 < probeB R X'e (fun u => S.U j u ω) t ∧
        probeB R X'e (fun u => S.U j u ω) t ≤ Q ∧
        probeD R X'e (fun u => S.U j u ω) t / 2 ≤
          probeR Xe (fun u => S.Y j u ω) t) := by
      intro hl
      have hval2 : CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q 2 2
          (ω, t) = (probeR Xe (fun u => S.Y j u ω) t ^ 2)⁻¹ := by
        rw [CharacteristicSample.probeShellCutIntegrand, if_pos ⟨hl.1, hl.2.1⟩,
          CharacteristicSample.probeCutIntegrand, if_pos hl.2.2]
      have hpos : 0 < probeR Xe (fun u => S.Y j u ω) t := by
        have hdpos := le_probeD hR0 X'e (fun u => S.U j u ω) t
        linarith [hl.2.2, hdpos]
      have hne : (probeR Xe (fun u => S.Y j u ω) t ^ 2)⁻¹ ≠ 0 :=
        inv_ne_zero (pow_ne_zero 2 (ne_of_gt hpos))
      rw [hval2] at hzero2
      exact hne hzero2
    unfold CharacteristicSample.probeShellCutIntegrand
    by_cases hshell : Q / 2 < probeB R X'e (fun u => S.U j u ω) t ∧
        probeB R X'e (fun u => S.U j u ω) t ≤ Q
    · have hcut : ¬ (probeD R X'e (fun u => S.U j u ω) t / 2 ≤
          probeR Xe (fun u => S.Y j u ω) t) := by
        intro hc
        exact hnotSC ⟨hshell.1, hshell.2, hc⟩
      simp [hshell, CharacteristicSample.probeCutIntegrand, hcut]
    · simp [hshell]
  have h2 : (∫ t in Icc a b,
        CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q 2 2 (ω, t)) =
      ∫ t in Bset, (r t ^ 2)⁻¹ := by
    rw [← integral_indicator measurableSet_Icc]
    have hfun : (Icc a b).indicator (fun t =>
          CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q 2 2 (ω, t)) =
        Bset.indicator (fun t => (r t ^ 2)⁻¹) := by
      funext t
      by_cases ht : t ∈ Icc a b
      · by_cases hs : t ∈ {t : ℝ |
            CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q 2 2 (ω, t) ≠ 0}
        · have hmem : t ∈ Bset := ⟨ht, hs⟩
          rw [Set.indicator_of_mem ht, Set.indicator_of_mem hmem]
          exact hBset_val2 t hmem
        · have hnot : t ∉ Bset := fun h => hs h.2
          have hzero : CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q 2 2
              (ω, t) = 0 := by by_contra h; exact hs h
          rw [Set.indicator_of_mem ht, Set.indicator_of_notMem hnot, hzero]
      · have hnot : t ∉ Bset := fun h => ht h.1
        rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnot]
    rw [hfun, integral_indicator hBmeas]
  have h3 : (∫ t in Icc a b,
        CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q 2 3 (ω, t)) =
      ∫ t in Bset, (r t ^ 3)⁻¹ := by
    rw [← integral_indicator measurableSet_Icc]
    have hfun : (Icc a b).indicator (fun t =>
          CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q 2 3 (ω, t)) =
        Bset.indicator (fun t => (r t ^ 3)⁻¹) := by
      funext t
      by_cases ht : t ∈ Icc a b
      · by_cases hmem : t ∈ Bset
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem hmem]
          exact hBset_val3 t hmem
        · rw [Set.indicator_of_mem ht, Set.indicator_of_notMem hmem]
          exact hBset_zero3 t ht hmem
      · have hnot : t ∉ Bset := fun h => ht h.1
        rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnot]
    rw [hfun, integral_indicator hBmeas]
  have hh_le_one : probeH N ≤ 1 := by
    unfold probeH
    have h := Real.rpow_le_rpow_of_exponent_le (probeLog_ge_one hN)
      (show (-(4 / 5 : ℝ)) ≤ 0 by norm_num)
    simpa [probeLog] using h
  have hBfin : volume Bset < ⊤ := (measure_mono hBsub).trans_lt measure_Icc_lt_top
  haveI : IsFiniteMeasure (volume.restrict Bset) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact hBfin
  have hr2_meas : Measurable (fun t : ℝ => (r t ^ 2)⁻¹) :=
    (hr_meas.pow_const 2).inv
  have hr3_meas : Measurable (fun t : ℝ => (r t ^ 3)⁻¹) :=
    (hr_meas.pow_const 3).inv
  have hint2 : IntegrableOn (fun t : ℝ => (r t ^ 2)⁻¹) Bset volume := by
    refine Integrable.of_bound hr2_meas.aestronglyMeasurable ((2 * Q / R) ^ 2) ?_
    filter_upwards [ae_restrict_mem hBmeas] with t ht
    have hlow := hBset_lower t ht
    have hlowpos : 0 < R / (2 * Q) := by positivity
    have hpow : (R / (2 * Q)) ^ 2 ≤ r t ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlow 2
    have h1 : (r t ^ 2)⁻¹ ≤ ((R / (2 * Q)) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hpow
    have h2 : ((R / (2 * Q)) ^ 2)⁻¹ = (2 * Q / R) ^ 2 := by
      field_simp [ne_of_gt hR0, ne_of_gt hQ]
    have hnonneg : 0 ≤ (r t ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    rw [Real.norm_of_nonneg hnonneg]
    exact h1.trans_eq h2
  have hint3 : IntegrableOn (fun t : ℝ => (r t ^ 3)⁻¹) Bset volume := by
    refine Integrable.of_bound hr3_meas.aestronglyMeasurable ((2 * Q / R) ^ 3) ?_
    filter_upwards [ae_restrict_mem hBmeas] with t ht
    have hlow := hBset_lower t ht
    have hlowpos : 0 < R / (2 * Q) := by positivity
    have hpow : (R / (2 * Q)) ^ 3 ≤ r t ^ 3 :=
      pow_le_pow_left₀ (by positivity) hlow 3
    have h1 : (r t ^ 3)⁻¹ ≤ ((R / (2 * Q)) ^ 3)⁻¹ :=
      inv_anti₀ (by positivity) hpow
    have h2 : ((R / (2 * Q)) ^ 3)⁻¹ = (2 * Q / R) ^ 3 := by
      field_simp [ne_of_gt hR0, ne_of_gt hQ]
    have hpos : 0 < r t := lt_of_lt_of_le hlowpos hlow
    have hnonneg : 0 ≤ (r t ^ 3)⁻¹ := inv_nonneg.mpr (pow_nonneg hpos.le 3)
    rw [Real.norm_of_nonneg hnonneg]
    exact h1.trans_eq h2
  have hdist : ∀ p : ℝ, 0 < p → volume (Bset ∩ {t | r t ≤ p}) ≤
      ENNReal.ofReal (C₀ * p / Q) := by
    intro p hp
    by_cases hp_small : p < R / (2 * Q)
    · have hempty : Bset ∩ {t | r t ≤ p} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro t ht
        have hlow := hBset_lower t ht.1
        have hle : r t ≤ p := ht.2
        linarith
      rw [hempty, measure_empty]
      exact zero_le
    · have hp_ge : R / (2 * Q) ≤ p := le_of_not_gt hp_small
      by_cases hQgt : 2 * Real.sqrt R < Q
      · have hvol := hC_dur hN S ω R s hR0 hR1 hs0 hsB hRlow TG i hIs' j a b h0a hab hbs
          (Q := Q) (p := p) hQ hQgt hp_ge
        have hsub' : Bset ∩ {t | r t ≤ p} ⊆
            Icc a b ∩ {t : ℝ | Q / 2 < probeB R (TG.v i) (fun u => S.U j u ω) t ∧
              probeB R (TG.v i) (fun u => S.U j u ω) t ≤ Q} ∩
            {t : ℝ | probeR (TG.x i) (fun u => S.Y j u ω) t ≤ p} := by
          intro t ht
          have hspec := hBset_spec t ht.1
          have htI := ht.1.1
          have hX'eq : X'e t = TG.v i t := extendByZero_eq htI
          have hB_eq : probeB R X'e (fun u => S.U j u ω) t =
              probeB R (TG.v i) (fun u => S.U j u ω) t := by
            simp [probeB, hX'eq]
          have hR_eq : probeR Xe (fun u => S.Y j u ω) t =
              probeR (TG.x i) (fun u => S.Y j u ω) t := by
            simp [probeR, Xe, X, extendByZero_eq htI]
          have hr_eq : r t = probeR (TG.x i) (fun u => S.Y j u ω) t := by
            simp [r, r0, X, htI]
          refine ⟨⟨htI, ?_, ?_⟩, ?_⟩
          · simpa [hB_eq] using hspec.1
          · simpa [hB_eq] using hspec.2.1
          · show probeR (TG.x i) (fun u => S.Y j u ω) t ≤ p
            rw [← hr_eq]
            exact ht.2
        have hvol_le : volume (Bset ∩ {t | r t ≤ p}) ≤
            ENNReal.ofReal (C_dur * p / Q) :=
          (measure_mono hsub').trans hvol
        refine hvol_le.trans ?_
        have hC_dur_le : C_dur ≤ C₀ := le_max_left C_dur 16
        have hle : C_dur * p / Q ≤ C₀ * p / Q := by
          have hpQ_nonneg : 0 ≤ p / Q := by positivity
          have h := mul_le_mul_of_nonneg_right hC_dur_le hpQ_nonneg
          convert h using 1 <;> ring
        exact ENNReal.ofReal_le_ofReal hle
      · have hba_le : b - a ≤ 2 := by
          have h2h : b - a ≤ 2 * probeH N := hlen
          nlinarith [h2h, hh_le_one, (probeH_pos (by omega : 1 < N)).le]
        have hQ2le : Q ^ 2 ≤ 4 * R := by
          have hQle : Q ≤ 2 * Real.sqrt R := le_of_not_gt hQgt
          nlinarith [Real.sq_sqrt hR0.le, hQle, hQ]
        have hpQ_ge : (1 / 8 : ℝ) ≤ p / Q := by
          have hR_le : R ≤ 2 * Q * p := by
            have hmul := mul_le_mul_of_nonneg_right hp_ge (by positivity : (0 : ℝ) ≤ 2 * Q)
            have hleft : R / (2 * Q) * (2 * Q) = R := by
              field_simp [ne_of_gt hR0, ne_of_gt hQ]
            rwa [hleft, mul_comm] at hmul
          have h1 : R / (2 * Q ^ 2) ≤ p / Q := by
            rw [div_le_div_iff₀ (by positivity) hQ]
            nlinarith [hR_le, hQ]
          have h2 : (1 / 8 : ℝ) ≤ R / (2 * Q ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith [hQ2le, hR0]
          exact h2.trans h1
        have hC0_ge : 16 ≤ C₀ := le_max_right _ _
        have hb_le_C : b - a ≤ C₀ * p / Q := by
          have hC0pQ : 2 ≤ C₀ * p / Q := by
            have htmp : (16 : ℝ) * (1 / 8) ≤ C₀ * (p / Q) :=
              mul_le_mul hC0_ge hpQ_ge (by norm_num) (by positivity)
            calc (2 : ℝ) = 16 * (1 / 8) := by norm_num
              _ ≤ C₀ * (p / Q) := htmp
              _ = C₀ * p / Q := by ring
          linarith
        have hvol_le : volume (Bset ∩ {t | r t ≤ p}) ≤ ENNReal.ofReal (b - a) := by
          calc volume (Bset ∩ {t | r t ≤ p}) ≤ volume (Icc a b) :=
                measure_mono (Set.inter_subset_left.trans hBsub)
            _ = ENNReal.ofReal (b - a) := Real.volume_Icc
        exact hvol_le.trans (ENNReal.ofReal_le_ofReal hb_le_C)
  have hcongr_shell : ∀ (ν : ℕ) {t : ℝ}, t ∈ Icc a b →
      CharacteristicSample.probeShellCutIntegrand S (TG.x i) (TG.v i) j R Q 2 ν (ω, t) =
        CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q 2 ν (ω, t) := by
    intro ν t ht
    have hXeq : Xe t = TG.x i t := extendByZero_eq ht
    have hX'eq : X'e t = TG.v i t := extendByZero_eq ht
    have hB_eq : probeB R X'e (fun u => S.U j u ω) t =
        probeB R (TG.v i) (fun u => S.U j u ω) t := by
      simp [probeB, hX'eq]
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t =
        probeR (TG.x i) (fun u => S.Y j u ω) t := by
      simp [probeR, hXeq]
    have hD_eq : probeD R X'e (fun u => S.U j u ω) t =
        probeD R (TG.v i) (fun u => S.U j u ω) t := by
      simp only [probeD]
      rw [probeB_congr_point hX'eq]
    simp [CharacteristicSample.probeShellCutIntegrand, CharacteristicSample.probeCutIntegrand,
      hB_eq, hR_eq, hD_eq]
  have h2_orig : (∫ t in Icc a b,
        CharacteristicSample.probeShellCutIntegrand S (TG.x i) (TG.v i) j R Q 2 2 (ω, t)) =
      ∫ t in Icc a b,
        CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q 2 2 (ω, t) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact hcongr_shell 2 ht
  have h3_orig : (∫ t in Icc a b,
        CharacteristicSample.probeShellCutIntegrand S (TG.x i) (TG.v i) j R Q 2 3 (ω, t)) =
      ∫ t in Icc a b,
        CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q 2 3 (ω, t) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact hcongr_shell 3 ht
  have hsq := ordered_impulse_sq_real hBmeas hr_meas hBset_pos hC₀_pos.le hQ hdist hint2 hint3
  rw [h2_orig, h2, h3_orig, h3]
  exact hsq
/-- Pointwise partition of the cutoff integrand into dyadic `b`-shells. -/
lemma probeShell_sum_eq (B : VlasovBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω)
    (X X' : ℝ → R3) (j : Fin N) (R : ℝ) (ν : ℕ) (ω : Ω) (t : ℝ)
    (hR0 : 0 < R) (hR1 : R ≤ 1) :
    CharacteristicSample.probeCutIntegrand S X X' j R 2 ν (ω, t) =
      ∑ k ∈ Finset.range (probeShellK R + 1),
        CharacteristicSample.probeShellCutIntegrand S X X' j R (probeShellQ k) 2 ν (ω, t) := by
  classical
  let b : ℝ := probeB R X' (fun u => S.U j u ω) t
  have hb_ge : Real.sqrt R ≤ b := probeB_ge_sqrt hR1 X' (fun u => S.U j u ω) t
  have hb_le : b ≤ 1 := probeB_le_one R X' (fun u => S.U j u ω) t
  obtain ⟨k0, hk0K, hQlt, hQge⟩ := probeShell_cover hR0 hR1 b ⟨hb_ge, hb_le⟩
  have hk0mem : k0 ∈ Finset.range (probeShellK R + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hk0K)
  have hterm : ∀ l ∈ Finset.range (probeShellK R + 1),
      CharacteristicSample.probeShellCutIntegrand S X X' j R (probeShellQ l) 2 ν (ω, t) =
        if l = k0 then CharacteristicSample.probeCutIntegrand S X X' j R 2 ν (ω, t) else 0 := by
    intro l _
    by_cases hlk : l = k0
    · subst hlk
      have hshell : probeShellQ l / 2 < probeB R X' (fun u => S.U j u ω) t ∧
          probeB R X' (fun u => S.U j u ω) t ≤ probeShellQ l := by
        refine ⟨?_, ?_⟩
        · have h := hQlt
          rw [probeShellQ_succ l] at h
          simpa [b] using h
        · simpa [b] using hQge
      rw [CharacteristicSample.probeShellCutIntegrand, if_pos hshell]
      simp
    · have hne : ¬ (probeShellQ l / 2 < b ∧ b ≤ probeShellQ l) := by
        intro hlsh
        by_cases hlt : l < k0
        · have hstep : l + 1 ≤ k0 := Nat.succ_le_of_lt hlt
          have hQle : probeShellQ k0 ≤ probeShellQ (l + 1) := by
            unfold probeShellQ
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hstep
          have hb_le_half : b ≤ probeShellQ l / 2 := by
            rw [← probeShellQ_succ l]
            exact hQge.trans hQle
          exact (not_lt_of_ge hb_le_half) hlsh.1
        · have hlt' : k0 < l := by omega
          have hstep : k0 + 1 ≤ l := Nat.succ_le_of_lt hlt'
          have hQle : probeShellQ l ≤ probeShellQ (k0 + 1) := by
            unfold probeShellQ
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hstep
          have hb_gt : probeShellQ l < b := lt_of_le_of_lt hQle hQlt
          exact (not_le_of_gt hb_gt) hlsh.2
      have hne' : ¬ (probeShellQ l / 2 < probeB R X' (fun u => S.U j u ω) t ∧
          probeB R X' (fun u => S.U j u ω) t ≤ probeShellQ l) := by
        simpa [b] using hne
      rw [CharacteristicSample.probeShellCutIntegrand, if_neg hne']
      simp [hlk]
  rw [Finset.sum_congr rfl hterm]
  simp [hk0mem]

set_option maxHeartbeats 1200000 in
/-- Measurability in `ω` of the time-integrated shell cut integrand. -/
private lemma measurable_probeShellCutIntegral
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R Q c : ℝ) (ν : ℕ) {a b : ℝ}
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun ω : Ω => ∫ t in Icc a b,
      CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t)) := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX
  have hX'e : Measurable X'e := measurable_extendByZero hX'
  have hjoint : Measurable (fun p : Ω × ℝ =>
      CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q c ν p) :=
    CharacteristicSample.measurable_probeShellCutIntegrand S Xe X'e j R Q c ν hXe hX'e
  let F : Ω × ℝ → ℝ := fun p => if a ≤ p.2 ∧ p.2 ≤ b then
      CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q c ν p else 0
  have hIcc : MeasurableSet {p : Ω × ℝ | a ≤ p.2 ∧ p.2 ≤ b} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hF : Measurable F := Measurable.ite hIcc hjoint measurable_const
  have hint_meas : Measurable (fun ω : Ω => ∫ t : ℝ, F (ω, t) ∂volume) :=
    measurable_integral_of_joint_measurable F hF
  have hcongr : ∀ t ∈ Icc a b, ∀ ω : Ω,
      CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) =
        CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) := by
    intro t ht ω
    have hXeq : Xe t = X t := extendByZero_eq ht
    have hX'eq : X'e t = X' t := extendByZero_eq ht
    have hB_eq : probeB R X'e (fun u => S.U j u ω) t =
        probeB R X' (fun u => S.U j u ω) t := by simp [probeB, hX'eq]
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t =
        probeR X (fun u => S.Y j u ω) t := by simp [probeR, hXeq]
    have hD_eq : probeD R X'e (fun u => S.U j u ω) t =
        probeD R X' (fun u => S.U j u ω) t := by
      simp only [probeD]
      rw [probeB_congr_point hX'eq]
    simp [CharacteristicSample.probeShellCutIntegrand, CharacteristicSample.probeCutIntegrand,
      hB_eq, hR_eq, hD_eq]
  have hfun : (fun ω : Ω => ∫ t in Icc a b,
        CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t)) =
      (fun ω : Ω => ∫ t : ℝ, F (ω, t) ∂volume) := by
    funext ω
    have h1 : (∫ t in Icc a b,
          CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t)) =
        ∫ t in Icc a b,
          CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) := by
      exact setIntegral_congr_fun measurableSet_Icc (fun t ht => hcongr t ht ω)
    rw [h1, ← integral_indicator measurableSet_Icc]
    congr 1
    funext t
    by_cases ht : a ≤ t ∧ t ≤ b
    · simp [F, ht]
    · simp [F, ht]
  rw [hfun]
  exact hint_meas

set_option maxHeartbeats 1200000 in
/-- Integrability on a bounded interval of the shell cut integrand at a fixed `ω`. -/
private lemma integrableOn_probeShellCutIntegrand
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R Q c : ℝ) (ν : ℕ) {a b : ℝ}
    (hR : 0 < R) (hc : 0 < c)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) (ω : Ω) :
    IntegrableOn (fun t : ℝ =>
      CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t))
      (Icc a b) volume := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX
  have hX'e : Measurable X'e := measurable_extendByZero hX'
  have hjoint : Measurable
      (CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q c ν) :=
    CharacteristicSample.measurable_probeShellCutIntegrand S Xe X'e j R Q c ν hXe hX'e
  have hv : Measurable (fun t : ℝ => (ω, t)) := measurable_const.prodMk measurable_id
  have hmeas_ext : Measurable (fun t : ℝ =>
      CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t)) :=
    hjoint.comp hv
  have hint_ext : IntegrableOn (fun t : ℝ =>
      CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t))
      (Icc a b) volume := by
    refine Integrable.of_bound hmeas_ext.aestronglyMeasurable ((c / R) ^ ν) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact CharacteristicSample.norm_probeShellCutIntegrand_le S Xe X'e j hR hc ν (ω, t)
  have hcongr : ∀ t ∈ Icc a b,
      CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) =
        CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) := by
    intro t ht
    have hXeq : Xe t = X t := extendByZero_eq ht
    have hX'eq : X'e t = X' t := extendByZero_eq ht
    have hB_eq : probeB R X'e (fun u => S.U j u ω) t =
        probeB R X' (fun u => S.U j u ω) t := by simp [probeB, hX'eq]
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t =
        probeR X (fun u => S.Y j u ω) t := by simp [probeR, hXeq]
    have hD_eq : probeD R X'e (fun u => S.U j u ω) t =
        probeD R X' (fun u => S.U j u ω) t := by
      simp only [probeD]
      rw [probeB_congr_point hX'eq]
    simp [CharacteristicSample.probeShellCutIntegrand, CharacteristicSample.probeCutIntegrand,
      hB_eq, hR_eq, hD_eq]
  exact hint_ext.congr_fun (fun t ht => hcongr t ht) measurableSet_Icc

set_option maxHeartbeats 1200000 in
/-- The time-integrated shell cut integrand is bounded by its sup norm times the interval length. -/
private lemma norm_probeShellCutIntegral_le
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R Q c : ℝ) (ν : ℕ) {a b : ℝ}
    (hR : 0 < R) (hc : 0 < c) (hab : a ≤ b)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) (ω : Ω) :
    ‖∫ t in Icc a b,
        CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t)‖ ≤
      (b - a) * (c / R) ^ ν := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX
  have hX'e : Measurable X'e := measurable_extendByZero hX'
  have hjoint : Measurable
      (CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q c ν) :=
    CharacteristicSample.measurable_probeShellCutIntegrand S Xe X'e j R Q c ν hXe hX'e
  have hv : Measurable (fun t : ℝ => (ω, t)) := measurable_const.prodMk measurable_id
  have hmeas_ext : Measurable (fun t : ℝ =>
      CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t)) :=
    hjoint.comp hv
  have hIccfin : volume (Icc a b) < ⊤ := measure_Icc_lt_top
  have hint_ext : IntegrableOn (fun t : ℝ =>
      CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t))
      (Icc a b) volume := by
    refine Integrable.of_bound hmeas_ext.aestronglyMeasurable ((c / R) ^ ν) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact CharacteristicSample.norm_probeShellCutIntegrand_le S Xe X'e j hR hc ν (ω, t)
  have hcongr : ∀ t ∈ Icc a b,
      CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) =
        CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) := by
    intro t ht
    have hXeq : Xe t = X t := extendByZero_eq ht
    have hX'eq : X'e t = X' t := extendByZero_eq ht
    have hB_eq : probeB R X'e (fun u => S.U j u ω) t =
        probeB R X' (fun u => S.U j u ω) t := by simp [probeB, hX'eq]
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t =
        probeR X (fun u => S.Y j u ω) t := by simp [probeR, hXeq]
    have hD_eq : probeD R X'e (fun u => S.U j u ω) t =
        probeD R X' (fun u => S.U j u ω) t := by
      simp only [probeD]
      rw [probeB_congr_point hX'eq]
    simp [CharacteristicSample.probeShellCutIntegrand, CharacteristicSample.probeCutIntegrand,
      hB_eq, hR_eq, hD_eq]
  have hint_orig : IntegrableOn (fun t : ℝ =>
      CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t))
      (Icc a b) volume :=
    hint_ext.congr_fun (fun t ht => hcongr t ht) measurableSet_Icc
  have hint_norm : IntegrableOn (fun t : ℝ =>
      ‖CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t)‖)
      (Icc a b) volume := hint_orig.norm
  have hint_const : IntegrableOn (fun _ : ℝ => (c / R) ^ ν) (Icc a b) volume :=
    integrableOn_const (s := Icc a b) hIccfin.ne
  have hmono := integral_mono hint_norm hint_const
    (fun t => CharacteristicSample.norm_probeShellCutIntegrand_le S X X' j hR hc ν (ω, t))
  calc ‖∫ t in Icc a b,
          CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t)‖
      = ‖∫ t, CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t)
            ∂(volume.restrict (Icc a b))‖ := rfl
    _ ≤ ∫ t, ‖CharacteristicSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t)‖
          ∂(volume.restrict (Icc a b)) := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (c / R) ^ ν ∂(volume.restrict (Icc a b)) := hmono
    _ = (b - a) * (c / R) ^ ν := by
        rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
          Real.volume_real_Icc_of_le hab]

set_option maxHeartbeats 1200000 in
/-- Second moment bound `E A^2 = O(h L)`. -/
private lemma probeAVar_second_le (B : VlasovBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        R * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt R →
        0 ≤ s → s ≤ B.T →
        ∀ {k : ℕ} (TG : TestGroup k) (i : Fin k),
          IsProbeMember B N k_star R s TG i →
          ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
          ∀ j : Fin N,
            (∫ ω, (probeAVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P) ≤
              C * probeH N * probeLog N := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := probeShell_pointwise_sq B k_star
  obtain ⟨C_ap, hC_ap_pos, hGM⟩ :=
    TestGroup.lemma_1_2 k_star B.L0 1 B.C0 B.Emax B.hL0 (by norm_num)
      (by linarith [B.hC0]) B.hEmax
  let P : ℝ := max (probeShellConst B C_ap) 0
  let C : ℝ := 128 * C₀ * P * B.Cf + 1
  have hP_nonneg : 0 ≤ P := le_max_right _ _
  have hCpre : 0 ≤ 128 * C₀ * P * B.Cf :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₀_pos.le) hP_nonneg) B.hCf.le
  have hCpre8 : 0 ≤ 8 * C₀ * P * B.Cf :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₀_pos.le) hP_nonneg) B.hCf.le
  have hCpos : 0 < C := by
    dsimp [C]
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro N hN Ω _ S R s hR0 hR1 hRlow hRL2 h0s hsB k TG i hIs a b h0a hab hbs hlen j
  haveI : IsProbabilityMeasure S.P := S.hP
  have hIs0 : IsProbeMember B N k_star R s TG i := hIs
  rcases hIs with ⟨hk, hnet⟩
  simp only [IsNetGroup] at hnet
  rcases hnet with ⟨hTN, hTt, hL0, hC0, hEmax, hG, hcls, hF, hg⟩
  let X : ℝ → R3 := TG.x i
  let X' : ℝ → R3 := TG.v i
  have hX : ContinuousOn X (Icc a b) := by
    have h : ContinuousOn (TG.x i) (Icc (0 : ℝ) s) := by
      simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hx_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hX' : ContinuousOn X' (Icc a b) := by
    have h : ContinuousOn (TG.v i) (Icc (0 : ℝ) s) := by
      simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hv_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hsub : Icc a b ⊆ Icc (0 : ℝ) B.T :=
    fun t ht => ⟨h0a.trans ht.1, (ht.2.trans hbs).trans hsB⟩
  have hTGbound : ∀ t ∈ Icc a b, ‖TG.x i t‖ ≤ C_ap := by
    intro t ht
    have htJ : t ∈ TG.J := by
      have ht0s : t ∈ Icc (0 : ℝ) s := ⟨h0a.trans ht.1, ht.2.trans hbs⟩
      simpa [GroupSystem.J, TG.ht₀, hTt] using ht0s
    have h := (hGM k hk TG hL0 hG hC0 hEmax).1 i t htJ
    exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) h
  have hXbdd : ∀ t ∈ Icc a b, ‖TG.x i t‖ ≤ C_ap := hTGbound
  have hlog_nonneg : 0 ≤ Real.log (1 / R) := by
    have h1R : (1 : ℝ) ≤ 1 / R := by
      rw [le_div_iff₀ hR0]
      linarith
    exact Real.log_nonneg h1R
  have h1log_nonneg : 0 ≤ 1 + Real.log (1 / R) := by linarith
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hcongr_shell : ∀ (Q : ℝ) (ν : ℕ) {t : ℝ}, t ∈ Icc a b → ∀ ω : Ω,
      CharacteristicSample.probeShellCutIntegrand S X X' j R Q 2 ν (ω, t) =
        CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q 2 ν (ω, t) := by
    intro Q ν t ht ω
    have hXeq : Xe t = X t := extendByZero_eq ht
    have hX'eq : X'e t = X' t := extendByZero_eq ht
    have hB_eq : probeB R X'e (fun u => S.U j u ω) t =
        probeB R X' (fun u => S.U j u ω) t := by simp [probeB, hX'eq]
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t =
        probeR X (fun u => S.Y j u ω) t := by simp [probeR, hXeq]
    have hD_eq : probeD R X'e (fun u => S.U j u ω) t =
        probeD R X' (fun u => S.U j u ω) t := by
      simp only [probeD]
      rw [probeB_congr_point hX'eq]
    simp [CharacteristicSample.probeShellCutIntegrand, CharacteristicSample.probeCutIntegrand,
      hB_eq, hR_eq, hD_eq]
  let K : ℕ := probeShellK R
  let Qk : ℕ → ℝ := fun k => probeShellQ k
  let Ak : ℕ → Ω → ℝ := fun k ω => ∫ t in Icc a b,
      CharacteristicSample.probeShellCutIntegrand S X X' j R (Qk k) 2 2 (ω, t)
  let Ck : ℕ → Ω → ℝ := fun k ω => ∫ t in Icc a b,
      CharacteristicSample.probeShellCutIntegrand S X X' j R (Qk k) 2 3 (ω, t)
  let Afun : Ω → ℝ := fun ω => probeAVar B X X' R (Icc a b) (S.Z j ω)
  have hA_decomp : ∀ ω : Ω, Afun ω = ∑ k ∈ Finset.range (K + 1), Ak k ω := by
    intro ω
    have hA_cut := probeAVar_eq_cutIntegral S X X' j R hR0 hsub hX hX' ω
    have hshellsum : ∀ t : ℝ,
        CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t) =
          ∑ k ∈ Finset.range (K + 1),
            CharacteristicSample.probeShellCutIntegrand S Xe X'e j R (Qk k) 2 2 (ω, t) := by
      intro t
      exact probeShell_sum_eq B S Xe X'e j R 2 ω t hR0 hR1
    have hIntExt : ∀ k ∈ Finset.range (K + 1),
        IntegrableOn (fun t : ℝ => CharacteristicSample.probeShellCutIntegrand S Xe X'e j R
            (Qk k) 2 2 (ω, t)) (Icc a b) volume := by
      intro k hk
      have hIntOrig := integrableOn_probeShellCutIntegrand S X X' j R (Qk k) 2 2
        hR0 (by norm_num) hX hX' ω
      refine hIntOrig.congr_fun (fun t ht => hcongr_shell (Qk k) 2 ht ω) measurableSet_Icc
    have hcut_sum : (∫ t in Icc a b,
          CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t)) =
        ∑ k ∈ Finset.range (K + 1),
          ∫ t in Icc a b, CharacteristicSample.probeShellCutIntegrand S Xe X'e j R
            (Qk k) 2 2 (ω, t) := by
      have hfun : (fun t : ℝ => CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t)) =
          fun t : ℝ => ∑ k ∈ Finset.range (K + 1),
            CharacteristicSample.probeShellCutIntegrand S Xe X'e j R (Qk k) 2 2 (ω, t) := by
        funext t
        exact hshellsum t
      rw [hfun]
      exact integral_finsetSum (μ := volume.restrict (Icc a b)) (s := Finset.range (K + 1))
        (f := fun k t => CharacteristicSample.probeShellCutIntegrand S Xe X'e j R
            (Qk k) 2 2 (ω, t)) (fun k hk => hIntExt k hk)
    have hExtToOrig : ∀ k,
        (∫ t in Icc a b, CharacteristicSample.probeShellCutIntegrand S Xe X'e j R
            (Qk k) 2 2 (ω, t)) =
          ∫ t in Icc a b, CharacteristicSample.probeShellCutIntegrand S X X' j R
            (Qk k) 2 2 (ω, t) := by
      intro k
      exact (setIntegral_congr_fun measurableSet_Icc
        (fun t ht => hcongr_shell (Qk k) 2 ht ω)).symm
    change probeAVar B X X' R (Icc a b) (S.Z j ω) = _
    rw [hA_cut, hcut_sum]
    exact Finset.sum_congr rfl (fun k hk => hExtToOrig k)
  have hQk_ge : ∀ k ≤ K, Real.sqrt R ≤ Qk k := by
    intro k hk
    have hpow : probeShellQ K ≤ probeShellQ k := by
      unfold probeShellQ
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    exact (probeShellK_Q_ge hR0 hR1).trans hpow
  have hQk_ge' : ∀ k ∈ Finset.range (K + 1), Real.sqrt R ≤ Qk k := by
    intro k hk
    exact hQk_ge k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hSq_k : ∀ k ∈ Finset.range (K + 1), ∀ ω : Ω,
      (Ak k ω) ^ 2 ≤ (8 * C₀ / Qk k) * Ck k ω := by
    intro k hk ω
    by_cases hs0 : s = 0
    · have hb_le0 : b ≤ 0 := by simpa [hs0] using hbs
      have hb0 : b = 0 := le_antisymm hb_le0 (h0a.trans hab)
      have ha0 : a = 0 := le_antisymm (by simpa [hb0] using hab) h0a
      have hIcc0 : volume (Icc a b) = 0 := by
        rw [ha0, hb0]
        simp [Real.volume_Icc]
      have hAk0 : Ak k ω = 0 := by
        simpa [Ak] using setIntegral_measure_zero
          (fun t : ℝ => CharacteristicSample.probeShellCutIntegrand S X X' j R (Qk k) 2 2
            (ω, t)) hIcc0
      have hCk0 : Ck k ω = 0 := by
        simpa [Ck] using setIntegral_measure_zero
          (fun t : ℝ => CharacteristicSample.probeShellCutIntegrand S X X' j R (Qk k) 2 3
            (ω, t)) hIcc0
      rw [hAk0, hCk0]
      simp
    · have hs_pos : 0 < s := lt_of_le_of_ne h0s (Ne.symm hs0)
      exact hC₀ hN S R s hR0 hR1 hs_pos hsB hRlow TG i hIs0 j a b h0a hab hbs hlen
        (Q := Qk k) (probeShellQ_pos k) (probeShellQ_le_one k) (hQk_ge' k hk) ω
  have hAk_meas : ∀ k ∈ Finset.range (K + 1), Measurable (Ak k) := by
    intro k hk
    simpa [Ak, Qk] using measurable_probeShellCutIntegral (S := S) (X := X) (X' := X')
      (j := j) (R := R) (Q := Qk k) (c := 2) (ν := 2) (a := a) (b := b) hX hX'
  have hCk_meas : ∀ k ∈ Finset.range (K + 1), Measurable (Ck k) := by
    intro k hk
    simpa [Ck, Qk] using measurable_probeShellCutIntegral (S := S) (X := X) (X' := X')
      (j := j) (R := R) (Q := Qk k) (c := 2) (ν := 3) (a := a) (b := b) hX hX'
  have hAk_norm : ∀ k ∈ Finset.range (K + 1), ∀ ω : Ω,
      ‖Ak k ω‖ ≤ (b - a) * (2 / R) ^ 2 := by
    intro k hk ω
    simpa [Ak, Qk] using norm_probeShellCutIntegral_le S X X' j R (Qk k) 2 2
      hR0 (by norm_num) hab hX hX' ω
  have hCk_norm : ∀ k ∈ Finset.range (K + 1), ∀ ω : Ω,
      ‖Ck k ω‖ ≤ (b - a) * (2 / R) ^ 3 := by
    intro k hk ω
    simpa [Ck, Qk] using norm_probeShellCutIntegral_le S X X' j R (Qk k) 2 3
      hR0 (by norm_num) hab hX hX' ω
  have hAk2_int : ∀ k ∈ Finset.range (K + 1),
      Integrable (fun ω : Ω => (Ak k ω) ^ 2) S.P := by
    intro k hk
    have hmeas2 : Measurable (fun ω : Ω => (Ak k ω) ^ 2) := (hAk_meas k hk).pow_const 2
    refine Integrable.of_bound hmeas2.aestronglyMeasurable
      (((b - a) * (2 / R) ^ 2) ^ 2) ?_
    filter_upwards with ω
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hAk_norm k hk ω) 2
  have hCk_int : ∀ k ∈ Finset.range (K + 1), Integrable (Ck k) S.P := by
    intro k hk
    refine Integrable.of_bound (hCk_meas k hk).aestronglyMeasurable
      ((b - a) * (2 / R) ^ 3) ?_
    filter_upwards with ω
    exact hCk_norm k hk ω
  have hShell_k : ∀ k ∈ Finset.range (K + 1),
      (∫ ω, Ck k ω ∂S.P) ≤
        probeShellConst B C_ap * B.Cf * (b - a) * (Qk k) ^ 3 *
          (1 + Real.log (1 / R)) := by
    intro k hk
    have h := CharacteristicSample.integral_probeShellCutIntegrand_le
      (B := B) (N := N) (Ω := Ω) S X X' j (R := R) (Q := Qk k) (a := a) (b := b)
      (Cx := C_ap) hR0 hR1 (hQk_ge' k hk) (probeShellQ_le_one k) hab hsub hX hX'
      hC_ap_pos.le hXbdd
    simpa [Ck, Qk, X, X'] using h
  have hShell_k' : ∀ k ∈ Finset.range (K + 1),
      (∫ ω, Ck k ω ∂S.P) ≤
        P * B.Cf * (b - a) * (Qk k) ^ 3 * (1 + Real.log (1 / R)) := by
    intro k hk
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hQpow : 0 ≤ (Qk k) ^ 3 := pow_nonneg (probeShellQ_pos k).le 3
    let coef : ℝ := B.Cf * (b - a) * (Qk k) ^ 3 * (1 + Real.log (1 / R))
    have hcoef : 0 ≤ coef := by
      dsimp [coef]
      exact mul_nonneg (mul_nonneg (mul_nonneg B.hCf.le hba) hQpow) h1log_nonneg
    have hP : probeShellConst B C_ap ≤ P := le_max_left _ _
    calc (∫ ω, Ck k ω ∂S.P)
        ≤ probeShellConst B C_ap * B.Cf * (b - a) * (Qk k) ^ 3 *
            (1 + Real.log (1 / R)) := hShell_k k hk
      _ = probeShellConst B C_ap * coef := by dsimp [coef]; ring
      _ ≤ P * coef := mul_le_mul_of_nonneg_right hP hcoef
      _ = P * B.Cf * (b - a) * (Qk k) ^ 3 * (1 + Real.log (1 / R)) := by
          dsimp [coef]; ring
  have hQk_pos : ∀ k, 0 < Qk k := fun k => probeShellQ_pos k
  have hE_k : ∀ k ∈ Finset.range (K + 1),
      (∫ ω, (Ak k ω) ^ 2 ∂S.P) ≤ (8 * C₀ / Qk k) * (∫ ω, Ck k ω ∂S.P) := by
    intro k hk
    have hupper : Integrable (fun ω : Ω => (8 * C₀ / Qk k) * Ck k ω) S.P :=
      (hCk_int k hk).const_mul (8 * C₀ / Qk k)
    have hmono := integral_mono (hAk2_int k hk) hupper (fun ω => hSq_k k hk ω)
    calc (∫ ω, (Ak k ω) ^ 2 ∂S.P)
        ≤ ∫ ω, (8 * C₀ / Qk k) * Ck k ω ∂S.P := hmono
      _ = (8 * C₀ / Qk k) * (∫ ω, Ck k ω ∂S.P) := by
          rw [integral_const_mul]
  have hS_Q_pos : 0 < ∑ k ∈ Finset.range (K + 1), Qk k := by
    refine Finset.sum_pos (fun k _ => probeShellQ_pos k) ?_
    exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
  have hS_Q_le : (∑ k ∈ Finset.range (K + 1), Qk k) ≤ 2 := by
    simpa [Qk, probeShellQ] using probeSumRangeHalfPow (K + 1)
  have hlog_bound : 1 + Real.log (1 / R) ≤ 2 * probeLog N := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlogN : Real.log ((N : ℝ) ^ (-(1 / 2 : ℝ))) =
        -(1 / 2 : ℝ) * Real.log (N : ℝ) := by
      rw [Real.log_rpow hNpos]
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hNpos (-(1 / 2 : ℝ))) hRlow
    have hlogR : -(1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log R := by
      rwa [hlogN] at hlog
    have hlog_inv : Real.log (1 / R) = -Real.log R := by
      rw [one_div, Real.log_inv]
    have hL : probeLog N = Real.log (N : ℝ) := rfl
    have hLge : 1 ≤ probeLog N := probeLog_ge_one hN
    rw [hlog_inv, hL]
    linarith
  have hcs : ∀ ω : Ω, (Afun ω) ^ 2 ≤
      (∑ k ∈ Finset.range (K + 1), Qk k) *
        ∑ k ∈ Finset.range (K + 1), (Ak k ω) ^ 2 / Qk k := by
    intro ω
    have hsum : Afun ω = ∑ k ∈ Finset.range (K + 1), Ak k ω := hA_decomp ω
    have h := Finset.sq_sum_div_le_sum_sq_div (s := Finset.range (K + 1))
      (f := fun k => Ak k ω) (g := fun k => Qk k) (fun k _ => probeShellQ_pos k)
    have h2 : (∑ k ∈ Finset.range (K + 1), Ak k ω) ^ 2 ≤
        (∑ k ∈ Finset.range (K + 1), Qk k) *
          ∑ k ∈ Finset.range (K + 1), (Ak k ω) ^ 2 / Qk k := by
      have := (div_le_iff₀ hS_Q_pos).mp h
      rwa [mul_comm] at this
    simpa [hsum] using h2
  have hAfun_meas : Measurable Afun := by
    simpa [Afun, Function.comp_def, X, X'] using
      (measurable_probeAVar B X X' R hX hX').comp (S.hZ_meas j)
  have hAfun_bound : ∀ ω : Ω, ‖Afun ω‖ ≤ (K + 1) * ((b - a) * (2 / R) ^ 2) := by
    intro ω
    rw [hA_decomp ω]
    calc ‖∑ k ∈ Finset.range (K + 1), Ak k ω‖
        ≤ ∑ k ∈ Finset.range (K + 1), ‖Ak k ω‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (K + 1), (b - a) * (2 / R) ^ 2 :=
          Finset.sum_le_sum (fun k hk => hAk_norm k hk ω)
      _ = (K + 1) * ((b - a) * (2 / R) ^ 2) := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hAfun_sq_int : Integrable (fun ω : Ω => (Afun ω) ^ 2) S.P := by
    have hmeas2 : Measurable (fun ω : Ω => (Afun ω) ^ 2) := hAfun_meas.pow_const 2
    refine Integrable.of_bound hmeas2.aestronglyMeasurable
      (((K + 1) * ((b - a) * (2 / R) ^ 2)) ^ 2) ?_
    filter_upwards with ω
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hAfun_bound ω) 2
  have hT_int : Integrable (fun ω : Ω =>
      ∑ k ∈ Finset.range (K + 1), (Ak k ω) ^ 2 / Qk k) S.P := by
    exact integrable_finsetSum (Finset.range (K + 1))
      (fun k hk => (hAk2_int k hk).div_const (Qk k))
  have hUpper_int : Integrable (fun ω : Ω =>
      (∑ k ∈ Finset.range (K + 1), Qk k) *
        ∑ k ∈ Finset.range (K + 1), (Ak k ω) ^ 2 / Qk k) S.P :=
    hT_int.const_mul (∑ k ∈ Finset.range (K + 1), Qk k)
  have hmono : (∫ ω, (Afun ω) ^ 2 ∂S.P) ≤
      ∫ ω, (∑ k ∈ Finset.range (K + 1), Qk k) *
        ∑ k ∈ Finset.range (K + 1), (Ak k ω) ^ 2 / Qk k ∂S.P :=
    integral_mono hAfun_sq_int hUpper_int hcs
  have hsum_int : (∫ ω, (∑ k ∈ Finset.range (K + 1), Qk k) *
        ∑ k ∈ Finset.range (K + 1), (Ak k ω) ^ 2 / Qk k ∂S.P) =
      (∑ k ∈ Finset.range (K + 1), Qk k) *
        ∑ k ∈ Finset.range (K + 1), (∫ ω, (Ak k ω) ^ 2 ∂S.P) / Qk k := by
    calc ∫ ω, (∑ k ∈ Finset.range (K + 1), Qk k) *
          ∑ k ∈ Finset.range (K + 1), (Ak k ω) ^ 2 / Qk k ∂S.P
        = (∑ k ∈ Finset.range (K + 1), Qk k) *
            ∫ ω, ∑ k ∈ Finset.range (K + 1), (Ak k ω) ^ 2 / Qk k ∂S.P := by
            rw [integral_const_mul]
      _ = (∑ k ∈ Finset.range (K + 1), Qk k) *
            ∑ k ∈ Finset.range (K + 1), ∫ ω, (Ak k ω) ^ 2 / Qk k ∂S.P := by
            congr 1
            exact integral_finsetSum (Finset.range (K + 1))
              (fun k hk => (hAk2_int k hk).div_const (Qk k))
      _ = (∑ k ∈ Finset.range (K + 1), Qk k) *
            ∑ k ∈ Finset.range (K + 1), (∫ ω, (Ak k ω) ^ 2 ∂S.P) / Qk k := by
            congr 1
            refine Finset.sum_congr rfl ?_
            intro k hk
            rw [integral_div]
  have hterm_le : ∀ k ∈ Finset.range (K + 1),
      (∫ ω, (Ak k ω) ^ 2 ∂S.P) / Qk k ≤
        8 * C₀ * P * B.Cf * (b - a) * (Qk k) * (1 + Real.log (1 / R)) := by
    intro k hk
    have hQpos : 0 < Qk k := probeShellQ_pos k
    have hE := hE_k k hk
    have hSh := hShell_k' k hk
    have hcoef : 0 ≤ 8 * C₀ / (Qk k) ^ 2 := by positivity
    calc (∫ ω, (Ak k ω) ^ 2 ∂S.P) / Qk k
        ≤ ((8 * C₀ / Qk k) * ∫ ω, Ck k ω ∂S.P) / Qk k :=
          div_le_div_of_nonneg_right hE hQpos.le
      _ = (8 * C₀ / (Qk k) ^ 2) * ∫ ω, Ck k ω ∂S.P := by
          field_simp [ne_of_gt hQpos]
      _ ≤ (8 * C₀ / (Qk k) ^ 2) *
            (P * B.Cf * (b - a) * (Qk k) ^ 3 * (1 + Real.log (1 / R))) :=
          mul_le_mul_of_nonneg_left hSh hcoef
      _ = 8 * C₀ * P * B.Cf * (b - a) * (Qk k) * (1 + Real.log (1 / R)) := by
          field_simp [ne_of_gt hQpos]
  calc (∫ ω, (Afun ω) ^ 2 ∂S.P)
      ≤ ∫ ω, (∑ k ∈ Finset.range (K + 1), Qk k) *
          ∑ k ∈ Finset.range (K + 1), (Ak k ω) ^ 2 / Qk k ∂S.P := hmono
    _ = (∑ k ∈ Finset.range (K + 1), Qk k) *
          ∑ k ∈ Finset.range (K + 1), (∫ ω, (Ak k ω) ^ 2 ∂S.P) / Qk k := hsum_int
    _ ≤ (∑ k ∈ Finset.range (K + 1), Qk k) *
          ∑ k ∈ Finset.range (K + 1),
            8 * C₀ * P * B.Cf * (b - a) * (Qk k) * (1 + Real.log (1 / R)) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) hS_Q_pos.le
    _ = (∑ k ∈ Finset.range (K + 1), Qk k) *
          (8 * C₀ * P * B.Cf * (b - a) * (1 + Real.log (1 / R))) *
            ∑ k ∈ Finset.range (K + 1), Qk k := by
          have hfactor : (∑ k ∈ Finset.range (K + 1),
              8 * C₀ * P * B.Cf * (b - a) * (Qk k) * (1 + Real.log (1 / R))) =
              (8 * C₀ * P * B.Cf * (b - a) * (1 + Real.log (1 / R))) *
                ∑ k ∈ Finset.range (K + 1), Qk k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro k hk
            ring
          rw [hfactor]
          ring
    _ ≤ 2 * (8 * C₀ * P * B.Cf * (2 * probeH N) * (2 * probeLog N)) * 2 := by
          have hA_le : 8 * C₀ * P * B.Cf * (b - a) * (1 + Real.log (1 / R)) ≤
              8 * C₀ * P * B.Cf * (2 * probeH N) * (2 * probeLog N) := by
            have h1 : 8 * C₀ * P * B.Cf * (b - a) ≤
                8 * C₀ * P * B.Cf * (2 * probeH N) :=
              mul_le_mul_of_nonneg_left hlen hCpre8
            calc 8 * C₀ * P * B.Cf * (b - a) * (1 + Real.log (1 / R))
                ≤ 8 * C₀ * P * B.Cf * (2 * probeH N) * (1 + Real.log (1 / R)) :=
                  mul_le_mul_of_nonneg_right h1 h1log_nonneg
              _ ≤ 8 * C₀ * P * B.Cf * (2 * probeH N) * (2 * probeLog N) := by
                  exact mul_le_mul_of_nonneg_left hlog_bound
                    (mul_nonneg hCpre8
                      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
                        (probeH_pos (by omega : 1 < N)).le))
          have hS_Q_nonneg : 0 ≤ ∑ k ∈ Finset.range (K + 1), Qk k := hS_Q_pos.le
          have hA_nonneg : 0 ≤ 8 * C₀ * P * B.Cf * (b - a) * (1 + Real.log (1 / R)) :=
            mul_nonneg (mul_nonneg hCpre8 (sub_nonneg.mpr hab)) h1log_nonneg
          calc (∑ k ∈ Finset.range (K + 1), Qk k) *
                (8 * C₀ * P * B.Cf * (b - a) * (1 + Real.log (1 / R))) *
                  ∑ k ∈ Finset.range (K + 1), Qk k
              ≤ 2 * (8 * C₀ * P * B.Cf * (b - a) * (1 + Real.log (1 / R))) *
                  (∑ k ∈ Finset.range (K + 1), Qk k) := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hS_Q_le hA_nonneg) hS_Q_nonneg
            _ ≤ 2 * (8 * C₀ * P * B.Cf * (2 * probeH N) * (2 * probeLog N)) *
                  (∑ k ∈ Finset.range (K + 1), Qk k) := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hA_le (by norm_num)) hS_Q_nonneg
            _ ≤ 2 * (8 * C₀ * P * B.Cf * (2 * probeH N) * (2 * probeLog N)) * 2 := by
                have hh : 0 ≤ 2 * probeH N :=
                  mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
                    (probeH_pos (by omega : 1 < N)).le
                have hL : 0 ≤ 2 * probeLog N :=
                  mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
                    (probeLog_pos (by omega : 1 < N)).le
                have hA'_nonneg : 0 ≤ 8 * C₀ * P * B.Cf * (2 * probeH N) *
                    (2 * probeLog N) := mul_nonneg (mul_nonneg hCpre8 hh) hL
                exact mul_le_mul_of_nonneg_left hS_Q_le
                  (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA'_nonneg)
    _ = 128 * C₀ * P * B.Cf * probeH N * probeLog N := by ring
    _ ≤ C * probeH N * probeLog N := by
          have hle : 128 * C₀ * P * B.Cf ≤ C := by
            dsimp [C]
            linarith
          have hle1 : 128 * C₀ * P * B.Cf * probeH N ≤ C * probeH N :=
            mul_le_mul_of_nonneg_right hle (probeH_pos (by omega : 1 < N)).le
          exact mul_le_mul_of_nonneg_right hle1 (probeLog_pos (by omega : 1 < N)).le
/-- **Mean and second moment of `A = ∫_{J' ∩ {r ≥ d/2}} r^{-2}`.**  This is the direct spatial
integration of the paper (`E A = O(h)`, `E A^2 = O(h L)`); the second-moment estimate uses the
ordered-impulse inequality on dyadic shells of `b` together with the deterministic shell
duration bound. -/
lemma probeAVar_mean_and_second (B : VlasovBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        R * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt R →
        0 ≤ s → s ≤ B.T →
        ∀ {k : ℕ} (TG : TestGroup k) (i : Fin k),
          IsProbeMember B N k_star R s TG i →
          ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
          ∀ j : Fin N,
            (∫ ω, probeAVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω) ∂S.P ≤
                C * probeH N) ∧
            (∫ ω, (probeAVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P ≤
                C * probeH N * probeLog N) := by
  obtain ⟨Cm, hCm_pos, hCm⟩ := probeAVar_mean_le B k_star
  obtain ⟨Cs, hCs_pos, hCs⟩ := probeAVar_second_le B k_star
  let C : ℝ := max Cm Cs + 1
  have hCpos : 0 < C := by
    have hmax : 0 < max Cm Cs := lt_of_lt_of_le hCm_pos (le_max_left Cm Cs)
    dsimp [C]
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro N hN Ω _ S R s hR0 hR1 hRlow hRL2 h0s hsB k TG i hIs a b h0a hab hbs hlen j
  have hmean := hCm hN S R s hR0 hR1 hRlow hRL2 h0s hsB TG i hIs j a b h0a hab hbs hlen
  have hsecond := hCs hN S R s hR0 hR1 hRlow hRL2 h0s hsB TG i hIs a b h0a hab hbs hlen j
  constructor
  · refine hmean.trans ?_
    have hle : Cm ≤ C := by
      have hmax : Cm ≤ max Cm Cs := le_max_left Cm Cs
      dsimp [C]
      linarith
    exact mul_le_mul_of_nonneg_right hle (probeH_pos (by omega : 1 < N)).le
  · refine hsecond.trans ?_
    have hle : Cs ≤ C := by
      have hmax : Cs ≤ max Cm Cs := le_max_right Cm Cs
      dsimp [C]
      linarith
    have hle1 : Cs * probeH N ≤ C * probeH N :=
      mul_le_mul_of_nonneg_right hle (probeH_pos (by omega : 1 < N)).le
    exact mul_le_mul_of_nonneg_right hle1 (probeLog_pos (by omega : 1 < N)).le

set_option maxHeartbeats 1200000 in
/-- Mean bound `E[R ∫ r^{-3}] = O(R h L)`. -/
private lemma probeThirdVar_mean_le (B : VlasovBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        R * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt R →
        0 ≤ s → s ≤ B.T →
        ∀ {k : ℕ} (TG : TestGroup k) (i : Fin k),
          IsProbeMember B N k_star R s TG i →
          ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
          ∀ j : Fin N,
            (∫ ω, probeThirdVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω) ∂S.P) ≤
              C * R * probeLog N * probeH N := by
  obtain ⟨C_ap, hC_ap_pos, hGM⟩ :=
    TestGroup.lemma_1_2 k_star B.L0 1 B.C0 B.Emax B.hL0 (by norm_num)
      (by linarith [B.hC0]) B.hEmax
  let P : ℝ := max (probeShellConst B C_ap) 0
  have hP_nonneg : 0 ≤ P := le_max_right _ _
  let C : ℝ := 8 * P * B.Cf + 1
  have hBcoef : 0 ≤ P * B.Cf := mul_nonneg hP_nonneg B.hCf.le
  have h8Bcoef : 0 ≤ 8 * P * B.Cf :=
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hP_nonneg) B.hCf.le
  have hCpos : 0 < C := by
    dsimp [C]
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro N hN Ω _ S R s hR0 hR1 hRlow hRL2 h0s hsB k TG i hIs a b h0a hab hbs hlen j
  haveI : IsProbabilityMeasure S.P := S.hP
  have hIs0 : IsProbeMember B N k_star R s TG i := hIs
  rcases hIs with ⟨hk, hnet⟩
  simp only [IsNetGroup] at hnet
  rcases hnet with ⟨hTN, hTt, hL0, hC0, hEmax, hG, hcls, hF, hg⟩
  let X : ℝ → R3 := TG.x i
  let X' : ℝ → R3 := TG.v i
  have hX : ContinuousOn X (Icc a b) := by
    have h : ContinuousOn (TG.x i) (Icc (0 : ℝ) s) := by
      simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hx_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hX' : ContinuousOn X' (Icc a b) := by
    have h : ContinuousOn (TG.v i) (Icc (0 : ℝ) s) := by
      simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hv_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hsub : Icc a b ⊆ Icc (0 : ℝ) B.T :=
    fun t ht => ⟨h0a.trans ht.1, (ht.2.trans hbs).trans hsB⟩
  have hTGbound : ∀ t ∈ Icc a b, ‖TG.x i t‖ ≤ C_ap := by
    intro t ht
    have htJ : t ∈ TG.J := by
      have ht0s : t ∈ Icc (0 : ℝ) s := ⟨h0a.trans ht.1, ht.2.trans hbs⟩
      simpa [GroupSystem.J, TG.ht₀, hTt] using ht0s
    have h := (hGM k hk TG hL0 hG hC0 hEmax).1 i t htJ
    exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) h
  have hXbdd : ∀ t ∈ Icc a b, ‖TG.x i t‖ ≤ C_ap := hTGbound
  have hlog_nonneg : 0 ≤ Real.log (1 / R) := by
    have h1R : (1 : ℝ) ≤ 1 / R := by
      rw [le_div_iff₀ hR0]
      linarith
    exact Real.log_nonneg h1R
  have h1log_nonneg : 0 ≤ 1 + Real.log (1 / R) := by linarith
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  let K : ℕ := probeShellK R
  let Qk : ℕ → ℝ := fun k => probeShellQ k
  let Ck : ℕ → Ω → ℝ := fun k ω => ∫ t in Icc a b,
      CharacteristicSample.probeShellCutIntegrand S X X' j R (Qk k) 2 3 (ω, t)
  have hcongr_shell : ∀ (Q : ℝ) (ν : ℕ) {t : ℝ}, t ∈ Icc a b → ∀ ω : Ω,
      CharacteristicSample.probeShellCutIntegrand S X X' j R Q 2 ν (ω, t) =
        CharacteristicSample.probeShellCutIntegrand S Xe X'e j R Q 2 ν (ω, t) := by
    intro Q ν t ht ω
    have hXeq : Xe t = X t := extendByZero_eq ht
    have hX'eq : X'e t = X' t := extendByZero_eq ht
    have hB_eq : probeB R X'e (fun u => S.U j u ω) t =
        probeB R X' (fun u => S.U j u ω) t := by simp [probeB, hX'eq]
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t =
        probeR X (fun u => S.Y j u ω) t := by simp [probeR, hXeq]
    have hD_eq : probeD R X'e (fun u => S.U j u ω) t =
        probeD R X' (fun u => S.U j u ω) t := by
      simp only [probeD]
      rw [probeB_congr_point hX'eq]
    simp [CharacteristicSample.probeShellCutIntegrand, CharacteristicSample.probeCutIntegrand,
      hB_eq, hR_eq, hD_eq]
  have hthird_decomp : ∀ ω : Ω,
      probeThirdVar B X X' R (Icc a b) (S.Z j ω) = R * ∑ k ∈ Finset.range (K + 1), Ck k ω := by
    intro ω
    have hraw := probeRawIntegral_eq_cutIntegral S X X' j R 3 hR0 hsub hX hX' ω
    have hthird_eq : probeThirdVar B X X' R (Icc a b) (S.Z j ω) =
        R * probeRawIntegral X (fun u => S.Y j u ω) (Icc a b ∩
          {t | probeD R X' (fun u => S.U j u ω) t / 2 ≤
            probeR X (fun u => S.Y j u ω) t}) 3 := by
      simp [probeThirdVar, CharacteristicSample.Y, CharacteristicSample.U]
    have hshellsum : ∀ t : ℝ,
        CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 3 (ω, t) =
          ∑ k ∈ Finset.range (K + 1),
            CharacteristicSample.probeShellCutIntegrand S Xe X'e j R (Qk k) 2 3 (ω, t) := by
      intro t
      exact probeShell_sum_eq B S Xe X'e j R 3 ω t hR0 hR1
    have hIntExt : ∀ k ∈ Finset.range (K + 1),
        IntegrableOn (fun t : ℝ => CharacteristicSample.probeShellCutIntegrand S Xe X'e j R
            (Qk k) 2 3 (ω, t)) (Icc a b) volume := by
      intro k hk
      have hIntOrig := integrableOn_probeShellCutIntegrand S X X' j R (Qk k) 2 3
        hR0 (by norm_num) hX hX' ω
      refine hIntOrig.congr_fun (fun t ht => hcongr_shell (Qk k) 3 ht ω) measurableSet_Icc
    have hcut_sum : (∫ t in Icc a b,
          CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 3 (ω, t)) =
        ∑ k ∈ Finset.range (K + 1),
          ∫ t in Icc a b, CharacteristicSample.probeShellCutIntegrand S Xe X'e j R
            (Qk k) 2 3 (ω, t) := by
      have hfun : (fun t : ℝ => CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 3 (ω, t)) =
          fun t : ℝ => ∑ k ∈ Finset.range (K + 1),
            CharacteristicSample.probeShellCutIntegrand S Xe X'e j R (Qk k) 2 3 (ω, t) := by
        funext t
        exact hshellsum t
      rw [hfun]
      exact integral_finsetSum (μ := volume.restrict (Icc a b)) (s := Finset.range (K + 1))
        (f := fun k t => CharacteristicSample.probeShellCutIntegrand S Xe X'e j R
            (Qk k) 2 3 (ω, t)) (fun k hk => hIntExt k hk)
    have hExtToOrig : ∀ k,
        (∫ t in Icc a b, CharacteristicSample.probeShellCutIntegrand S Xe X'e j R
            (Qk k) 2 3 (ω, t)) =
          ∫ t in Icc a b, CharacteristicSample.probeShellCutIntegrand S X X' j R
            (Qk k) 2 3 (ω, t) := by
      intro k
      exact (setIntegral_congr_fun measurableSet_Icc
        (fun t ht => hcongr_shell (Qk k) 3 ht ω)).symm
    rw [hthird_eq, hraw, hcut_sum]
    congr 1
    exact Finset.sum_congr rfl (fun k hk => hExtToOrig k)
  have hQk_ge : ∀ k ≤ K, Real.sqrt R ≤ Qk k := by
    intro k hk
    have hpow : probeShellQ K ≤ probeShellQ k := by
      unfold probeShellQ
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    exact (probeShellK_Q_ge hR0 hR1).trans hpow
  have hQk_ge' : ∀ k ∈ Finset.range (K + 1), Real.sqrt R ≤ Qk k := by
    intro k hk
    exact hQk_ge k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hCk_meas : ∀ k ∈ Finset.range (K + 1), Measurable (Ck k) := by
    intro k hk
    simpa [Ck, Qk] using measurable_probeShellCutIntegral (S := S) (X := X) (X' := X')
      (j := j) (R := R) (Q := Qk k) (c := 2) (ν := 3) (a := a) (b := b) hX hX'
  have hCk_norm : ∀ k ∈ Finset.range (K + 1), ∀ ω : Ω,
      ‖Ck k ω‖ ≤ (b - a) * (2 / R) ^ 3 := by
    intro k hk ω
    simpa [Ck, Qk] using norm_probeShellCutIntegral_le S X X' j R (Qk k) 2 3
      hR0 (by norm_num) hab hX hX' ω
  have hCk_int : ∀ k ∈ Finset.range (K + 1), Integrable (Ck k) S.P := by
    intro k hk
    refine Integrable.of_bound (hCk_meas k hk).aestronglyMeasurable
      ((b - a) * (2 / R) ^ 3) ?_
    filter_upwards with ω
    exact hCk_norm k hk ω
  have hShell_k : ∀ k ∈ Finset.range (K + 1),
      (∫ ω, Ck k ω ∂S.P) ≤
        P * B.Cf * (b - a) * (Qk k) ^ 3 * (1 + Real.log (1 / R)) := by
    intro k hk
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hQpow : 0 ≤ (Qk k) ^ 3 := pow_nonneg (probeShellQ_pos k).le 3
    let coef : ℝ := B.Cf * (b - a) * (Qk k) ^ 3 * (1 + Real.log (1 / R))
    have hcoef : 0 ≤ coef := by
      dsimp [coef]
      exact mul_nonneg (mul_nonneg (mul_nonneg B.hCf.le hba) hQpow) h1log_nonneg
    have hP : probeShellConst B C_ap ≤ P := le_max_left _ _
    have h := CharacteristicSample.integral_probeShellCutIntegrand_le
      (B := B) (N := N) (Ω := Ω) S X X' j (R := R) (Q := Qk k) (a := a) (b := b)
      (Cx := C_ap) hR0 hR1 (hQk_ge' k hk) (probeShellQ_le_one k) hab hsub hX hX'
      hC_ap_pos.le hXbdd
    have h' : (∫ ω, Ck k ω ∂S.P) ≤
        probeShellConst B C_ap * B.Cf * (b - a) * (Qk k) ^ 3 *
          (1 + Real.log (1 / R)) := by
      simpa [Ck, Qk, X, X'] using h
    calc (∫ ω, Ck k ω ∂S.P)
        ≤ probeShellConst B C_ap * B.Cf * (b - a) * (Qk k) ^ 3 *
            (1 + Real.log (1 / R)) := h'
      _ = probeShellConst B C_ap * coef := by dsimp [coef]; ring
      _ ≤ P * coef := mul_le_mul_of_nonneg_right hP hcoef
      _ = P * B.Cf * (b - a) * (Qk k) ^ 3 * (1 + Real.log (1 / R)) := by
          dsimp [coef]; ring
  have hS_Q_le : (∑ k ∈ Finset.range (K + 1), Qk k) ≤ 2 := by
    simpa [Qk, probeShellQ] using probeSumRangeHalfPow (K + 1)
  have hQ3_le : (∑ k ∈ Finset.range (K + 1), (Qk k) ^ 3) ≤ 2 := by
    refine (Finset.sum_le_sum ?_).trans hS_Q_le
    intro k hk
    exact pow_le_of_le_one (probeShellQ_pos k).le (probeShellQ_le_one k) (by norm_num)
  have hlog_bound : 1 + Real.log (1 / R) ≤ 2 * probeLog N := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlogN : Real.log ((N : ℝ) ^ (-(1 / 2 : ℝ))) =
        -(1 / 2 : ℝ) * Real.log (N : ℝ) := by
      rw [Real.log_rpow hNpos]
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hNpos (-(1 / 2 : ℝ))) hRlow
    have hlogR : -(1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log R := by
      rwa [hlogN] at hlog
    have hlog_inv : Real.log (1 / R) = -Real.log R := by
      rw [one_div, Real.log_inv]
    have hL : probeLog N = Real.log (N : ℝ) := rfl
    have hLge : 1 ≤ probeLog N := probeLog_ge_one hN
    rw [hlog_inv, hL]
    linarith
  have hIntSum : (∫ ω, (∑ k ∈ Finset.range (K + 1), Ck k ω) ∂S.P) =
      ∑ k ∈ Finset.range (K + 1), (∫ ω, Ck k ω ∂S.P) :=
    integral_finsetSum (Finset.range (K + 1)) (fun k hk => hCk_int k hk)
  have hE_decomp : (∫ ω, probeThirdVar B X X' R (Icc a b) (S.Z j ω) ∂S.P) =
      R * ∫ ω, (∑ k ∈ Finset.range (K + 1), Ck k ω) ∂S.P := by
    rw [show (fun ω : Ω => probeThirdVar B X X' R (Icc a b) (S.Z j ω)) =
        fun ω : Ω => R * ∑ k ∈ Finset.range (K + 1), Ck k ω from funext hthird_decomp]
    rw [integral_const_mul]
  have hsum_le : (∫ ω, (∑ k ∈ Finset.range (K + 1), Ck k ω) ∂S.P) ≤
      P * B.Cf * (b - a) * (1 + Real.log (1 / R)) *
        ∑ k ∈ Finset.range (K + 1), (Qk k) ^ 3 := by
    have hfactor : (∑ k ∈ Finset.range (K + 1),
          P * B.Cf * (b - a) * (Qk k) ^ 3 * (1 + Real.log (1 / R))) =
        P * B.Cf * (b - a) * (1 + Real.log (1 / R)) *
          ∑ k ∈ Finset.range (K + 1), (Qk k) ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k hk
      ring
    rw [hIntSum]
    calc ∑ k ∈ Finset.range (K + 1), (∫ ω, Ck k ω ∂S.P)
        ≤ ∑ k ∈ Finset.range (K + 1),
            P * B.Cf * (b - a) * (Qk k) ^ 3 * (1 + Real.log (1 / R)) :=
          Finset.sum_le_sum hShell_k
      _ = _ := hfactor
  calc (∫ ω, probeThirdVar B X X' R (Icc a b) (S.Z j ω) ∂S.P)
      = R * ∫ ω, (∑ k ∈ Finset.range (K + 1), Ck k ω) ∂S.P := hE_decomp
    _ ≤ R * (P * B.Cf * (b - a) * (1 + Real.log (1 / R)) *
          ∑ k ∈ Finset.range (K + 1), (Qk k) ^ 3) :=
        mul_le_mul_of_nonneg_left hsum_le hR0.le
    _ ≤ R * (P * B.Cf * (2 * probeH N) * (2 * probeLog N) * 2) := by
        have hba_le : b - a ≤ 2 * probeH N := hlen
        have h1 : P * B.Cf * (b - a) * (1 + Real.log (1 / R)) *
              ∑ k ∈ Finset.range (K + 1), (Qk k) ^ 3 ≤
            P * B.Cf * (2 * probeH N) * (2 * probeLog N) * 2 := by
          have hH : 0 ≤ 2 * probeH N :=
            mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (probeH_pos (by omega : 1 < N)).le
          have hL : 0 ≤ 2 * probeLog N :=
            mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (probeLog_pos (by omega : 1 < N)).le
          have hQ3 : 0 ≤ ∑ k ∈ Finset.range (K + 1), (Qk k) ^ 3 := by
            refine Finset.sum_nonneg ?_
            intro k hk
            exact pow_nonneg (probeShellQ_pos k).le 3
          have h1' : P * B.Cf * (b - a) ≤ P * B.Cf * (2 * probeH N) :=
            mul_le_mul_of_nonneg_left hba_le hBcoef
          have h2 : P * B.Cf * (b - a) * (1 + Real.log (1 / R)) ≤
              P * B.Cf * (2 * probeH N) * (1 + Real.log (1 / R)) :=
            mul_le_mul_of_nonneg_right h1' h1log_nonneg
          have h3 : P * B.Cf * (2 * probeH N) * (1 + Real.log (1 / R)) ≤
              P * B.Cf * (2 * probeH N) * (2 * probeLog N) :=
            mul_le_mul_of_nonneg_left hlog_bound (mul_nonneg hBcoef hH)
          have h4 : P * B.Cf * (b - a) * (1 + Real.log (1 / R)) ≤
              P * B.Cf * (2 * probeH N) * (2 * probeLog N) := h2.trans h3
          calc P * B.Cf * (b - a) * (1 + Real.log (1 / R)) *
                ∑ k ∈ Finset.range (K + 1), (Qk k) ^ 3
              ≤ P * B.Cf * (2 * probeH N) * (2 * probeLog N) *
                  ∑ k ∈ Finset.range (K + 1), (Qk k) ^ 3 :=
                mul_le_mul_of_nonneg_right h4 hQ3
            _ ≤ P * B.Cf * (2 * probeH N) * (2 * probeLog N) * 2 :=
                mul_le_mul_of_nonneg_left hQ3_le (by
                  exact mul_nonneg (mul_nonneg hBcoef hH) hL)
        exact mul_le_mul_of_nonneg_left h1 hR0.le
    _ = 8 * P * B.Cf * R * probeLog N * probeH N := by ring
    _ ≤ C * R * probeLog N * probeH N := by
        have hle : 8 * P * B.Cf ≤ C := by
          dsimp [C]
          linarith
        have hleR : 8 * P * B.Cf * R ≤ C * R :=
          mul_le_mul_of_nonneg_right hle hR0.le
        have hleRL : 8 * P * B.Cf * R * probeLog N ≤ C * R * probeLog N :=
          mul_le_mul_of_nonneg_right hleR (probeLog_pos (by omega : 1 < N)).le
        exact mul_le_mul_of_nonneg_right hleRL (probeH_pos (by omega : 1 < N)).le
set_option maxHeartbeats 1200000 in
/-- Integrability of a fixed-time full cut integrand on a bounded interval. -/
private lemma integrableOn_probeCutIntegrand
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R : ℝ) (ν : ℕ) {a b : ℝ}
    (hR : 0 < R)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) (ω : Ω) :
    IntegrableOn (fun t : ℝ =>
      CharacteristicSample.probeCutIntegrand S (extendByZero X a b)
        (extendByZero X' a b) j R 2 ν (ω, t)) (Icc a b) volume := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX
  have hX'e : Measurable X'e := measurable_extendByZero hX'
  have hjoint : Measurable
      (CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 ν) :=
    CharacteristicSample.measurable_probeCutIntegrand S Xe X'e j R 2 ν hXe hX'e
  have hv : Measurable (fun t : ℝ => (ω, t)) := measurable_const.prodMk measurable_id
  have hmeas : Measurable (fun t : ℝ =>
      CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 ν (ω, t)) :=
    hjoint.comp hv
  have hIccfin : volume (Icc a b) < ⊤ := measure_Icc_lt_top
  haveI : IsFiniteMeasure (volume.restrict (Icc a b)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact hIccfin
  have h : Integrable (fun t : ℝ =>
      CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 ν (ω, t))
      (volume.restrict (Icc a b)) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((2 / R) ^ ν) ?_
    filter_upwards with t
    exact CharacteristicSample.norm_probeCutIntegrand_le S Xe X'e j hR (by norm_num) ν (ω, t)
  simpa [Xe, X'e, IntegrableOn] using h

set_option maxHeartbeats 1200000 in
/-- Uniform bound on `probeAVar`. -/
private lemma norm_probeAVar_le
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R : ℝ) {a b : ℝ} (hR : 0 < R) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T)
    (hab : a ≤ b) (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) (ω : Ω) :
    ‖probeAVar B X X' R (Icc a b) (S.Z j ω)‖ ≤ (b - a) * (2 / R) ^ 2 := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hA := probeAVar_eq_cutIntegral S X X' j R hR hsub hX hX' ω
  rw [hA]
  have hint := integrableOn_probeCutIntegrand S X X' j R 2 hR hX hX' ω
  have hint' : IntegrableOn (fun t : ℝ =>
      CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t)) (Icc a b) volume := by
    simpa [Xe, X'e] using hint
  have hint_norm := hint'.norm
  have hIccfin : volume (Icc a b) < ⊤ := measure_Icc_lt_top
  have hint_const : IntegrableOn (fun _ : ℝ => (2 / R) ^ 2) (Icc a b) volume :=
    integrableOn_const (s := Icc a b) hIccfin.ne
  have hmono := integral_mono hint_norm hint_const
    (fun t => CharacteristicSample.norm_probeCutIntegrand_le S Xe X'e j hR (by norm_num) 2 (ω, t))
  calc ‖∫ t in Icc a b,
          CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t)‖
      = ‖∫ t, CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t)
            ∂(volume.restrict (Icc a b))‖ := rfl
    _ ≤ ∫ t, ‖CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t)‖
          ∂(volume.restrict (Icc a b)) := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (2 / R) ^ 2 ∂(volume.restrict (Icc a b)) := hmono
    _ = (b - a) * (2 / R) ^ 2 := by
        rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
          Real.volume_real_Icc_of_le hab]

set_option maxHeartbeats 1200000 in
/-- Pointwise comparison of the third moment observable with the `A` observable. -/
private lemma probeThirdVar_le_two_probeAVar
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R : ℝ) {a b : ℝ} (hR : 0 < R) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) (ω : Ω) :
    probeThirdVar B X X' R (Icc a b) (S.Z j ω) ≤
      2 * probeAVar B X X' R (Icc a b) (S.Z j ω) := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hthird_eq : probeThirdVar B X X' R (Icc a b) (S.Z j ω) =
      R * ∫ t in Icc a b, CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 3 (ω, t) := by
    have hraw := probeRawIntegral_eq_cutIntegral S X X' j R 3 hR hsub hX hX' ω
    unfold probeThirdVar
    change R * probeRawIntegral X (fun u => S.Y j u ω) (Icc a b ∩
        {t | probeD R X' (fun u => S.U j u ω) t / 2 ≤
          probeR X (fun u => S.Y j u ω) t}) 3 =
      R * ∫ t in Icc a b, CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 3 (ω, t)
    rw [hraw]
  have hA_eq : probeAVar B X X' R (Icc a b) (S.Z j ω) =
      ∫ t in Icc a b, CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t) :=
    probeAVar_eq_cutIntegral S X X' j R hR hsub hX hX' ω
  have hpoint : ∀ t : ℝ, R * CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 3 (ω, t) ≤
      2 * CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t) := by
    intro t
    unfold CharacteristicSample.probeCutIntegrand
    by_cases hc : probeD R X'e (fun u => S.U j u ω) t / 2 ≤
        probeR Xe (fun u => S.Y j u ω) t
    · rw [if_pos hc, if_pos hc]
      have hdpos := le_probeD hR X'e (fun u => S.U j u ω) t
      have hrpos : 0 < probeR Xe (fun u => S.Y j u ω) t := by
        have hdpos' : 0 < probeD R X'e (fun u => S.U j u ω) t :=
          lt_of_lt_of_le hR hdpos
        have : 0 < probeD R X'e (fun u => S.U j u ω) t / 2 := by linarith
        linarith
      have hRle : R ≤ 2 * probeR Xe (fun u => S.Y j u ω) t := by
        linarith [le_probeD hR X'e (fun u => S.U j u ω) t, hc]
      have hinv : R * (probeR Xe (fun u => S.Y j u ω) t ^ 3)⁻¹ ≤
          2 * (probeR Xe (fun u => S.Y j u ω) t ^ 2)⁻¹ := by
        field_simp [ne_of_gt hrpos]
        nlinarith [hRle]
      -- match the post-`rw` goal
      simpa using hinv
    · simp [hc]
  have hint3 := integrableOn_probeCutIntegrand S X X' j R 3 hR hX hX' ω
  have hint2 := integrableOn_probeCutIntegrand S X X' j R 2 hR hX hX' ω
  have hint3' : IntegrableOn (fun t : ℝ =>
      CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 3 (ω, t)) (Icc a b) volume := by
    simpa [Xe, X'e] using hint3
  have hint2' : IntegrableOn (fun t : ℝ =>
      CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t)) (Icc a b) volume := by
    simpa [Xe, X'e] using hint2
  have hmono : (∫ t in Icc a b, R *
        CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 3 (ω, t)) ≤
      ∫ t in Icc a b, 2 * CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t) :=
    integral_mono (hint3'.const_mul R) (hint2'.const_mul 2) hpoint
  rw [hthird_eq, hA_eq]
  calc R * ∫ t in Icc a b, CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 3 (ω, t)
      = ∫ t in Icc a b, R * CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 3 (ω, t) := by
          rw [integral_const_mul]
    _ ≤ ∫ t in Icc a b, 2 * CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t) := hmono
    _ = 2 * ∫ t in Icc a b, CharacteristicSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t) := by
          rw [integral_const_mul]

set_option maxHeartbeats 1200000 in
/-- The squared third-moment observable is dominated by `4` times the squared `A` observable. -/
private lemma probeThirdVar_sq_integral_le
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R : ℝ) {a b : ℝ} (hR : 0 < R) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T)
    (hab : a ≤ b) (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    (∫ ω, (probeThirdVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P) ≤
      4 * ∫ ω, (probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P := by
  classical
  haveI : IsProbabilityMeasure S.P := S.hP
  have hA_meas : Measurable (fun ω : Ω => probeAVar B X X' R (Icc a b) (S.Z j ω)) := by
    simpa [Function.comp_def] using
      (measurable_probeAVar B X X' R hX hX').comp (S.hZ_meas j)
  have hA_bound : ∀ ω : Ω,
      ‖probeAVar B X X' R (Icc a b) (S.Z j ω)‖ ≤ (b - a) * (2 / R) ^ 2 :=
    fun ω => norm_probeAVar_le S X X' j R hR hsub hab hX hX' ω
  have hA2_int : Integrable (fun ω : Ω =>
      (probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2) S.P := by
    refine Integrable.of_bound (hA_meas.pow_const 2).aestronglyMeasurable
      (((b - a) * (2 / R) ^ 2) ^ 2) ?_
    filter_upwards with ω
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hA_bound ω) 2
  have hthird_nonneg : ∀ ω : Ω,
      0 ≤ probeThirdVar B X X' R (Icc a b) (S.Z j ω) := by
    intro ω
    unfold probeThirdVar
    refine mul_nonneg hR.le ?_
    unfold probeRawIntegral
    refine integral_nonneg (fun t => ?_)
    exact inv_nonneg.mpr (pow_nonneg (probeR_nonneg X (fun u => (B.Φ u (S.Z j ω)).1) t) 3)
  have hthird_sq_le : ∀ ω : Ω,
      (probeThirdVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ≤
        4 * (probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 := by
    intro ω
    have hle := probeThirdVar_le_two_probeAVar S X X' j R hR hsub hX hX' ω
    have hsq := pow_le_pow_left₀ (hthird_nonneg ω) hle 2
    calc (probeThirdVar B X X' R (Icc a b) (S.Z j ω)) ^ 2
        ≤ (2 * probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 := hsq
      _ = 4 * (probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 := by ring
  have hUpper_int : Integrable (fun ω : Ω =>
      4 * (probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2) S.P :=
    hA2_int.const_mul 4
  have hmono : (∫ ω, (probeThirdVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P) ≤
      ∫ ω, 4 * (probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P :=
    integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun ω => sq_nonneg _) hUpper_int
      (Filter.Eventually.of_forall hthird_sq_le)
  calc (∫ ω, (probeThirdVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P)
      ≤ ∫ ω, 4 * (probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P := hmono
    _ = 4 * ∫ ω, (probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P := by
        rw [integral_const_mul]

/-- **Mean and second moment of `R ∫_{J' ∩ {r ≥ d/2}} r^{-3}`**; both are `O(R L h)` and
`O(h L)` respectively. -/
lemma probeThirdVar_mean_and_second (B : VlasovBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        R * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt R →
        0 ≤ s → s ≤ B.T →
        ∀ {k : ℕ} (TG : TestGroup k) (i : Fin k),
          IsProbeMember B N k_star R s TG i →
          ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
          ∀ j : Fin N,
            (∫ ω, probeThirdVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω) ∂S.P ≤
                C * R * probeLog N * probeH N) ∧
            (∫ ω, (probeThirdVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P ≤
                C * probeH N * probeLog N) := by
  obtain ⟨Cm, hCm_pos, hCm⟩ := probeThirdVar_mean_le B k_star
  obtain ⟨CA, hCA_pos, hCA⟩ := probeAVar_mean_and_second B k_star
  let C : ℝ := max Cm (4 * CA) + 1
  have hCpos : 0 < C := by
    have hmax : 0 < max Cm (4 * CA) := lt_of_lt_of_le hCm_pos (le_max_left Cm (4 * CA))
    dsimp [C]
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro N hN Ω _ S R s hR0 hR1 hRlow hRL2 h0s hsB k TG i hIs a b h0a hab hbs hlen j
  have hIs0 : IsProbeMember B N k_star R s TG i := hIs
  rcases hIs with ⟨hk, hnet⟩
  simp only [IsNetGroup] at hnet
  rcases hnet with ⟨hTN, hTt, hL0, hC0, hEmax, hG, hcls, hF, hg⟩
  let X : ℝ → R3 := TG.x i
  let X' : ℝ → R3 := TG.v i
  have hX : ContinuousOn X (Icc a b) := by
    have h : ContinuousOn (TG.x i) (Icc (0 : ℝ) s) := by
      simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hx_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hX' : ContinuousOn X' (Icc a b) := by
    have h : ContinuousOn (TG.v i) (Icc (0 : ℝ) s) := by
      simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hv_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hsub : Icc a b ⊆ Icc (0 : ℝ) B.T :=
    fun t ht => ⟨h0a.trans ht.1, (ht.2.trans hbs).trans hsB⟩
  have hmean := hCm hN S R s hR0 hR1 hRlow hRL2 h0s hsB TG i hIs0 a b h0a hab hbs hlen j
  have hA := hCA hN S R s hR0 hR1 hRlow hRL2 h0s hsB TG i hIs0 a b h0a hab hbs hlen j
  constructor
  · refine hmean.trans ?_
    have hle : Cm ≤ C := by
      have hmax : Cm ≤ max Cm (4 * CA) := le_max_left Cm (4 * CA)
      dsimp [C]
      linarith
    have hleR : Cm * R ≤ C * R := mul_le_mul_of_nonneg_right hle hR0.le
    have hleRL : Cm * R * probeLog N ≤ C * R * probeLog N :=
      mul_le_mul_of_nonneg_right hleR (probeLog_pos (by omega : 1 < N)).le
    exact mul_le_mul_of_nonneg_right hleRL (probeH_pos (by omega : 1 < N)).le
  · have hsq := probeThirdVar_sq_integral_le S X X' j R hR0 hsub hab hX hX'
    calc (∫ ω, (probeThirdVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P)
        ≤ 4 * ∫ ω, (probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P := hsq
      _ ≤ 4 * (CA * probeH N * probeLog N) := by
          exact mul_le_mul_of_nonneg_left hA.2 (by norm_num : (0 : ℝ) ≤ 4)
      _ = (4 * CA) * probeH N * probeLog N := by ring
      _ ≤ C * probeH N * probeLog N := by
          have hle : 4 * CA ≤ C := by
            have hmax : 4 * CA ≤ max Cm (4 * CA) := le_max_right Cm (4 * CA)
            dsimp [C]
            linarith
          have hH : 0 ≤ probeH N := (probeH_pos (by omega : 1 < N)).le
          have hL : 0 ≤ probeLog N := (probeLog_pos (by omega : 1 < N)).le
          have hleH : 4 * CA * probeH N ≤ C * probeH N :=
            mul_le_mul_of_nonneg_right hle hH
          exact mul_le_mul_of_nonneg_right hleH hL

/-- **Ball integral of `‖x - y‖⁻²` in `ℝ³`**: both integrability on `{y | ‖x - y‖ < d}` and
the bound `∫_{‖x - y‖ < d} ‖x - y‖⁻² ≤ 64 * unitBallVolumeR3 * d`, proved by dyadic annuli
from `setIntegral_inv_norm_sq_le`. -/
lemma setIntegral_inv_norm_sq_ball_zero_le (x : R3) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun y : R3 => (‖x - y‖ ^ 2)⁻¹) {y : R3 | ‖x - y‖ < d} volume ∧
    (∫ y in {y : R3 | ‖x - y‖ < d}, (‖x - y‖ ^ 2)⁻¹ ∂volume) ≤ 64 * unitBallVolumeR3 * d := by
  let S : Set R3 := {y : R3 | ‖x - y‖ < d}
  let S0 : Set R3 := {y : R3 | 0 < ‖x - y‖ ∧ ‖x - y‖ < d}
  let A : ℕ → Set R3 := fun m =>
    {y : R3 | (1 / 2 : ℝ) ^ (m + 1) * d ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ (1 / 2 : ℝ) ^ m * d}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt (continuous_const.sub continuous_id).norm.measurable measurable_const
  have hS0_ae : (S0 : Set R3) =ᵐ[volume] S := by
    have hdiff : S \ S0 = {x} := by
      ext y
      simp only [S, S0, mem_diff, mem_setOf_eq, mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        by_contra hne
        have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
        exact h2 ⟨hpos, h1⟩
      · rintro rfl
        simp [hd]
    have hsub : S0 ⊆ S := fun y hy => hy.2
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [Set.diff_eq_empty.mpr hsub, measure_empty]
    · rw [hdiff, measure_singleton]
  have hcover : S0 ⊆ ⋃ m : ℕ, A m := by
    intro y hy
    rcases hy with ⟨hpos, hlt⟩
    have hgt1 : 1 < d / ‖x - y‖ := (one_lt_div hpos).mpr hlt
    let m : ℕ := Nat.floor (Real.logb 2 (d / ‖x - y‖))
    have hlog_nn : 0 ≤ Real.logb 2 (d / ‖x - y‖) := Real.logb_nonneg (by norm_num) hgt1.le
    have h1 : (2 : ℝ) ^ m ≤ d / ‖x - y‖ := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.floor_le hlog_nn)
      rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (div_pos hd hpos)] at h
    have h2 : d / ‖x - y‖ < (2 : ℝ) ^ (m + 1) := by
      have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (Nat.lt_floor_add_one (Real.logb 2 (d / ‖x - y‖)))
      rw [Real.rpow_logb (by norm_num) (by norm_num) (div_pos hd hpos)] at h
      have hcast : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rwa [show (Nat.floor (Real.logb 2 (d / ‖x - y‖)) : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) from hcast,
        Real.rpow_natCast] at h
    refine mem_iUnion.mpr ⟨m, ?_, ?_⟩
    · have hmul : d < (2 : ℝ) ^ (m + 1) * ‖x - y‖ := (div_lt_iff₀ hpos).mp h2
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      calc (1 / 2 : ℝ) ^ (m + 1) * d = d / (2 : ℝ) ^ (m + 1) := by
            rw [one_div, inv_pow, div_eq_inv_mul]
        _ ≤ ‖x - y‖ := (div_le_iff₀ hpow_pos).mpr (by linarith)
    · have hmul : (2 : ℝ) ^ m * ‖x - y‖ ≤ d := (le_div_iff₀ hpos).mp h1
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      calc ‖x - y‖ ≤ d / (2 : ℝ) ^ m := (le_div_iff₀ hpow_pos).mpr (by linarith)
        _ = (1 / 2 : ℝ) ^ m * d := by rw [one_div, inv_pow, div_eq_inv_mul]
  have hAm_bound : ∀ m : ℕ,
      ∫⁻ y in A m, ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) ∂volume ≤
        ENNReal.ofReal (32 * unitBallVolumeR3 * d * (1 / 2 : ℝ) ^ m) := by
    intro m
    have hs : 0 < (1 / 2 : ℝ) ^ (m + 1) * d := by positivity
    have hle : (1 / 2 : ℝ) ^ (m + 1) * d ≤ (1 / 2 : ℝ) ^ m * d := by
      have : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ m := by
        rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
      exact mul_le_mul_of_nonneg_right this hd.le
    have hint := integrableOn_inv_norm_sq_annulus x (R := (1 / 2 : ℝ) ^ m * d) hs
    have hbound := setIntegral_inv_norm_sq_le x hs hle
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun y => inv_nonneg.mpr (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcalc : 32 * unitBallVolumeR3 * ((1 / 2 : ℝ) ^ m * d) =
        32 * unitBallVolumeR3 * d * (1 / 2 : ℝ) ^ m := by ring
    linarith
  have hlint : ∫⁻ y in S, ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) ∂volume ≤
      ENNReal.ofReal (64 * unitBallVolumeR3 * d) := by
    calc ∫⁻ y in S, ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) ∂volume
        = ∫⁻ y in S0, ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) ∂volume := by
            rw [Measure.restrict_congr_set hS0_ae]
      _ ≤ ∫⁻ y in ⋃ m : ℕ, A m, ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) ∂volume :=
            lintegral_mono_set hcover
      _ ≤ ∑' m : ℕ, ∫⁻ y in A m, ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) ∂volume :=
            lintegral_iUnion_le A _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (32 * unitBallVolumeR3 * d * (1 / 2 : ℝ) ^ m) :=
            tsum_le_tsum hAm_bound
      _ = ENNReal.ofReal (∑' m : ℕ, 32 * unitBallVolumeR3 * d * (1 / 2 : ℝ) ^ m) := by
            have hV : 0 ≤ unitBallVolumeR3 := unitBallVolumeR3_nonneg
            rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)]
            exact summable_geometric_two.mul_left _
      _ = ENNReal.ofReal (64 * unitBallVolumeR3 * d) := by
            rw [tsum_mul_left, tsum_geometric_two]
            congr 1; ring
  have hmeas : AEStronglyMeasurable (fun y : R3 => (‖x - y‖ ^ 2)⁻¹) (volume.restrict S) :=
    (((continuous_const.sub continuous_id).norm.measurable.pow_const 2).inv).aestronglyMeasurable
  have hfin : HasFiniteIntegral (fun y : R3 => (‖x - y‖ ^ 2)⁻¹) (volume.restrict S) := by
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => inv_nonneg.mpr (sq_nonneg _))]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hint : IntegrableOn (fun y : R3 => (‖x - y‖ ^ 2)⁻¹) S volume := ⟨hmeas, hfin⟩
  refine ⟨hint, ?_⟩
  have hV : 0 ≤ unitBallVolumeR3 := unitBallVolumeR3_nonneg
  have hof : ENNReal.ofReal (∫ y in S, (‖x - y‖ ^ 2)⁻¹ ∂volume) ≤
      ENNReal.ofReal (64 * unitBallVolumeR3 * d) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ => inv_nonneg.mpr (sq_nonneg _))]
    exact hlint
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hof

/-- **Pointwise-in-time omitted-ball error** for the truncated field integral:
`‖∫ probeFieldCutIntegrandPhase d(f_t) - E(t, X(t))‖ ≤ C * R`. -/
private lemma norm_integral_probeFieldCutIntegrandPhase_sub_E_le
    (B : VlasovBackground) (X X' : ℝ → R3) {R t : ℝ}
    (hR0 : 0 < R) (hR1 : R ≤ 1) (ht : t ∈ Icc (0 : ℝ) B.T) :
    ‖(∫ z : PhasePoint, CharacteristicSample.probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t))) -
        B.E t (X t)‖ ≤
      64 * B.Cf * (33 + B.C0 ^ 3) * unitBallVolumeR3 ^ 2 * R := by
  have hV : 0 ≤ unitBallVolumeR3 := unitBallVolumeR3_nonneg
  have hCf : 0 < B.Cf := B.hCf
  have hC0 : 0 ≤ B.C0 := by linarith [B.hC0]
  obtain ⟨hE_int, hE_eq⟩ := B.hE_self t ht (X t)
  have hD_meas : Measurable (fun u : R3 => probeD R X' (fun _ => u) t) := by
    have hnorm : Measurable (fun u : R3 => ‖X' t - u‖) :=
      (measurable_const.sub measurable_id).norm
    have hmin : Measurable (fun u : R3 => min (1 : ℝ) (max (Real.sqrt R) ‖X' t - u‖)) :=
      measurable_const.min (measurable_const.max hnorm)
    exact measurable_const.div hmin
  let Omit : Set PhasePoint :=
    {z : PhasePoint | ‖X t - z.1‖ < probeD R X' (fun _ => z.2) t}
  have hOmit_meas : MeasurableSet Omit :=
    measurableSet_lt (measurable_const.sub measurable_fst).norm (hD_meas.comp measurable_snd)
  -- Express the `phaseDensity` integral as a Lebesgue integral with weight `B.f t`.
  have hphase_eq :
      (∫ z : PhasePoint, CharacteristicSample.probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t))) =
        ∫ z : PhasePoint, B.f t z • CharacteristicSample.probeFieldCutIntegrandPhase X X' R t z ∂volume := by
    unfold phaseDensity
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun z => ENNReal.ofReal (B.f t z))
      (ENNReal.measurable_ofReal.comp (B.hf_meas t))
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (B.hf_nonneg t ht z)]
  -- Identify the difference as `- ∫_{Omit} f(t, z) • K(X t - z.1)`.
  have hsub_pt : ∀ z : PhasePoint,
      B.f t z • CharacteristicSample.probeFieldCutIntegrandPhase X X' R t z - B.f t z • coulombK (X t - z.1) =
        -(Omit.indicator (fun z => B.f t z • coulombK (X t - z.1)) z) := by
    intro z
    by_cases h : probeD R X' (fun _ => z.2) t ≤ ‖X t - z.1‖
    · have hnot : z ∉ Omit := by simp [Omit, not_lt.mpr h]
      simp [CharacteristicSample.probeFieldCutIntegrandPhase, probeR, h, hnot]
    · have hlt : z ∈ Omit := by simp [Omit, lt_of_not_ge h]
      simp [CharacteristicSample.probeFieldCutIntegrandPhase, probeR, h, hlt]
  have hcut_int : Integrable (fun z : PhasePoint =>
      B.f t z • CharacteristicSample.probeFieldCutIntegrandPhase X X' R t z) volume := by
    have heq : (fun z : PhasePoint => B.f t z • CharacteristicSample.probeFieldCutIntegrandPhase X X' R t z) =
        Omitᶜ.indicator (fun z => B.f t z • coulombK (X t - z.1)) := by
      funext z
      by_cases h : probeD R X' (fun _ => z.2) t ≤ ‖X t - z.1‖
      · have hmem : z ∈ Omitᶜ := by simp [Omit, not_lt.mpr h]
        simp [CharacteristicSample.probeFieldCutIntegrandPhase, probeR, h, hmem]
      · have hnot : z ∉ Omitᶜ := by simp [Omit, lt_of_not_ge h]
        simp [CharacteristicSample.probeFieldCutIntegrandPhase, probeR, h, hnot]
    rw [heq]
    exact hE_int.indicator hOmit_meas.compl
  have hdiff_eq :
      (∫ z : PhasePoint, CharacteristicSample.probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t))) -
          B.E t (X t) =
        -∫ z : PhasePoint, Omit.indicator (fun z => B.f t z • coulombK (X t - z.1)) z ∂volume := by
    rw [hphase_eq, hE_eq, ← integral_sub hcut_int hE_int, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall hsub_pt)
  have hnorm_K : ∀ y : R3, ‖coulombK y‖ = (‖y‖ ^ 2)⁻¹ := by
    intro y
    by_cases hy : y = 0
    · subst hy; simp [coulombK]
    · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      unfold coulombK
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hpos 3))]
      field_simp [ne_of_gt hpos]
  have hnorm_le :
      ‖(∫ z : PhasePoint, CharacteristicSample.probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t))) -
          B.E t (X t)‖ ≤
        ∫ z : PhasePoint, Omit.indicator (fun z => B.f t z * (‖X t - z.1‖ ^ 2)⁻¹) z ∂volume := by
    rw [hdiff_eq, norm_neg]
    calc ‖∫ z : PhasePoint, Omit.indicator (fun z => B.f t z • coulombK (X t - z.1)) z ∂volume‖
        ≤ ∫ z : PhasePoint, ‖Omit.indicator (fun z => B.f t z • coulombK (X t - z.1)) z‖ ∂volume :=
          norm_integral_le_integral_norm _
      _ = ∫ z : PhasePoint, Omit.indicator (fun z => B.f t z * (‖X t - z.1‖ ^ 2)⁻¹) z ∂volume := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          by_cases hz : z ∈ Omit
          · simp [hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (B.hf_nonneg t ht z), hnorm_K]
          · simp [hz]
  -- Apply Fubini (`integral_prod_symm`) on `PhasePoint = R3 × R3`.
  have hF_int : Integrable (fun z : PhasePoint =>
      Omit.indicator (fun z => B.f t z * (‖X t - z.1‖ ^ 2)⁻¹) z) volume := by
    have heq : (fun z : PhasePoint =>
        Omit.indicator (fun z => B.f t z * (‖X t - z.1‖ ^ 2)⁻¹) z) =
        fun z => ‖Omit.indicator (fun z => B.f t z • coulombK (X t - z.1)) z‖ := by
      funext z
      by_cases hz : z ∈ Omit
      · simp [hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (B.hf_nonneg t ht z), hnorm_K]
      · simp [hz]
    rw [heq]
    exact (hE_int.indicator hOmit_meas).norm
  have hfubini :
      (∫ z : PhasePoint, Omit.indicator (fun z => B.f t z * (‖X t - z.1‖ ^ 2)⁻¹) z ∂volume) =
        ∫ u : R3, (∫ y : R3,
          Omit.indicator (fun z => B.f t z * (‖X t - z.1‖ ^ 2)⁻¹) (y, u) ∂volume) ∂volume := by
    change (∫ z : R3 × R3, Omit.indicator (fun z => B.f t z * (‖X t - z.1‖ ^ 2)⁻¹) z ∂volume) = _
    rw [Measure.volume_eq_prod]
    exact integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])
  -- Bound the inner `y`-integral for each fixed `u : R3`.
  have hinner_le : ∀ u : R3,
      (∫ y : R3, Omit.indicator (fun z => B.f t z * (‖X t - z.1‖ ^ 2)⁻¹) (y, u) ∂volume) ≤
        64 * B.Cf * unitBallVolumeR3 *
          (Metric.closedBall (0 : R3) B.C0).indicator (fun u => probeD R X' (fun _ => u) t) u := by
    intro u
    by_cases hu : u ∈ Metric.closedBall (0 : R3) B.C0
    · rw [Set.indicator_of_mem hu]
      have hd_pos : 0 < probeD R X' (fun _ => u) t := by
        unfold probeD probeB
        have hpos : 0 < min (1 : ℝ) (max (Real.sqrt R) ‖X' t - u‖) :=
          lt_min one_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hR0) (le_max_left _ _))
        exact div_pos hR0 hpos
      obtain ⟨hball_int, hball_le⟩ := setIntegral_inv_norm_sq_ball_zero_le (X t) hd_pos
      have hind_eq : (fun y : R3 =>
          Omit.indicator (fun z => B.f t z * (‖X t - z.1‖ ^ 2)⁻¹) (y, u)) =
          ({y : R3 | ‖X t - y‖ < probeD R X' (fun _ => u) t}).indicator
            (fun y => B.f t (y, u) * (‖X t - y‖ ^ 2)⁻¹) := by
        funext y; by_cases h : ‖X t - y‖ < probeD R X' (fun _ => u) t <;> simp [Omit, h]
      have hmeas_ball : MeasurableSet {y : R3 | ‖X t - y‖ < probeD R X' (fun _ => u) t} :=
        measurableSet_lt (by fun_prop) measurable_const
      rw [hind_eq, integral_indicator hmeas_ball]
      have hdom : ∀ y ∈ {y : R3 | ‖X t - y‖ < probeD R X' (fun _ => u) t},
          B.f t (y, u) * (‖X t - y‖ ^ 2)⁻¹ ≤ B.Cf * (‖X t - y‖ ^ 2)⁻¹ := fun y _ =>
        mul_le_mul_of_nonneg_right (B.hf_bound t ht (y, u)) (inv_nonneg.mpr (sq_nonneg _))
      have hmeas_y : AEStronglyMeasurable (fun y : R3 => B.f t (y, u) * (‖X t - y‖ ^ 2)⁻¹)
          (volume.restrict {y : R3 | ‖X t - y‖ < probeD R X' (fun _ => u) t}) :=
        (((B.hf_meas t).comp (measurable_id.prodMk measurable_const)).mul
          (((continuous_const.sub continuous_id).norm.measurable.pow_const 2).inv)).aestronglyMeasurable
      have hint_y : IntegrableOn (fun y : R3 => B.f t (y, u) * (‖X t - y‖ ^ 2)⁻¹)
          {y : R3 | ‖X t - y‖ < probeD R X' (fun _ => u) t} volume :=
        (hball_int.const_mul B.Cf).mono' hmeas_y (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (B.hf_nonneg t ht (y, u)) (inv_nonneg.mpr (sq_nonneg _)))]
          exact mul_le_mul_of_nonneg_right (B.hf_bound t ht (y, u)) (inv_nonneg.mpr (sq_nonneg _)))
      have h1 : (∫ y in {y : R3 | ‖X t - y‖ < probeD R X' (fun _ => u) t},
            B.f t (y, u) * (‖X t - y‖ ^ 2)⁻¹ ∂volume) ≤
          B.Cf * ∫ y in {y : R3 | ‖X t - y‖ < probeD R X' (fun _ => u) t},
            (‖X t - y‖ ^ 2)⁻¹ ∂volume := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on hint_y (hball_int.const_mul B.Cf) hmeas_ball hdom
      calc (∫ y in {y : R3 | ‖X t - y‖ < probeD R X' (fun _ => u) t},
              B.f t (y, u) * (‖X t - y‖ ^ 2)⁻¹ ∂volume)
          ≤ B.Cf * (64 * unitBallVolumeR3 * probeD R X' (fun _ => u) t) :=
            h1.trans (mul_le_mul_of_nonneg_left hball_le hCf.le)
        _ = 64 * B.Cf * unitBallVolumeR3 * probeD R X' (fun _ => u) t := by ring
    · rw [Set.indicator_of_notMem hu, mul_zero]
      have hzero : ∀ y : R3, B.f t (y, u) = 0 := by
        intro y
        by_contra hne
        have hsup := B.hf_support t ht (y, u) hne
        have hle : ‖u‖ ≤ B.C0 := by linarith [norm_nonneg y]
        exact hu (by simpa [Metric.mem_closedBall, dist_zero_right] using hle)
      have hfun0 : (fun y : R3 =>
          Omit.indicator (fun z => B.f t z * (‖X t - z.1‖ ^ 2)⁻¹) (y, u)) = 0 := by
        funext y; by_cases h : (y, u) ∈ Omit <;> simp [h, hzero y]
      rw [hfun0]; simp
  -- Bound the outer `u`-integral `∫_{closedBall 0 B.C0} probeD R X' (fun _ => u) t`.
  have hD_le_sqrt : ∀ u : R3, probeD R X' (fun _ => u) t ≤ Real.sqrt R := by
    intro u
    unfold probeD probeB
    have hsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
    have hsqrt_le1 : Real.sqrt R ≤ 1 := by simpa using Real.sqrt_le_sqrt hR1
    have hmin_ge : Real.sqrt R ≤ min (1 : ℝ) (max (Real.sqrt R) ‖X' t - u‖) :=
      le_min hsqrt_le1 (le_max_left _ _)
    calc R / min (1 : ℝ) (max (Real.sqrt R) ‖X' t - u‖)
        ≤ R / Real.sqrt R := div_le_div_of_nonneg_left hR0.le hsqrt_pos hmin_ge
      _ = Real.sqrt R := by
          rw [div_eq_iff (ne_of_gt hsqrt_pos), Real.mul_self_sqrt hR0.le]
  have hD_nn : ∀ u : R3, 0 ≤ probeD R X' (fun _ => u) t := by
    intro u; unfold probeD probeB
    exact div_nonneg hR0.le (le_min zero_le_one ((Real.sqrt_nonneg R).trans (le_max_left _ _)))
  have hD_int_cb : IntegrableOn (fun u : R3 => probeD R X' (fun _ => u) t)
      (Metric.closedBall (0 : R3) B.C0) volume := by
    refine IntegrableOn.of_bound (measure_closedBall_lt_top (μ := volume) (x := (0 : R3)) (r := B.C0))
      hD_meas.aestronglyMeasurable (Real.sqrt R) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (hD_nn u)]
    exact hD_le_sqrt u
  have hD_cb_le : (∫ u in Metric.closedBall (0 : R3) B.C0, probeD R X' (fun _ => u) t ∂volume) ≤
      (33 + B.C0 ^ 3) * unitBallVolumeR3 * R := by
    let U₁ : Set R3 := {u : R3 | ‖X' t - u‖ < Real.sqrt R}
    let U₂ : Set R3 := {u : R3 | Real.sqrt R ≤ ‖X' t - u‖ ∧ ‖X' t - u‖ ≤ 1}
    let U₃ : Set R3 := Metric.closedBall (0 : R3) B.C0
    have hU₁_meas : MeasurableSet U₁ :=
      measurableSet_lt (continuous_const.sub continuous_id).norm.measurable measurable_const
    have hU₂_meas : MeasurableSet U₂ := measurableSet_annulus (X' t) (Real.sqrt R) 1
    have hU₃_meas : MeasurableSet U₃ := measurableSet_closedBall
    have hsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
    have hsqrt_le1 : Real.sqrt R ≤ 1 := by simpa using Real.sqrt_le_sqrt hR1
    -- Pointwise domination on `U₃` by sum of three nonnegative integrable functions.
    let g₁ : R3 → ℝ := U₁.indicator (fun _ => Real.sqrt R)
    let g₂ : R3 → ℝ := U₂.indicator (fun u => R * (‖X' t - u‖ ^ 2)⁻¹)
    let g₃ : R3 → ℝ := U₃.indicator (fun _ => R)
    have hdom_u : ∀ u ∈ U₃, probeD R X' (fun _ => u) t ≤ g₁ u + g₂ u + g₃ u := by
      intro u hu
      have hg1_nn : 0 ≤ g₁ u := Set.indicator_nonneg (fun _ _ => hsqrt_pos.le) u
      have hg2_nn : 0 ≤ g₂ u := Set.indicator_nonneg (fun _ _ => by positivity) u
      have hg3_nn : 0 ≤ g₃ u := Set.indicator_nonneg (fun _ _ => hR0.le) u
      by_cases h1 : ‖X' t - u‖ < Real.sqrt R
      · have hmem : u ∈ U₁ := h1
        have hle : probeD R X' (fun _ => u) t ≤ g₁ u := by
          change probeD R X' (fun _ => u) t ≤ U₁.indicator (fun _ => Real.sqrt R) u
          rw [Set.indicator_of_mem hmem]; exact hD_le_sqrt u
        linarith
      · push Not at h1
        by_cases h2 : ‖X' t - u‖ ≤ 1
        · have hmem : u ∈ U₂ := ⟨h1, h2⟩
          have hpos_u : 0 < ‖X' t - u‖ := lt_of_lt_of_le hsqrt_pos h1
          have hle : probeD R X' (fun _ => u) t ≤ g₂ u := by
            change probeD R X' (fun _ => u) t ≤ U₂.indicator (fun u => R * (‖X' t - u‖ ^ 2)⁻¹) u
            rw [Set.indicator_of_mem hmem]
            unfold probeD probeB
            dsimp only
            rw [max_eq_right h1, min_eq_right h2]
            have hsq_le : ‖X' t - u‖ ^ 2 ≤ ‖X' t - u‖ := by nlinarith
            calc R / ‖X' t - u‖ = R * (‖X' t - u‖)⁻¹ := div_eq_mul_inv _ _
              _ ≤ R * (‖X' t - u‖ ^ 2)⁻¹ :=
                  mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hpos_u 2) hsq_le) hR0.le
          linarith
        · push Not at h2
          have hle : probeD R X' (fun _ => u) t ≤ g₃ u := by
            change probeD R X' (fun _ => u) t ≤ U₃.indicator (fun _ => R) u
            rw [Set.indicator_of_mem hu]
            unfold probeD probeB
            dsimp only
            rw [max_eq_right h1, min_eq_left h2.le, div_one]
          linarith
    have hU₁_eq_ball : U₁ = Metric.ball (X' t) (Real.sqrt R) := by
      ext u; simp [U₁, Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    have hg1_int : Integrable g₁ volume := by
      rw [show g₁ = U₁.indicator (fun _ => Real.sqrt R) from rfl, hU₁_eq_ball]
      exact (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
    have hg2_int : Integrable g₂ volume :=
      IntegrableOn.integrable_indicator
        ((integrableOn_inv_norm_sq_annulus (X' t) (R := 1) hsqrt_pos).const_mul R) hU₂_meas
    have hg3_int : Integrable g₃ volume :=
      (integrableOn_const (hs := (measure_closedBall_lt_top (μ := volume) (x := (0 : R3)) (r := B.C0)).ne)).integrable_indicator hU₃_meas
    have hle_sum : (∫ u in U₃, probeD R X' (fun _ => u) t ∂volume) ≤
        (∫ u, g₁ u ∂volume) + (∫ u, g₂ u ∂volume) + ∫ u, g₃ u ∂volume := by
      have hg12 : Integrable (fun u => g₁ u + g₂ u) volume := hg1_int.add hg2_int
      have h1 : (∫ u in U₃, probeD R X' (fun _ => u) t ∂volume) ≤
          ∫ u in U₃, (g₁ u + g₂ u + g₃ u) ∂volume :=
        setIntegral_mono_on hD_int_cb (hg12.add hg3_int).integrableOn hU₃_meas hdom_u
      have h2 : (∫ u in U₃, (g₁ u + g₂ u + g₃ u) ∂volume) ≤ ∫ u, (g₁ u + g₂ u + g₃ u) ∂volume :=
        setIntegral_le_integral (hg12.add hg3_int)
          (Filter.Eventually.of_forall fun u =>
            add_nonneg (add_nonneg (Set.indicator_nonneg (fun _ _ => hsqrt_pos.le) u)
              (Set.indicator_nonneg (fun _ _ => by positivity) u))
              (Set.indicator_nonneg (fun _ _ => hR0.le) u))
      have h3 : ∫ u, (g₁ u + g₂ u + g₃ u) ∂volume =
          (∫ u, g₁ u ∂volume) + (∫ u, g₂ u ∂volume) + ∫ u, g₃ u ∂volume := by
        rw [integral_add hg12 hg3_int, integral_add hg1_int hg2_int]
      linarith
    have hg1_val : ∫ u, g₁ u ∂volume ≤ unitBallVolumeR3 * R := by
      rw [show g₁ = U₁.indicator (fun _ => Real.sqrt R) from rfl, integral_indicator hU₁_meas,
        setIntegral_const, smul_eq_mul, hU₁_eq_ball, volume_real_ball_R3 (X' t) hsqrt_pos.le]
      have hsq : Real.sqrt R ^ 3 * Real.sqrt R = R ^ 2 := by
        have h1 : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR0.le
        calc Real.sqrt R ^ 3 * Real.sqrt R = (Real.sqrt R ^ 2) * (Real.sqrt R ^ 2) := by ring
          _ = R ^ 2 := by rw [h1]; ring
      have hR2 : R ^ 2 ≤ R := by nlinarith
      calc Real.sqrt R ^ 3 * unitBallVolumeR3 * Real.sqrt R
          = unitBallVolumeR3 * (Real.sqrt R ^ 3 * Real.sqrt R) := by ring
        _ = unitBallVolumeR3 * R ^ 2 := by rw [hsq]
        _ ≤ unitBallVolumeR3 * R := mul_le_mul_of_nonneg_left hR2 hV
    have hg2_val : ∫ u, g₂ u ∂volume ≤ 32 * unitBallVolumeR3 * R := by
      rw [show g₂ = U₂.indicator (fun u => R * (‖X' t - u‖ ^ 2)⁻¹) from rfl,
        integral_indicator hU₂_meas, integral_const_mul]
      have h := setIntegral_inv_norm_sq_le (X' t) hsqrt_pos hsqrt_le1
      have h1 := mul_le_mul_of_nonneg_left h hR0.le
      linarith
    have hg3_val : ∫ u, g₃ u ∂volume = B.C0 ^ 3 * unitBallVolumeR3 * R := by
      rw [show g₃ = U₃.indicator (fun _ => R) from rfl, integral_indicator hU₃_meas,
        setIntegral_const, smul_eq_mul, volume_real_closedBall_R3 (0 : R3) hC0]
    linarith
  -- Combine Fubini, inner bound, and outer bound.
  have houter_int : Integrable (fun u : R3 =>
      64 * B.Cf * unitBallVolumeR3 *
        (Metric.closedBall (0 : R3) B.C0).indicator (fun u => probeD R X' (fun _ => u) t) u) volume :=
    (hD_int_cb.integrable_indicator measurableSet_closedBall).const_mul _
  have houter_le :
      (∫ u : R3, (∫ y : R3,
          Omit.indicator (fun z => B.f t z * (‖X t - z.1‖ ^ 2)⁻¹) (y, u) ∂volume) ∂volume) ≤
        64 * B.Cf * unitBallVolumeR3 *
          ∫ u in Metric.closedBall (0 : R3) B.C0, probeD R X' (fun _ => u) t ∂volume := by
    have h1 : (∫ u : R3, (∫ y : R3,
            Omit.indicator (fun z => B.f t z * (‖X t - z.1‖ ^ 2)⁻¹) (y, u) ∂volume) ∂volume) ≤
        ∫ u : R3, 64 * B.Cf * unitBallVolumeR3 *
          (Metric.closedBall (0 : R3) B.C0).indicator (fun u => probeD R X' (fun _ => u) t) u ∂volume :=
      integral_mono (hF_int.integral_prod_right) houter_int hinner_le
    rw [integral_const_mul, integral_indicator measurableSet_closedBall] at h1
    exact h1
  calc ‖(∫ z : PhasePoint, CharacteristicSample.probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t))) -
          B.E t (X t)‖
      ≤ ∫ z : PhasePoint, Omit.indicator (fun z => B.f t z * (‖X t - z.1‖ ^ 2)⁻¹) z ∂volume := hnorm_le
    _ = ∫ u : R3, (∫ y : R3,
          Omit.indicator (fun z => B.f t z * (‖X t - z.1‖ ^ 2)⁻¹) (y, u) ∂volume) ∂volume := hfubini
    _ ≤ 64 * B.Cf * unitBallVolumeR3 *
          ∫ u in Metric.closedBall (0 : R3) B.C0, probeD R X' (fun _ => u) t ∂volume := houter_le
    _ ≤ 64 * B.Cf * unitBallVolumeR3 * ((33 + B.C0 ^ 3) * unitBallVolumeR3 * R) :=
          mul_le_mul_of_nonneg_left hD_cb_le (by positivity)
    _ = 64 * B.Cf * (33 + B.C0 ^ 3) * unitBallVolumeR3 ^ 2 * R := by ring

/-- Pointwise bound `‖probeFieldVar B X X' R (Icc a b) (S.Z j ω)‖ ≤ probeAVar B X X' R (Icc a b) (S.Z j ω)`. -/
private lemma norm_probeFieldVar_le_probeAVar
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R : ℝ) {a b : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) (ω : Ω) :
    ‖probeFieldVar B X X' R (Icc a b) (S.Z j ω)‖ ≤
      probeAVar B X X' R (Icc a b) (S.Z j ω) := by
  let Yj : ℝ → R3 := fun u => S.Y j u ω
  let Uj : ℝ → R3 := fun u => S.U j u ω
  let D : Set ℝ := Icc a b ∩ {t | probeD R X' Uj t ≤ probeR X Yj t}
  have hnorm_K : ∀ y : R3, ‖coulombK y‖ = (‖y‖ ^ 2)⁻¹ := by
    intro y
    by_cases hy : y = 0
    · subst hy; simp [coulombK]
    · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      unfold coulombK
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hpos 3))]
      field_simp [ne_of_gt hpos]
  have h1 : ‖probeFieldVar B X X' R (Icc a b) (S.Z j ω)‖ ≤
      probeSingularIntegral X X' Yj Uj R (Icc a b) 2 := by
    change ‖∫ t in D, coulombK (X t - Yj t) ∂volume‖ ≤ ∫ t in D, (probeR X Yj t ^ 2)⁻¹ ∂volume
    calc ‖∫ t in D, coulombK (X t - Yj t) ∂volume‖
        ≤ ∫ t in D, ‖coulombK (X t - Yj t)‖ ∂volume := norm_integral_le_integral_norm _
      _ = ∫ t in D, (probeR X Yj t ^ 2)⁻¹ ∂volume :=
          integral_congr_ae (Filter.Eventually.of_forall fun t => by
            dsimp only; rw [hnorm_K (X t - Yj t)]; rfl)
  have h2 : probeSingularIntegral X X' Yj Uj R (Icc a b) 2 ≤
      probeAVar B X X' R (Icc a b) (S.Z j ω) := by
    simpa [Yj, Uj, probeAVar, CharacteristicSample.Y, CharacteristicSample.U] using
      probeSingularIntegral_le_raw_half S X X' j R 2 hR hR1 hsub hX hX' ω
  exact h1.trans h2

/-- **Mean and second moment of each coordinate of the truncated field integral.**  The mean
agrees with `∫_{J'} E(t,X)` up to `O(h R)` (this is the omitted-ball estimate; the paper's
Lipschitz/oddness argument gives the sharper `O(h R^2)`), and the second moment is `O(h L)`. -/
lemma probeFieldVar_mean_and_second (B : VlasovBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        R * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt R →
        0 ≤ s → s ≤ B.T →
        ∀ {k : ℕ} (TG : TestGroup k) (i : Fin k),
          IsProbeMember B N k_star R s TG i →
          ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
          ∀ j : Fin N, ∀ r : Fin 3,
            (|(∫ ω, probeFieldVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω) ∂S.P) r -
                ∫ t in Icc a b, (B.E t (TG.x i t)) r| ≤ C * probeH N * R) ∧
            (∫ ω, ((probeFieldVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω)) r) ^ 2 ∂S.P ≤
                C * probeH N * probeLog N) := by
  obtain ⟨CA, hCA_pos, hCA⟩ := probeAVar_mean_and_second B k_star
  let Cm : ℝ := 128 * B.Cf * (33 + B.C0 ^ 3) * unitBallVolumeR3 ^ 2 + 1
  let C : ℝ := max Cm CA
  have hC_pos : 0 < C := lt_of_lt_of_le hCA_pos (le_max_right _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro N hN Ω _ S R s hR0 hR1 hRlow hRL2 h0s hsB k TG i hIs a b h0a hab hbs hlen j r
  haveI : IsProbabilityMeasure S.P := S.hP
  have hIs0 : IsProbeMember B N k_star R s TG i := hIs
  rcases hIs with ⟨hk, hnet⟩
  simp only [IsNetGroup] at hnet
  rcases hnet with ⟨hTN, hTt, hL0, hC0, hEmax, hG, hcls, hF, hg⟩
  let X : ℝ → R3 := TG.x i
  let X' : ℝ → R3 := TG.v i
  have hX : ContinuousOn X (Icc a b) := by
    have h : ContinuousOn (TG.x i) (Icc (0 : ℝ) s) := by
      simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hx_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hX' : ContinuousOn X' (Icc a b) := by
    have h : ContinuousOn (TG.v i) (Icc (0 : ℝ) s) := by
      simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hv_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hsub : Icc a b ⊆ Icc (0 : ℝ) B.T :=
    fun t ht => ⟨h0a.trans ht.1, (ht.2.trans hbs).trans hsB⟩
  have hA := hCA hN S R s hR0 hR1 hRlow hRL2 h0s hsB TG i hIs0 a b h0a hab hbs hlen j
  constructor
  · -- Part 1: Mean bound `O(h R)`.
    have hswap := CharacteristicSample.integral_probeFieldIntegral_swap_phase S X X' j R hab hsub hR0 hX hX'
    have hE_cont : ContinuousOn (fun t => B.E t (X t)) (Icc a b) :=
      B.hE_cont.comp (continuousOn_id.prodMk hX) (fun t ht => ⟨hsub ht, trivial⟩)
    have hE_int : IntegrableOn (fun t => B.E t (X t)) (Icc a b) volume :=
      hE_cont.integrableOn_compact isCompact_Icc
    -- Integrability of `t ↦ ∫ z, probeFieldCutIntegrandPhase ... ∂(phaseDensity (B.f t))` on `Icc a b`.
    have hphase_int : IntegrableOn (fun t =>
        ∫ z : PhasePoint, CharacteristicSample.probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t)))
        (Icc a b) volume := by
      have hmeas_t : AEStronglyMeasurable (fun t =>
          ∫ z : PhasePoint, CharacteristicSample.probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t)))
          (volume.restrict (Icc a b)) := by
        let Xe : ℝ → R3 := extendByZero X a b
        let X'e : ℝ → R3 := extendByZero X' a b
        have h1 : AEStronglyMeasurable
            (fun t : ℝ => ∫ ω, CharacteristicSample.probeFieldCutIntegrand S Xe X'e j R (ω, t) ∂S.P)
            (volume.restrict (Icc a b)) :=
          ((CharacteristicSample.measurable_probeFieldCutIntegrand S Xe X'e j R
            (measurable_extendByZero hX) (measurable_extendByZero hX')).stronglyMeasurable.integral_prod_left').aestronglyMeasurable
        refine h1.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hXe_t : Xe t = X t := by simp [Xe, extendByZero, ht]
        have hX'e_t : X'e t = X' t := by simp [X'e, extendByZero, ht]
        have hEq : (fun ω => CharacteristicSample.probeFieldCutIntegrand S Xe X'e j R (ω, t)) =
            (fun ω => CharacteristicSample.probeFieldCutIntegrand S X X' j R (ω, t)) := by
          funext ω
          simp only [CharacteristicSample.probeFieldCutIntegrand, probeR, probeD, probeB, hXe_t, hX'e_t]
          rfl
        rw [hEq]
        exact CharacteristicSample.integral_probeFieldCutIntegrand_eq_phaseDensity S X X' j R (hsub ht)
      refine IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
        hmeas_t (R ^ 2)⁻¹ ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [← CharacteristicSample.integral_probeFieldCutIntegrand_eq_phaseDensity S X X' j R (hsub ht)]
      calc ‖∫ ω, CharacteristicSample.probeFieldCutIntegrand S X X' j R (ω, t) ∂S.P‖
          ≤ ∫ ω, ‖CharacteristicSample.probeFieldCutIntegrand S X X' j R (ω, t)‖ ∂S.P :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ω, (R ^ 2)⁻¹ ∂S.P := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun ω => ?_)
            exact CharacteristicSample.norm_probeFieldCutIntegrand_le S X X' j hR0 (ω, t)
        _ = (R ^ 2)⁻¹ := by simp
    -- Coordinate projection commutes with Bochner integral.
    have hcoord_E : (∫ t in Icc a b, B.E t (X t) ∂volume) r =
        ∫ t in Icc a b, (B.E t (X t)) r ∂volume := by
      have h := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj r) hE_int
      exact h.symm
    have hdiff_coord :
        |(∫ ω, probeFieldVar B X X' R (Icc a b) (S.Z j ω) ∂S.P) r -
          ∫ t in Icc a b, (B.E t (X t)) r ∂volume| ≤
        ‖(∫ ω, probeFieldVar B X X' R (Icc a b) (S.Z j ω) ∂S.P) -
          ∫ t in Icc a b, B.E t (X t) ∂volume‖ := by
      rw [← hcoord_E]
      have hsub_r : (∫ ω, probeFieldVar B X X' R (Icc a b) (S.Z j ω) ∂S.P) r -
            (∫ t in Icc a b, B.E t (X t) ∂volume) r =
          ((∫ ω, probeFieldVar B X X' R (Icc a b) (S.Z j ω) ∂S.P) -
            ∫ t in Icc a b, B.E t (X t) ∂volume) r := rfl
      rw [hsub_r]
      exact PiLp.norm_apply_le _ r
    have hvar_eq : (∫ ω, probeFieldVar B X X' R (Icc a b) (S.Z j ω) ∂S.P) =
        ∫ t in Icc a b, (∫ z : PhasePoint,
          CharacteristicSample.probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t))) ∂volume := by
      simpa [probeFieldVar, CharacteristicSample.Y, CharacteristicSample.U] using hswap
    have hnorm_total :
        ‖(∫ ω, probeFieldVar B X X' R (Icc a b) (S.Z j ω) ∂S.P) -
          ∫ t in Icc a b, B.E t (X t) ∂volume‖ ≤
        (b - a) * (64 * B.Cf * (33 + B.C0 ^ 3) * unitBallVolumeR3 ^ 2 * R) := by
      rw [hvar_eq, ← integral_sub hphase_int hE_int]
      calc ‖∫ t in Icc a b, ((∫ z : PhasePoint,
              CharacteristicSample.probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t))) - B.E t (X t)) ∂volume‖
          ≤ ∫ t in Icc a b, ‖(∫ z : PhasePoint,
              CharacteristicSample.probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t))) - B.E t (X t)‖ ∂volume :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _t in Icc a b, (64 * B.Cf * (33 + B.C0 ^ 3) * unitBallVolumeR3 ^ 2 * R) ∂volume := by
            refine setIntegral_mono_on (hphase_int.sub hE_int).norm
              (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
              measurableSet_Icc fun t ht => ?_
            exact norm_integral_probeFieldCutIntegrandPhase_sub_E_le B X X' hR0 hR1 (hsub ht)
        _ = (b - a) * (64 * B.Cf * (33 + B.C0 ^ 3) * unitBallVolumeR3 ^ 2 * R) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    have hV : 0 ≤ unitBallVolumeR3 := unitBallVolumeR3_nonneg
    have hCf : 0 < B.Cf := B.hCf
    have hC0 : 0 ≤ B.C0 := by linarith [B.hC0]
    have hCm_le : Cm ≤ C := le_max_left _ _
    have hh_nn : 0 ≤ probeH N := (probeH_pos (by omega : 1 < N)).le
    calc |(∫ ω, probeFieldVar B X X' R (Icc a b) (S.Z j ω) ∂S.P) r -
            ∫ t in Icc a b, (B.E t (X t)) r ∂volume|
        ≤ (b - a) * (64 * B.Cf * (33 + B.C0 ^ 3) * unitBallVolumeR3 ^ 2 * R) :=
          hdiff_coord.trans hnorm_total
      _ ≤ (2 * probeH N) * (64 * B.Cf * (33 + B.C0 ^ 3) * unitBallVolumeR3 ^ 2 * R) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = (128 * B.Cf * (33 + B.C0 ^ 3) * unitBallVolumeR3 ^ 2) * probeH N * R := by ring
      _ ≤ Cm * probeH N * R := by
          have : 128 * B.Cf * (33 + B.C0 ^ 3) * unitBallVolumeR3 ^ 2 ≤ Cm := by dsimp [Cm]; linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hh_nn) hR0.le
      _ ≤ C * probeH N * R :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCm_le hh_nn) hR0.le
  · -- Part 2: Second moment bound `O(h L)` via `probeAVar_mean_and_second`.
    have hA_meas : Measurable (fun ω : Ω => probeAVar B X X' R (Icc a b) (S.Z j ω)) := by
      simpa [Function.comp_def] using
        (measurable_probeAVar B X X' R hX hX').comp (S.hZ_meas j)
    have hA_bound : ∀ ω : Ω, ‖probeAVar B X X' R (Icc a b) (S.Z j ω)‖ ≤ (b - a) * (2 / R) ^ 2 :=
      fun ω => norm_probeAVar_le S X X' j R hR0 hsub hab hX hX' ω
    have hA2_int : Integrable (fun ω : Ω => (probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2) S.P := by
      refine Integrable.of_bound (hA_meas.pow_const 2).aestronglyMeasurable
        (((b - a) * (2 / R) ^ 2) ^ 2) ?_
      filter_upwards with ω
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hA_bound ω) 2
    have hsq_le : ∀ ω : Ω,
        ((probeFieldVar B X X' R (Icc a b) (S.Z j ω)) r) ^ 2 ≤
          (probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 := by
      intro ω
      have h1 : |(probeFieldVar B X X' R (Icc a b) (S.Z j ω)) r| ≤
          ‖probeFieldVar B X X' R (Icc a b) (S.Z j ω)‖ := PiLp.norm_apply_le _ r
      have h2 := h1.trans (norm_probeFieldVar_le_probeAVar S X X' j R hR0 hR1 hsub hX hX' ω)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hmono : (∫ ω, ((probeFieldVar B X X' R (Icc a b) (S.Z j ω)) r) ^ 2 ∂S.P) ≤
        ∫ ω, (probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hA2_int
        (Filter.Eventually.of_forall hsq_le)
    have hCA_le : CA ≤ C := le_max_right _ _
    have hh_nn : 0 ≤ probeH N := (probeH_pos (by omega : 1 < N)).le
    have hL_nn : 0 ≤ probeLog N := (probeLog_pos (by omega : 1 < N)).le
    calc (∫ ω, ((probeFieldVar B X X' R (Icc a b) (S.Z j ω)) r) ^ 2 ∂S.P)
        ≤ ∫ ω, (probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P := hmono
      _ ≤ CA * probeH N * probeLog N := hA.2
      _ ≤ C * probeH N * probeLog N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA_le hh_nn) hL_nn

/-- The four bounds `(eq:count)`, `(eq:abs)`, `(eq:signed)` of Proposition `p:test`, stated for a
single fixed closed interval `J'`.  This is exactly one fixed-interval instance of
`probeWindowBounds`. -/
noncomputable def probeIntervalBounds (B : VlasovBackground) {N : ℕ}
    (X X' : ℝ → R3) (Y U : Fin N → ℝ → R3) (R C : ℝ) (J' : Set ℝ) : Prop :=
  ((probeHits X X' Y U R J').card : ℝ) ≤ C * (N : ℝ) * R ^ 2 * probeH N ∧
    (N : ℝ)⁻¹ * (∑ j : Fin N,
        probeSingularIntegral X X' (Y j) (U j) R J' 2) ≤ C * probeH N ∧
    (N : ℝ)⁻¹ * (∑ j : Fin N,
        probeSingularIntegral X X' (Y j) (U j) R J' 3) ≤
        C * probeLog N * probeH N ∧
    ‖(N : ℝ)⁻¹ • (∑ j : Fin N,
          probeFieldIntegral X X' (Y j) (U j) R J') -
        ∫ t in J', B.E t (X t)‖ ≤ C * R * probeLog N * probeH N

set_option maxHeartbeats 1200000 in
/-- **Step 2 concentration, fixed deterministic probe and fixed interval.**

For a fixed Vlasov--Poisson background `B`, a maximal test-group size `k_star`, there exist
constants `C, c > 0` and `N0` such that for every `N ≥ N0`, every sample `S` of `N` independent
initial phase points, every scale `R` with `N^{-1/2} ≤ R ≤ 1` and `R (log N)^2 ≤ √R`, every
`0 ≤ s ≤ T`, every probe member `(TG, i)` at scale `R` on `[0, s]`, and every closed interval
`[a,b] ⊆ [0, s]` of length at most `2 h`, there is a measurable event `E` with

  `P(E) ≥ 1 - C * exp(-c * N * R^2 * h / L)`

on which all four bounds collected in `probeIntervalBounds` hold at `[a,b]`.

The constant `C` is the same one that appears in the four bounds.  Note that
`probeIntervalBounds` uses the domains `{r ≥ d}` (as in `(eq:abs)`, `(eq:signed)`); the
concentration proof controls the larger domains `{r ≥ d/2}` and passes to `{r ≥ d}`. -/
theorem probeConcentration (B : VlasovBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ,
      ∀ (N : ℕ), N0 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω) (R s : ℝ),
        0 < R → R ≤ 1 →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        R * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt R →
        0 ≤ s → s ≤ B.T →
        ∀ {k : ℕ} (TG : TestGroup k) (i : Fin k),
          IsProbeMember B N k_star R s TG i →
          ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
          ∃ E : Set Ω, MeasurableSet E ∧
            S.P.real E ≥
              1 - C * Real.exp (-c * (N : ℝ) * R ^ 2 * probeH N / probeLog N) ∧
            ∀ ω ∈ E, probeIntervalBounds B (TG.x i) (TG.v i)
              (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R C (Icc a b) := by
  obtain ⟨Chit, hChit_pos, hChit⟩ := probeHit_probability_le B k_star
  obtain ⟨CA, hCA_pos, hCA⟩ := probeAVar_mean_and_second B k_star
  obtain ⟨C3, hC3_pos, hC3⟩ := probeThirdVar_mean_and_second B k_star
  obtain ⟨CF, hCF_pos, hCF⟩ := probeFieldVar_mean_and_second B k_star
  obtain ⟨Cs, hCs_pos, hCs⟩ := probeSingleBounds_of_isProbeMember B k_star
  let M_b : ℝ := max 1 (2 * Cs)
  let M_v : ℝ := max Chit (max CA (max C3 CF))
  have hMb_pos : 0 < M_b := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hMv_pos : 0 < M_v := lt_of_lt_of_le hChit_pos (le_max_left _ _)
  let c : ℝ := 1 / (2 * (M_v + 2 * M_b / 3))
  have hc_pos : 0 < c := by positivity
  let C : ℝ := max 12 (max (Chit + 1) (max (CA + 1) (max (C3 + 1) (2 * (CF + 1)))))
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) (le_max_left _ _)
  refine ⟨C, hC_pos, c, hc_pos, 256, ?_⟩
  intro N hN Ω _ S R s hR0 hR1 hRlow hRL2 h0s hsB k TG i hIs a b h0a hab hbs hlen
  haveI : IsProbabilityMeasure S.P := S.hP
  have hNpos : 0 < N := by omega
  have hNge1 : 1 < N := by omega
  have hNreal_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hLge1 : 1 ≤ probeLog N := probeLog_ge_one hN
  have hLpos : 0 < probeLog N := lt_of_lt_of_le one_pos hLge1
  have hhpos : 0 < probeH N := probeH_pos hNge1
  let jref : Fin N := ⟨0, hNpos⟩
  have hIs0 : IsProbeMember B N k_star R s TG i := hIs
  rcases hIs with ⟨hk, hnet⟩
  simp only [IsNetGroup] at hnet
  rcases hnet with ⟨hTN, hTt, hL0, hC0, hEmax, hG, hcls, hF, hg⟩
  let X : ℝ → R3 := TG.x i
  let X' : ℝ → R3 := TG.v i
  have hX : ContinuousOn X (Icc a b) := by
    have h : ContinuousOn (TG.x i) (Icc (0 : ℝ) s) := by
      simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hx_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hX' : ContinuousOn X' (Icc a b) := by
    have h : ContinuousOn (TG.v i) (Icc (0 : ℝ) s) := by
      simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hv_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hsub : Icc a b ⊆ Icc (0 : ℝ) B.T :=
    fun t ht => ⟨h0a.trans ht.1, (ht.2.trans hbs).trans hsB⟩
  -- Helper: exponent comparison from `probe_iid_tail_of_second_moment`.
  have hexp_le : ∀ {v Bnd : ℝ}, 0 < v → v ≤ M_v * probeH N * probeLog N →
      0 ≤ Bnd → Bnd ≤ M_b * probeLog N / R →
      Real.exp (-(((N : ℝ) * R * probeH N) ^ 2) /
          (2 * ((N : ℝ) * v + (2 * Bnd) * ((N : ℝ) * R * probeH N) / 3))) ≤
        Real.exp (-c * (N : ℝ) * R ^ 2 * probeH N / probeLog N) := by
    intro v Bnd hv hv_le hBnd hBnd_le
    refine Real.exp_le_exp.mpr ?_
    have hden_pos : 0 < 2 * ((N : ℝ) * v + (2 * Bnd) * ((N : ℝ) * R * probeH N) / 3) := by positivity
    have hden_le : 2 * ((N : ℝ) * v + (2 * Bnd) * ((N : ℝ) * R * probeH N) / 3) ≤
        2 * (M_v + 2 * M_b / 3) * ((N : ℝ) * probeH N * probeLog N) := by
      have h1 : (N : ℝ) * v ≤ (N : ℝ) * (M_v * probeH N * probeLog N) :=
        mul_le_mul_of_nonneg_left hv_le hNreal_pos.le
      have h2 : (2 * Bnd) * ((N : ℝ) * R * probeH N) / 3 ≤
          (2 * (M_b * probeLog N / R)) * ((N : ℝ) * R * probeH N) / 3 := by
        gcongr
      have h3 : (2 * (M_b * probeLog N / R)) * ((N : ℝ) * R * probeH N) / 3 =
          (2 * M_b / 3) * ((N : ℝ) * probeH N * probeLog N) := by
        field_simp [ne_of_gt hR0]
      linarith
    have hden_big_pos : 0 < 2 * (M_v + 2 * M_b / 3) * ((N : ℝ) * probeH N * probeLog N) := by positivity
    have hfrac : (((N : ℝ) * R * probeH N) ^ 2) /
          (2 * (M_v + 2 * M_b / 3) * ((N : ℝ) * probeH N * probeLog N)) ≤
        (((N : ℝ) * R * probeH N) ^ 2) /
          (2 * ((N : ℝ) * v + (2 * Bnd) * ((N : ℝ) * R * probeH N) / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
    have hlhs_eq : (((N : ℝ) * R * probeH N) ^ 2) /
          (2 * (M_v + 2 * M_b / 3) * ((N : ℝ) * probeH N * probeLog N)) =
        c * (N : ℝ) * R ^ 2 * probeH N / probeLog N := by
      unfold c
      field_simp [ne_of_gt hNreal_pos, ne_of_gt hhpos, ne_of_gt hLpos,
        ne_of_gt (show 0 < M_v + 2 * M_b / 3 by positivity)]
    have hneg_lhs : -(((N : ℝ) * R * probeH N) ^ 2) /
          (2 * ((N : ℝ) * v + (2 * Bnd) * ((N : ℝ) * R * probeH N) / 3)) =
        -((((N : ℝ) * R * probeH N) ^ 2) /
          (2 * ((N : ℝ) * v + (2 * Bnd) * ((N : ℝ) * R * probeH N) / 3))) := neg_div _ _
    have hneg_rhs : -c * (N : ℝ) * R ^ 2 * probeH N / probeLog N =
        -(c * (N : ℝ) * R ^ 2 * probeH N / probeLog N) := by ring
    rw [hneg_lhs, hneg_rhs]
    linarith
  -- Component 1: Hit count (`probeHitVar`), works for all `s ≥ 0`.
  let gHit : PhasePoint → ℝ := probeHitVar B X X' R (Icc a b)
  have hgHit_meas : Measurable gHit := measurable_probeHitVar B X X' R hab hsub hR0 hX hX'
  let mHit : ℝ := S.P[fun ω => gHit (S.Z jref ω)]
  let Bad1 : Set Ω := {ω : Ω | (N : ℝ) * R * probeH N ≤
    |∑ j : Fin N, gHit (S.Z j ω) - (N : ℝ) * mHit|}
  have hBad1_meas : MeasurableSet Bad1 := by
    have hm : Measurable (fun ω : Ω => |∑ j : Fin N, gHit (S.Z j ω) - (N : ℝ) * mHit|) :=
      ((Finset.measurable_sum Finset.univ fun j _ => hgHit_meas.comp (S.hZ_meas j)).sub measurable_const).abs
    exact measurableSet_le measurable_const hm
  have hHit_prob : S.P.real {ω : Ω | ∃ t ∈ Icc a b,
      probeR X (fun u => S.Y jref u ω) t ≤ 10 * probeD R X' (fun u => S.U jref u ω) t} ≤
      Chit * R ^ 2 * probeH N :=
    hChit hN S R s hR0 hR1 hRlow hRL2 h0s hsB TG i hIs0 jref a b h0a hab hbs hlen
  have hHit_set_meas : MeasurableSet {ω : Ω | ∃ t ∈ Icc a b,
      probeR X (fun u => S.Y jref u ω) t ≤ 10 * probeD R X' (fun u => S.U jref u ω) t} :=
    measurableSet_probeHit S X X' R jref hab hsub hR0 hX hX'
  have hmHit_eq : mHit = R⁻¹ * S.P.real {ω : Ω | ∃ t ∈ Icc a b,
      probeR X (fun u => S.Y jref u ω) t ≤ 10 * probeD R X' (fun u => S.U jref u ω) t} := by
    let Hset := {ω : Ω | ∃ t ∈ Icc a b,
      probeR X (fun u => S.Y jref u ω) t ≤ 10 * probeD R X' (fun u => S.U jref u ω) t}
    have heq : (fun ω => gHit (S.Z jref ω)) = Hset.indicator (fun _ => R⁻¹) := by
      funext ω
      simp only [gHit, probeHitVar, Set.indicator_apply, Hset, mem_ofPred_eq,
        CharacteristicSample.Y, CharacteristicSample.U]
    change ∫ ω, gHit (S.Z jref ω) ∂S.P = R⁻¹ * S.P.real Hset
    rw [heq, integral_indicator_const _ hHit_set_meas, smul_eq_mul, mul_comm]
  have hmHit_le : mHit ≤ Chit * R * probeH N := by
    rw [hmHit_eq]
    calc R⁻¹ * S.P.real _ ≤ R⁻¹ * (Chit * R ^ 2 * probeH N) :=
          mul_le_mul_of_nonneg_left hHit_prob (inv_nonneg.mpr hR0.le)
      _ = Chit * R * probeH N := by field_simp [ne_of_gt hR0]
  have hHit_sec : ∫ ω, (gHit (S.Z jref ω)) ^ 2 ∂S.P ≤ Chit * probeH N * probeLog N := by
    let Hset := {ω : Ω | ∃ t ∈ Icc a b,
      probeR X (fun u => S.Y jref u ω) t ≤ 10 * probeD R X' (fun u => S.U jref u ω) t}
    have heq : (fun ω => (gHit (S.Z jref ω)) ^ 2) = Hset.indicator (fun _ => (R⁻¹) ^ 2) := by
      funext ω
      simp only [gHit, probeHitVar, Set.indicator_apply, Hset, mem_setOf_eq,
        CharacteristicSample.Y, CharacteristicSample.U]
      split_ifs <;> simp
    rw [heq, integral_indicator_const _ hHit_set_meas, smul_eq_mul, mul_comm]
    calc (R⁻¹) ^ 2 * S.P.real Hset ≤ (R⁻¹) ^ 2 * (Chit * R ^ 2 * probeH N) :=
          mul_le_mul_of_nonneg_left hHit_prob (sq_nonneg _)
      _ = Chit * probeH N := by field_simp [ne_of_gt hR0]
      _ ≤ Chit * probeH N * probeLog N := by
          have : 0 ≤ Chit * probeH N := by positivity
          nlinarith
  have hBad1_prob : S.P.real Bad1 ≤ 2 * Real.exp (-c * (N : ℝ) * R ^ 2 * probeH N / probeLog N) := by
    have htail := probe_iid_tail_of_second_moment S hgHit_meas jref
      (v := Chit * probeH N * probeLog N) (Bnd := R⁻¹) (t := (N : ℝ) * R * probeH N)
      hNpos (by positivity) (inv_nonneg.mpr hR0.le) hHit_sec
      (Filter.Eventually.of_forall fun ω => by
        dsimp [gHit, probeHitVar]; split_ifs <;> simp [abs_of_pos (inv_pos.mpr hR0), inv_nonneg.mpr hR0.le])
      (by positivity)
    refine htail.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine hexp_le (by positivity) ?_ (inv_nonneg.mpr hR0.le) ?_
    · have : Chit ≤ M_v := le_max_left _ _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hhpos.le) hLpos.le
    · have h1 : (1 : ℝ) ≤ M_b * probeLog N := by
        have hMb1 : 1 ≤ M_b := le_max_left _ _; nlinarith
      calc R⁻¹ = 1 / R := (one_div R).symm
        _ ≤ M_b * probeLog N / R := div_le_div_of_nonneg_right h1 hR0.le
  -- Case split on `s = 0` vs `0 < s`.
  by_cases hs : 0 < s
  swap
  · have hs0 : s = 0 := le_antisymm (le_of_not_gt hs) h0s
    have ha0 : a = 0 := le_antisymm (hab.trans (hbs.trans hs0.le)) h0a
    have hb0 : b = 0 := le_antisymm (hbs.trans hs0.le) (h0a.trans hab)
    refine ⟨Bad1ᶜ, hBad1_meas.compl, ?_, ?_⟩
    · rw [measureReal_compl hBad1_meas, probReal_univ]
      have h2leC : (2 : ℝ) ≤ C := (by norm_num : (2 : ℝ) ≤ 12).trans (le_max_left _ _)
      have hexp_pos : 0 ≤ Real.exp (-c * (N : ℝ) * R ^ 2 * probeH N / probeLog N) := (Real.exp_pos _).le
      nlinarith
    · intro ω hω
      have hlt : |∑ j : Fin N, gHit (S.Z j ω) - (N : ℝ) * mHit| < (N : ℝ) * R * probeH N :=
        lt_of_not_ge (by simpa [Bad1] using hω)
      have hcard_eq : ((probeHits X X' (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R (Icc a b)).card : ℝ) =
          R * ∑ j : Fin N, gHit (S.Z j ω) := by
        have hsum_eq : ∑ j : Fin N, gHit (S.Z j ω) =
            R⁻¹ * ((probeHits X X' (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R (Icc a b)).card : ℝ) := by
          unfold probeHits gHit probeHitVar
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : ∃ t ∈ Icc a b, probeR X (fun u => S.Y j u ω) t ≤
              10 * probeD R X' (fun u => S.U j u ω) t
          · have h' : ∃ t ∈ Icc a b, probeR X (fun u => (B.Φ u (S.Z j ω)).1) t ≤
                10 * probeD R X' (fun u => (B.Φ u (S.Z j ω)).2) t := h
            rw [if_pos h', if_pos h]; simp
          · have h' : ¬ ∃ t ∈ Icc a b, probeR X (fun u => (B.Φ u (S.Z j ω)).1) t ≤
                10 * probeD R X' (fun u => (B.Φ u (S.Z j ω)).2) t := h
            rw [if_neg h', if_neg h]; simp
        rw [hsum_eq]; field_simp [ne_of_gt hR0]
      have hC_hit : Chit + 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hcard_eq]
        have hsum_le : ∑ j : Fin N, gHit (S.Z j ω) ≤ (N : ℝ) * (Chit * R * probeH N) + (N : ℝ) * R * probeH N := by
          linarith [le_abs_self (∑ j : Fin N, gHit (S.Z j ω) - (N : ℝ) * mHit),
            mul_le_mul_of_nonneg_left hmHit_le hNreal_pos.le]
        calc R * ∑ j : Fin N, gHit (S.Z j ω)
            ≤ R * ((N : ℝ) * (Chit * R * probeH N) + (N : ℝ) * R * probeH N) :=
              mul_le_mul_of_nonneg_left hsum_le hR0.le
          _ = (Chit + 1) * (N : ℝ) * R ^ 2 * probeH N := by ring
          _ ≤ C * (N : ℝ) * R ^ 2 * probeH N := by gcongr
      · -- All integrals over `Icc 0 0` vanish since `volume (Icc 0 0) = 0`.
        have hIcc0 : volume (Icc a b) = 0 := by rw [ha0, hb0, Real.volume_Icc, sub_self, ENNReal.ofReal_zero]
        have hzero : ∀ j : Fin N, probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 2 = 0 := by
          intro j; unfold probeSingularIntegral probeRawIntegral
          have hmeas0 : volume (Icc a b ∩ {t | probeD R (TG.v i) (fun u => S.U j u ω) t ≤ probeR (TG.x i) (fun t => S.Y j t ω) t}) = 0 :=
            measure_mono_null Set.inter_subset_left hIcc0
          rw [Measure.restrict_eq_zero.mpr hmeas0, integral_zero_measure]
        simp only [hzero, Finset.sum_const_zero, mul_zero]
        positivity
      · have hIcc0 : volume (Icc a b) = 0 := by rw [ha0, hb0, Real.volume_Icc, sub_self, ENNReal.ofReal_zero]
        have hzero : ∀ j : Fin N, probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 3 = 0 := by
          intro j; unfold probeSingularIntegral probeRawIntegral
          have hmeas0 : volume (Icc a b ∩ {t | probeD R (TG.v i) (fun u => S.U j u ω) t ≤ probeR (TG.x i) (fun t => S.Y j t ω) t}) = 0 :=
            measure_mono_null Set.inter_subset_left hIcc0
          rw [Measure.restrict_eq_zero.mpr hmeas0, integral_zero_measure]
        simp only [hzero, Finset.sum_const_zero, mul_zero]
        positivity
      · have hIcc0 : volume (Icc a b) = 0 := by rw [ha0, hb0, Real.volume_Icc, sub_self, ENNReal.ofReal_zero]
        have hzero : ∀ j : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) = 0 := by
          intro j; unfold probeFieldIntegral
          have hmeas0 : volume (Icc a b ∩ {t | probeD R (TG.v i) (fun u => S.U j u ω) t ≤ probeR (TG.x i) (fun t => S.Y j t ω) t}) = 0 :=
            measure_mono_null Set.inter_subset_left hIcc0
          rw [Measure.restrict_eq_zero.mpr hmeas0, integral_zero_measure]
        have hE0 : ∫ t in Icc a b, B.E t (TG.x i t) ∂volume = 0 := by
          rw [Measure.restrict_eq_zero.mpr hIcc0, integral_zero_measure]
        simp only [hzero, hE0, Finset.sum_const_zero, smul_zero, sub_zero, norm_zero]
        positivity
  -- Main case: `0 < s`. Deterministic single-characteristic bounds hold for every `ω`.
  have hA_det : ∀ ω : Ω, |probeAVar B X X' R (Icc a b) (S.Z jref ω)| ≤ Cs * probeLog N / R := by
    intro ω
    have hsb := (hCs hN S ω R s hR0 hR1 hs hsB hRlow TG i hIs0 jref).1
    have hnn : 0 ≤ probeAVar B X X' R (Icc a b) (S.Z jref ω) := by
      unfold probeAVar probeRawIntegral
      exact integral_nonneg fun t => inv_nonneg.mpr (sq_nonneg _)
    rw [abs_of_nonneg hnn]
    have hsub_dom : Icc a b ∩ {t | probeD R X' (fun u => (B.Φ u (S.Z jref ω)).2) t / 2 ≤
          probeR X (fun u => (B.Φ u (S.Z jref ω)).1) t} ⊆
        probeSingleDomain X X' (fun u => S.Y jref u ω) (fun u => S.U jref u ω) R s := by
      intro t ht; exact ⟨⟨h0a.trans ht.1.1, ht.1.2.trans hbs⟩, ht.2⟩
    have hint_big : IntegrableOn (fun t => (probeR X (fun u => S.Y jref u ω) t ^ 2)⁻¹)
        (probeSingleDomain X X' (fun u => S.Y jref u ω) (fun u => S.U jref u ω) R s) volume := by
      have hX_s : ContinuousOn X (Icc 0 s) := by simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hx_cont i
      have hX'_s : ContinuousOn X' (Icc 0 s) := by simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hv_cont i
      have hY_s : ContinuousOn (fun u => S.Y jref u ω) (Icc 0 s) :=
        (S.continuousOn_Y jref ω).mono (Icc_subset_Icc_right hsB)
      have hU_s : ContinuousOn (fun u => S.U jref u ω) (Icc 0 s) :=
        (S.continuousOn_U jref ω).mono (Icc_subset_Icc_right hsB)
      have hmeas_dom : MeasurableSet (probeSingleDomain X X' (fun u => S.Y jref u ω) (fun u => S.U jref u ω) R s) := by
        unfold probeSingleDomain
        have hr_ext := (continuousOn_probeR hX_s hY_s).measurable_piecewise (g := fun _ => (0 : ℝ))
          continuousOn_const measurableSet_Icc
        have hd_ext := ((continuousOn_probeD hR0 hX'_s hU_s).div_const 2).measurable_piecewise
          (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
        have heq : Icc 0 s ∩ {t | probeD R X' (fun u => S.U jref u ω) t / 2 ≤ probeR X (fun u => S.Y jref u ω) t} =
            Icc 0 s ∩ {t | (Icc 0 s).piecewise (fun t => probeD R X' (fun u => S.U jref u ω) t / 2) (fun _ => 0) t ≤
              (Icc 0 s).piecewise (probeR X (fun u => S.Y jref u ω)) (fun _ => 0) t} := by
          ext t; by_cases ht : t ∈ Icc 0 s <;> simp [ht]
        rw [heq]; exact measurableSet_Icc.inter (measurableSet_le hd_ext hr_ext)
      have hfin : volume (probeSingleDomain X X' (fun u => S.Y jref u ω) (fun u => S.U jref u ω) R s) < ⊤ :=
        lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top
      have hmeas_f : AEStronglyMeasurable (fun t => (probeR X (fun u => S.Y jref u ω) t ^ 2)⁻¹)
          (volume.restrict (probeSingleDomain X X' (fun u => S.Y jref u ω) (fun u => S.U jref u ω) R s)) := by
        have hcont : ContinuousOn (fun t => (probeR X (fun u => S.Y jref u ω) t ^ 2)⁻¹)
            (probeSingleDomain X X' (fun u => S.Y jref u ω) (fun u => S.U jref u ω) R s) := by
          refine (((continuousOn_probeR hX_s hY_s).mono Set.inter_subset_left).pow 2).inv₀ fun t ht => ?_
          have hd_ge : R / 2 ≤ probeD R X' (fun u => S.U jref u ω) t / 2 := by
            have hd_geR : R ≤ probeD R X' (fun u => S.U jref u ω) t := by
              unfold probeD probeB
              exact le_div_iff₀ (lt_min one_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hR0) (le_max_left _ _))) |>.mpr
                (by nlinarith [min_le_left (1 : ℝ) (max (Real.sqrt R) ‖X' t - S.U jref t ω‖)])
            linarith
          exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le (by positivity : 0 < R / 2) (hd_ge.trans ht.2)))
        exact hcont.aestronglyMeasurable hmeas_dom
      refine IntegrableOn.of_bound hfin hmeas_f ((2 / R) ^ 2) ?_
      filter_upwards [ae_restrict_mem hmeas_dom] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
      have hd_ge : R / 2 ≤ probeD R X' (fun u => S.U jref u ω) t / 2 := by
        have hd_geR : R ≤ probeD R X' (fun u => S.U jref u ω) t := by
          unfold probeD probeB
          exact le_div_iff₀ (lt_min one_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hR0) (le_max_left _ _))) |>.mpr
            (by nlinarith [min_le_left (1 : ℝ) (max (Real.sqrt R) ‖X' t - S.U jref t ω‖)])
        linarith
      have hr_ge : R / 2 ≤ probeR X (fun u => S.Y jref u ω) t := hd_ge.trans ht.2
      have hsq : (R / 2) ^ 2 ≤ probeR X (fun u => S.Y jref u ω) t ^ 2 :=
        pow_le_pow_left₀ (by positivity) hr_ge 2
      calc (probeR X (fun u => S.Y jref u ω) t ^ 2)⁻¹ ≤ ((R / 2) ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) hsq
        _ = (2 / R) ^ 2 := by field_simp [ne_of_gt hR0]
    exact (setIntegral_mono_set hint_big
      (Filter.Eventually.of_forall fun _ => inv_nonneg.mpr (sq_nonneg _))
      (Filter.Eventually.of_forall hsub_dom)).trans hsb
  -- Component 2: `probeAVar`.
  let gA : PhasePoint → ℝ := probeAVar B X X' R (Icc a b)
  have hgA_meas : Measurable gA := measurable_probeAVar B X X' R hX hX'
  let mA : ℝ := S.P[fun ω => gA (S.Z jref ω)]
  let Bad2 : Set Ω := {ω : Ω | (N : ℝ) * R * probeH N ≤
    |∑ j : Fin N, gA (S.Z j ω) - (N : ℝ) * mA|}
  have hBad2_meas : MeasurableSet Bad2 := by
    have hm : Measurable (fun ω : Ω => |∑ j : Fin N, gA (S.Z j ω) - (N : ℝ) * mA|) :=
      ((Finset.measurable_sum Finset.univ fun j _ => hgA_meas.comp (S.hZ_meas j)).sub measurable_const).abs
    exact measurableSet_le measurable_const hm
  have hA_ms := hCA hN S R s hR0 hR1 hRlow hRL2 h0s hsB TG i hIs0 a b h0a hab hbs hlen jref
  have hBad2_prob : S.P.real Bad2 ≤ 2 * Real.exp (-c * (N : ℝ) * R ^ 2 * probeH N / probeLog N) := by
    have htail := probe_iid_tail_of_second_moment S hgA_meas jref
      (v := CA * probeH N * probeLog N) (Bnd := Cs * probeLog N / R) (t := (N : ℝ) * R * probeH N)
      hNpos (by positivity) (by positivity) hA_ms.2 (Filter.Eventually.of_forall hA_det) (by positivity)
    refine htail.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine hexp_le (by positivity) ?_ (by positivity) ?_
    · have : CA ≤ M_v := (le_max_left _ _).trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hhpos.le) hLpos.le
    · have hle : Cs ≤ M_b := (by linarith : Cs ≤ 2 * Cs).trans (le_max_right _ _)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hLpos.le) hR0.le
  -- Component 3: `probeThirdVar`.
  let g3 : PhasePoint → ℝ := probeThirdVar B X X' R (Icc a b)
  have hg3_meas : Measurable g3 := measurable_probeThirdVar B X X' R hX hX'
  let m3 : ℝ := S.P[fun ω => g3 (S.Z jref ω)]
  let Bad3 : Set Ω := {ω : Ω | (N : ℝ) * R * probeH N ≤
    |∑ j : Fin N, g3 (S.Z j ω) - (N : ℝ) * m3|}
  have hBad3_meas : MeasurableSet Bad3 := by
    have hm : Measurable (fun ω : Ω => |∑ j : Fin N, g3 (S.Z j ω) - (N : ℝ) * m3|) :=
      ((Finset.measurable_sum Finset.univ fun j _ => hg3_meas.comp (S.hZ_meas j)).sub measurable_const).abs
    exact measurableSet_le measurable_const hm
  have h3_ms := hC3 hN S R s hR0 hR1 hRlow hRL2 h0s hsB TG i hIs0 a b h0a hab hbs hlen jref
  have h3_det : ∀ ω : Ω, |g3 (S.Z jref ω)| ≤ (2 * Cs) * probeLog N / R := by
    intro ω
    have hnn : 0 ≤ g3 (S.Z jref ω) := by
      unfold g3 probeThirdVar probeRawIntegral
      exact mul_nonneg hR0.le (integral_nonneg fun t => inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) 3))
    rw [abs_of_nonneg hnn]
    have hle := probeThirdVar_le_two_probeAVar S X X' jref R hR0 hsub hX hX' ω
    have hA_le : probeAVar B X X' R (Icc a b) (S.Z jref ω) ≤ Cs * probeLog N / R := by
      have h := hA_det ω; exact (le_abs_self _).trans h
    calc g3 (S.Z jref ω) ≤ 2 * probeAVar B X X' R (Icc a b) (S.Z jref ω) := hle
      _ ≤ 2 * (Cs * probeLog N / R) := mul_le_mul_of_nonneg_left hA_le (by norm_num)
      _ = (2 * Cs) * probeLog N / R := by ring
  have hBad3_prob : S.P.real Bad3 ≤ 2 * Real.exp (-c * (N : ℝ) * R ^ 2 * probeH N / probeLog N) := by
    have htail := probe_iid_tail_of_second_moment S hg3_meas jref
      (v := C3 * probeH N * probeLog N) (Bnd := (2 * Cs) * probeLog N / R) (t := (N : ℝ) * R * probeH N)
      hNpos (by positivity) (by positivity) h3_ms.2 (Filter.Eventually.of_forall h3_det) (by positivity)
    refine htail.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine hexp_le (by positivity) ?_ (by positivity) ?_
    · have : C3 ≤ M_v := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hhpos.le) hLpos.le
    · have hle : 2 * Cs ≤ M_b := le_max_right _ _
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hLpos.le) hR0.le
  -- Component 4: `probeFieldVar` for each coordinate `r : Fin 3`.
  let gF : Fin 3 → PhasePoint → ℝ := fun r z => (probeFieldVar B X X' R (Icc a b) z) r
  have hgF_meas : ∀ r : Fin 3, Measurable (gF r) := fun r =>
    (EuclideanSpace.proj r).continuous.measurable.comp (measurable_probeFieldVar B X X' R hX hX')
  let mF : Fin 3 → ℝ := fun r => S.P[fun ω => gF r (S.Z jref ω)]
  let BadF : Fin 3 → Set Ω := fun r => {ω : Ω | (N : ℝ) * R * probeH N ≤
    |∑ j : Fin N, gF r (S.Z j ω) - (N : ℝ) * mF r|}
  have hBadF_meas : ∀ r : Fin 3, MeasurableSet (BadF r) := by
    intro r
    have hm : Measurable (fun ω : Ω => |∑ j : Fin N, gF r (S.Z j ω) - (N : ℝ) * mF r|) :=
      ((Finset.measurable_sum Finset.univ fun j _ => (hgF_meas r).comp (S.hZ_meas j)).sub measurable_const).abs
    exact measurableSet_le measurable_const hm
  have hBadF_prob : ∀ r : Fin 3,
      S.P.real (BadF r) ≤ 2 * Real.exp (-c * (N : ℝ) * R ^ 2 * probeH N / probeLog N) := by
    intro r
    have hF_ms := hCF hN S R s hR0 hR1 hRlow hRL2 h0s hsB TG i hIs0 a b h0a hab hbs hlen jref r
    have hF_det : ∀ ω : Ω, |gF r (S.Z jref ω)| ≤ Cs * probeLog N / R := by
      intro ω
      have h1 : |gF r (S.Z jref ω)| ≤ ‖probeFieldVar B X X' R (Icc a b) (S.Z jref ω)‖ :=
        PiLp.norm_apply_le _ r
      have h2 := h1.trans (norm_probeFieldVar_le_probeAVar S X X' jref R hR0 hR1 hsub hX hX' ω)
      exact h2.trans ((le_abs_self _).trans (hA_det ω))
    have htail := probe_iid_tail_of_second_moment S (hgF_meas r) jref
      (v := CF * probeH N * probeLog N) (Bnd := Cs * probeLog N / R) (t := (N : ℝ) * R * probeH N)
      hNpos (by positivity) (by positivity) hF_ms.2 (Filter.Eventually.of_forall hF_det) (by positivity)
    refine htail.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine hexp_le (by positivity) ?_ (by positivity) ?_
    · have : CF ≤ M_v := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hhpos.le) hLpos.le
    · have hle : Cs ≤ M_b := (by linarith : Cs ≤ 2 * Cs).trans (le_max_right _ _)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hLpos.le) hR0.le
  -- Combine all 6 bad events by union bound.
  let Bad : Set Ω := Bad1 ∪ Bad2 ∪ Bad3 ∪ BadF 0 ∪ BadF 1 ∪ BadF 2
  have hBad_meas : MeasurableSet Bad :=
    ((((hBad1_meas.union hBad2_meas).union hBad3_meas).union (hBadF_meas 0)).union (hBadF_meas 1)).union (hBadF_meas 2)
  have hBad_prob : S.P.real Bad ≤ 12 * Real.exp (-c * (N : ℝ) * R ^ 2 * probeH N / probeLog N) := by
    have hu1 := measureReal_union_le (μ := S.P) (Bad1 ∪ Bad2 ∪ Bad3 ∪ BadF 0 ∪ BadF 1) (BadF 2)
    have hu2 := measureReal_union_le (μ := S.P) (Bad1 ∪ Bad2 ∪ Bad3 ∪ BadF 0) (BadF 1)
    have hu3 := measureReal_union_le (μ := S.P) (Bad1 ∪ Bad2 ∪ Bad3) (BadF 0)
    have hu4 := measureReal_union_le (μ := S.P) (Bad1 ∪ Bad2) Bad3
    have hu5 := measureReal_union_le (μ := S.P) Bad1 Bad2
    linarith [hBad1_prob, hBad2_prob, hBad3_prob, hBadF_prob 0, hBadF_prob 1, hBadF_prob 2]
  refine ⟨Badᶜ, hBad_meas.compl, ?_, ?_⟩
  · rw [measureReal_compl hBad_meas, probReal_univ]
    have h12leC : (12 : ℝ) ≤ C := le_max_left _ _
    have hexp_pos : 0 ≤ Real.exp (-c * (N : ℝ) * R ^ 2 * probeH N / probeLog N) := (Real.exp_pos _).le
    nlinarith
  · intro ω hω
    have hnot1 : ω ∉ Bad1 := fun h => hω (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
    have hnot2 : ω ∉ Bad2 := fun h => hω (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    have hnot3 : ω ∉ Bad3 := fun h => hω (Or.inl (Or.inl (Or.inl (Or.inr h))))
    have hnotF0 : ω ∉ BadF 0 := fun h => hω (Or.inl (Or.inl (Or.inr h)))
    have hnotF1 : ω ∉ BadF 1 := fun h => hω (Or.inl (Or.inr h))
    have hnotF2 : ω ∉ BadF 2 := fun h => hω (Or.inr h)
    have hnotF : ∀ r : Fin 3, ω ∉ BadF r := fun r => by fin_cases r <;> assumption
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Bound 1: hit count
      have hlt : |∑ j : Fin N, gHit (S.Z j ω) - (N : ℝ) * mHit| < (N : ℝ) * R * probeH N :=
        lt_of_not_ge (by simpa [Bad1] using hnot1)
      have hcard_eq : ((probeHits X X' (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R (Icc a b)).card : ℝ) =
          R * ∑ j : Fin N, gHit (S.Z j ω) := by
        have hsum_eq : ∑ j : Fin N, gHit (S.Z j ω) =
            R⁻¹ * ((probeHits X X' (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R (Icc a b)).card : ℝ) := by
          unfold probeHits gHit probeHitVar
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : ∃ t ∈ Icc a b, probeR X (fun u => S.Y j u ω) t ≤
              10 * probeD R X' (fun u => S.U j u ω) t <;>
            simp [CharacteristicSample.Y, CharacteristicSample.U, h]
        rw [hsum_eq]; field_simp [ne_of_gt hR0]
      have hC_hit : Chit + 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      rw [hcard_eq]
      have hsum_le : ∑ j : Fin N, gHit (S.Z j ω) ≤ (N : ℝ) * (Chit * R * probeH N) + (N : ℝ) * R * probeH N := by
        linarith [le_abs_self (∑ j : Fin N, gHit (S.Z j ω) - (N : ℝ) * mHit),
          mul_le_mul_of_nonneg_left hmHit_le hNreal_pos.le]
      calc R * ∑ j : Fin N, gHit (S.Z j ω)
          ≤ R * ((N : ℝ) * (Chit * R * probeH N) + (N : ℝ) * R * probeH N) :=
            mul_le_mul_of_nonneg_left hsum_le hR0.le
        _ = (Chit + 1) * (N : ℝ) * R ^ 2 * probeH N := by ring
        _ ≤ C * (N : ℝ) * R ^ 2 * probeH N := by gcongr
    · -- Bound 2: `ν = 2` singular integral
      have hlt : |∑ j : Fin N, gA (S.Z j ω) - (N : ℝ) * mA| < (N : ℝ) * R * probeH N :=
        lt_of_not_ge (by simpa [Bad2] using hnot2)
      have hsum_dom : ∑ j : Fin N, probeSingularIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 2 ≤
          ∑ j : Fin N, gA (S.Z j ω) :=
        Finset.sum_le_sum fun j _ => by
          simpa [gA, probeAVar, CharacteristicSample.Y, CharacteristicSample.U] using
            probeSingularIntegral_le_raw_half S X X' j R 2 hR0 hR1 hsub hX hX' ω
      have hsum_le : ∑ j : Fin N, gA (S.Z j ω) ≤ (N : ℝ) * (CA * probeH N) + (N : ℝ) * R * probeH N := by
        linarith [le_abs_self (∑ j : Fin N, gA (S.Z j ω) - (N : ℝ) * mA),
          mul_le_mul_of_nonneg_left hA_ms.1 hNreal_pos.le]
      have hC_A : CA + 1 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      calc (N : ℝ)⁻¹ * ∑ j : Fin N, probeSingularIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 2
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (CA * probeH N) + (N : ℝ) * R * probeH N) :=
            mul_le_mul_of_nonneg_left (hsum_dom.trans hsum_le) (inv_nonneg.mpr hNreal_pos.le)
        _ = (CA + R) * probeH N := by field_simp [ne_of_gt hNreal_pos]
        _ ≤ C * probeH N := mul_le_mul_of_nonneg_right (by linarith) hhpos.le
    · -- Bound 3: `ν = 3` singular integral
      have hlt : |∑ j : Fin N, g3 (S.Z j ω) - (N : ℝ) * m3| < (N : ℝ) * R * probeH N :=
        lt_of_not_ge (by simpa [Bad3] using hnot3)
      have hsum_dom : R * ∑ j : Fin N, probeSingularIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 3 ≤
          ∑ j : Fin N, g3 (S.Z j ω) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ hR0.le
        simpa [CharacteristicSample.Y, CharacteristicSample.U] using
          probeSingularIntegral_le_raw_half S X X' j R 3 hR0 hR1 hsub hX hX' ω
      have hsum_le : ∑ j : Fin N, g3 (S.Z j ω) ≤
          (N : ℝ) * (C3 * R * probeLog N * probeH N) + (N : ℝ) * R * probeH N := by
        linarith [le_abs_self (∑ j : Fin N, g3 (S.Z j ω) - (N : ℝ) * m3),
          mul_le_mul_of_nonneg_left h3_ms.1 hNreal_pos.le]
      have hC_3 : C3 + 1 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hmul_R : R * ((N : ℝ)⁻¹ * ∑ j : Fin N,
            probeSingularIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 3) ≤
          R * (C * probeLog N * probeH N) := by
        calc R * ((N : ℝ)⁻¹ * ∑ j : Fin N,
                probeSingularIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 3)
            = (N : ℝ)⁻¹ * (R * ∑ j : Fin N,
                probeSingularIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 3) := by ring
          _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (C3 * R * probeLog N * probeH N) + (N : ℝ) * R * probeH N) :=
              mul_le_mul_of_nonneg_left (hsum_dom.trans hsum_le) (inv_nonneg.mpr hNreal_pos.le)
          _ = R * (C3 * probeLog N + 1) * probeH N := by field_simp [ne_of_gt hNreal_pos]
          _ ≤ R * (C * probeLog N * probeH N) := by
              have h1 : C3 * probeLog N + 1 ≤ C * probeLog N := by nlinarith
              have h2 := mul_le_mul_of_nonneg_left h1 hR0.le
              have h3 := mul_le_mul_of_nonneg_right h2 hhpos.le
              linarith
      exact le_of_mul_le_mul_left hmul_R hR0
    · -- Bound 4: signed field integral
      have hE_cont : ContinuousOn (fun t => B.E t (X t)) (Icc a b) :=
        B.hE_cont.comp (continuousOn_id.prodMk hX) (fun t ht => ⟨hsub ht, trivial⟩)
      have hE_int : IntegrableOn (fun t => B.E t (X t)) (Icc a b) volume :=
        hE_cont.integrableOn_compact isCompact_Icc
      let v : R3 := (N : ℝ)⁻¹ • (∑ j : Fin N,
          probeFieldIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b)) -
        ∫ t in Icc a b, B.E t (X t) ∂volume
      have hv_coord : ∀ r : Fin 3, |v r| ≤ (CF + 1) * R * probeLog N * probeH N := by
        intro r
        have hlt : |∑ j : Fin N, gF r (S.Z j ω) - (N : ℝ) * mF r| < (N : ℝ) * R * probeH N :=
          lt_of_not_ge (by simpa [BadF] using hnotF r)
        have hF_mean := (hCF hN S R s hR0 hR1 hRlow hRL2 h0s hsB TG i hIs0 a b h0a hab hbs hlen jref r).1
        have hcoord_E : (∫ t in Icc a b, B.E t (X t) ∂volume) r =
            ∫ t in Icc a b, (B.E t (X t)) r ∂volume :=
          (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj r) hE_int).symm
        have hcoord_sum : ((N : ℝ)⁻¹ • (∑ j : Fin N,
              probeFieldIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b))) r =
            (N : ℝ)⁻¹ * ∑ j : Fin N, gF r (S.Z j ω) := by
          have hproj_sum : (∑ j : Fin N,
              probeFieldIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b)) r =
              ∑ j : Fin N, gF r (S.Z j ω) := by
            simpa [gF, probeFieldVar, CharacteristicSample.Y, CharacteristicSample.U] using
              map_sum (EuclideanSpace.proj r)
                (fun j : Fin N => probeFieldIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b))
                Finset.univ
          simp only [PiLp.smul_apply, smul_eq_mul, hproj_sum]
        have hvr : v r = ((N : ℝ)⁻¹ * ∑ j : Fin N, gF r (S.Z j ω) - mF r) +
            (mF r - ∫ t in Icc a b, (B.E t (X t)) r ∂volume) := by
          simp only [v, PiLp.sub_apply, hcoord_sum, hcoord_E]; ring
        have hterm1 : |(N : ℝ)⁻¹ * ∑ j : Fin N, gF r (S.Z j ω) - mF r| ≤ R * probeH N := by
          have heq : (N : ℝ)⁻¹ * ∑ j : Fin N, gF r (S.Z j ω) - mF r =
              (N : ℝ)⁻¹ * (∑ j : Fin N, gF r (S.Z j ω) - (N : ℝ) * mF r) := by
            field_simp [ne_of_gt hNreal_pos]
          rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hNreal_pos)]
          calc (N : ℝ)⁻¹ * |∑ j : Fin N, gF r (S.Z j ω) - (N : ℝ) * mF r|
              ≤ (N : ℝ)⁻¹ * ((N : ℝ) * R * probeH N) :=
                mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hNreal_pos.le)
            _ = R * probeH N := by field_simp [ne_of_gt hNreal_pos]
        have hterm2 : |mF r - ∫ t in Icc a b, (B.E t (X t)) r ∂volume| ≤ CF * probeH N * R := by
          have hF_int : Integrable (fun ω => probeFieldVar B X X' R (Icc a b) (S.Z jref ω)) S.P := by
            refine Integrable.of_bound
              ((measurable_probeFieldVar B X X' R hX hX').comp (S.hZ_meas jref)).aestronglyMeasurable
              ((b - a) * (2 / R) ^ 2) ?_
            filter_upwards with ω'
            exact (norm_probeFieldVar_le_probeAVar S X X' jref R hR0 hR1 hsub hX hX' ω').trans
              (by simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ probeAVar B X X' R (Icc a b) (S.Z jref ω') by
                unfold probeAVar probeRawIntegral; exact integral_nonneg fun _ => inv_nonneg.mpr (sq_nonneg _))] using
                norm_probeAVar_le S X X' jref R hR0 hsub hab hX hX' ω')
          have hmF_eq : mF r = (∫ ω', probeFieldVar B X X' R (Icc a b) (S.Z jref ω') ∂S.P) r :=
            ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj r) hF_int
          rw [hmF_eq]
          exact hF_mean
        calc |v r| ≤ |(N : ℝ)⁻¹ * ∑ j : Fin N, gF r (S.Z j ω) - mF r| +
              |mF r - ∫ t in Icc a b, (B.E t (X t)) r ∂volume| := by rw [hvr]; exact abs_add_le _ _
          _ ≤ R * probeH N + CF * probeH N * R := add_le_add hterm1 hterm2
          _ = (CF + 1) * R * probeH N := by ring
          _ ≤ (CF + 1) * R * probeLog N * probeH N := by
              have h1 : (CF + 1) * R * probeH N * 1 ≤ (CF + 1) * R * probeH N * probeLog N :=
                mul_le_mul_of_nonneg_left hLge1 (by positivity)
              linarith
      have hnorm_v : ‖v‖ ≤ 2 * (CF + 1) * R * probeLog N * probeH N := by
        have hsq : ‖v‖ ^ 2 ≤ (2 * (CF + 1) * R * probeLog N * probeH N) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hsum3 : ∑ r : Fin 3, ‖v r‖ ^ 2 ≤ ∑ _r : Fin 3, ((CF + 1) * R * probeLog N * probeH N) ^ 2 :=
            Finset.sum_le_sum fun r _ => by
              rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_coord r) 2
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum3
          have h34 : (3 : ℝ) * ((CF + 1) * R * probeLog N * probeH N) ^ 2 ≤
              (2 * (CF + 1) * R * probeLog N * probeH N) ^ 2 := by
            have : (0 : ℝ) ≤ ((CF + 1) * R * probeLog N * probeH N) ^ 2 := sq_nonneg _
            nlinarith
          exact hsum3.trans h34
        calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
          _ ≤ Real.sqrt ((2 * (CF + 1) * R * probeLog N * probeH N) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 2 * (CF + 1) * R * probeLog N * probeH N := Real.sqrt_sq (by positivity)
      have hCF_le : 2 * (CF + 1) ≤ C :=
        (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      exact hnorm_v.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCF_le hR0.le) hLpos.le) hhpos.le)

end Section1
end CoulombR3
