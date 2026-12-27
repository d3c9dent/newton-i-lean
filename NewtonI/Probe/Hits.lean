import NewtonI.Probe.Sample
 
/-! Newton-I, §3.2. Adapted from CoulombR3.Section1.ProbeMeasurable.
The characteristics follow the attractive field. -/
open scoped BigOperators Classical ENNReal
open MeasureTheory ProbabilityTheory Set
open CoulombR3.Section1
namespace NewtonI
universe u
set_option maxHeartbeats 1500000

variable {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Joint measurability of `(t,ω) ↦ probeR X (Y_j(t,ω)) t` for a fixed globally measurable
deterministic probe `X`. -/
lemma pull_measurable_probeR_joint (S : NewtonSample B N Ω) (X : ℝ → R3)
    (hX : Measurable X) (j : Fin N) :
    Measurable (fun p : ℝ × Ω => probeR X (fun u => S.Y j u p.2) p.1) := by
  unfold probeR
  have hXp : Measurable (fun p : ℝ × Ω => X p.1) := hX.comp measurable_fst
  have hYp : Measurable (fun p : ℝ × Ω => S.Y j p.1 p.2) := S.measurable_Y_joint j
  exact (hXp.sub hYp).norm

/-- Joint measurability of `(t,ω) ↦ probeB R X' (U_j(t,ω)) t` for a fixed globally measurable
deterministic probe velocity `X'`. -/
lemma pull_measurable_probeB_joint (S : NewtonSample B N Ω) (R : ℝ) (X' : ℝ → R3)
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
lemma pull_measurable_probeD_joint (S : NewtonSample B N Ω) (R : ℝ) (X' : ℝ → R3)
    (hX' : Measurable X') (j : Fin N) :
    Measurable (fun p : ℝ × Ω => probeD R X' (fun u => S.U j u p.2) p.1) := by
  have hB : Measurable (fun p : ℝ × Ω => probeB R X' (fun u => S.U j u p.2) p.1) :=
    pull_measurable_probeB_joint S R X' hX' j
  have h : Measurable (fun p : ℝ × Ω => R / probeB R X' (fun u => S.U j u p.2) p.1) :=
    measurable_const.div hB
  simpa [probeD] using h

/-- Swapped-order version of `pull_measurable_probeR_joint`: the parameter `ω` is the first
coordinate. -/
lemma pull_measurable_probeR_joint_swap (S : NewtonSample B N Ω) (X : ℝ → R3)
    (hX : Measurable X) (j : Fin N) :
    Measurable (fun p : Ω × ℝ => probeR X (fun u => S.Y j u p.1) p.2) := by
  unfold probeR
  have hXp : Measurable (fun p : Ω × ℝ => X p.2) := hX.comp measurable_snd
  have hYp : Measurable (fun p : Ω × ℝ => S.Y j p.2 p.1) :=
    (S.measurable_Y_joint j).comp measurable_swap
  exact (hXp.sub hYp).norm

/-- Swapped-order version of `pull_measurable_probeD_joint`. -/
lemma pull_measurable_probeD_joint_swap (S : NewtonSample B N Ω) (R : ℝ) (X' : ℝ → R3)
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
lemma pull_measurable_probeR_joint_restrict (S : NewtonSample B N Ω) (X : ℝ → R3) {a b : ℝ}
    (hX : ContinuousOn X (Icc a b)) (j : Fin N) :
    Measurable (fun p : ℝ × Ω =>
      if p.1 ∈ Icc a b then probeR X (fun u => S.Y j u p.2) p.1 else 0) := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  have hXe : Measurable Xe := measurable_extendByZero hX
  have hR : Measurable (fun p : ℝ × Ω => probeR Xe (fun u => S.Y j u p.2) p.1) :=
    pull_measurable_probeR_joint S Xe hXe j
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
lemma pull_measurable_probeB_joint_restrict (S : NewtonSample B N Ω) (R : ℝ) (X' : ℝ → R3)
    {a b : ℝ} (hX' : ContinuousOn X' (Icc a b)) (j : Fin N) :
    Measurable (fun p : ℝ × Ω =>
      if p.1 ∈ Icc a b then probeB R X' (fun u => S.U j u p.2) p.1 else 0) := by
  classical
  let Xe : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX'
  have hB : Measurable (fun p : ℝ × Ω => probeB R Xe (fun u => S.U j u p.2) p.1) :=
    pull_measurable_probeB_joint S R Xe hXe j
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
lemma pull_measurable_probeD_joint_restrict (S : NewtonSample B N Ω) (R : ℝ) (X' : ℝ → R3)
    {a b : ℝ} (hX' : ContinuousOn X' (Icc a b)) (j : Fin N) :
    Measurable (fun p : ℝ × Ω =>
      if p.1 ∈ Icc a b then probeD R X' (fun u => S.U j u p.2) p.1 else 0) := by
  classical
  let Xe : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX'
  have hD : Measurable (fun p : ℝ × Ω => probeD R Xe (fun u => S.U j u p.2) p.1) :=
    pull_measurable_probeD_joint S R Xe hXe j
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
lemma pull_measurable_probeHitFunction_restrict
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (R : ℝ) (j : Fin N)
    {a b : ℝ} (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun p : ℝ × Ω =>
      if p.1 ∈ Icc a b then
        probeR X (fun u => S.Y j u p.2) p.1 -
          10 * probeD R X' (fun u => S.U j u p.2) p.1
      else 0) := by
  have hA := pull_measurable_probeR_joint_restrict S X hX j
  have hD := pull_measurable_probeD_joint_restrict S R X' hX' j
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
theorem pull_measurableSet_probeHit
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (R : ℝ) (j : Fin N)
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
        else 0) := pull_measurable_probeHitFunction_restrict S X X' R j hX hX'
    have hXe_meas : Measurable (extendByZero X a b) := measurable_extendByZero hX
    have hX'e_meas : Measurable (extendByZero X' a b) := measurable_extendByZero hX'
    have hMeasQ : ∀ q : {q : ℚ // (q : ℝ) ∈ Icc a b},
        Measurable (fun ω : Ω => f (q : ℝ) ω) := by
      intro q
      have hRj := pull_measurable_probeR_joint S (extendByZero X a b) hXe_meas j
      have hDj := pull_measurable_probeD_joint S R (extendByZero X' a b) hX'e_meas j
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

/-- **Measurability of the hitting count.** -/
lemma pull_measurable_probeHits_card
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (R : ℝ)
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
    pull_measurableSet_probeHit S X X' R j hab hsub hR hX hX'
  exact Measurable.ite hset (measurable_const (a := (1 : ℝ))) (measurable_const (a := (0 : ℝ)))

end NewtonI
