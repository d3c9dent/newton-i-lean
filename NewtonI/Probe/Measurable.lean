import NewtonI.Probe.Hits
 
/-! Newton-I, §3.2. Adapted from CoulombR3.Section1.ProbeMeasurable.
The characteristics follow the attractive field. -/
open scoped BigOperators Classical ENNReal
open MeasureTheory ProbabilityTheory Set
open CoulombR3.Section1
namespace NewtonI
universe u
set_option maxHeartbeats 1500000

variable {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- **Measurability of the raw singular integral over a cutoff domain.**  For a deterministic
probe `(X,X')` continuous on `[a,b]`, a characteristic `j`, and any cutoff `c`, the function
`ω ↦ ∫_{[a,b] ∩ {d / c ≤ r}} r^{-ν} dt` is measurable. -/
lemma pull_measurable_probeRawIntegral_div
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R c : ℝ) (ν : ℕ)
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
    pull_measurable_probeR_joint_swap S Xe hXe j
  have hDmap : Measurable (fun p : Ω × ℝ => probeD R X'e (fun u => S.U j u p.1) p.2) :=
    pull_measurable_probeD_joint_swap S R X'e hX'e j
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
lemma pull_measurable_probeRawIntegral_singleDomain
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R : ℝ) (ν : ℕ)
    {a b : ℝ} (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun ω : Ω =>
      probeRawIntegral X (fun t => S.Y j t ω)
        (Icc a b ∩ {t | probeD R X' (fun u => S.U j u ω) t / 2 ≤
          probeR X (fun u => S.Y j u ω) t}) ν) :=
  pull_measurable_probeRawIntegral_div S X X' j R 2 ν hX hX'

/-- Measurability of the raw integral over the singular domain `[a,b] ∩ {d ≤ r}`. -/
lemma pull_measurable_probeRawIntegral_singularDomain
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R : ℝ) (ν : ℕ)
    {a b : ℝ} (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun ω : Ω =>
      probeRawIntegral X (fun t => S.Y j t ω)
        (Icc a b ∩ {t | probeD R X' (fun u => S.U j u ω) t ≤
          probeR X (fun u => S.Y j u ω) t}) ν) := by
  simpa [div_one] using
    pull_measurable_probeRawIntegral_div S X X' j R 1 ν hX hX'

/-- Measurability of `probeSingularIntegral` on a fixed interval `[a,b]`. -/
lemma pull_measurable_probeSingularIntegral
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R : ℝ) (ν : ℕ)
    {a b : ℝ} (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun ω : Ω =>
      probeSingularIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) ν) := by
  simpa [probeSingularIntegral] using
    pull_measurable_probeRawIntegral_singularDomain S X X' j R ν hX hX'

/-- Measurability of `probeRawIntegral` over `probeSingleDomain`. -/
lemma pull_measurable_probeRawIntegral_singleDomain'
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R : ℝ) (ν : ℕ)
    {s : ℝ} (hX : ContinuousOn X (Icc 0 s)) (hX' : ContinuousOn X' (Icc 0 s)) :
    Measurable (fun ω : Ω =>
      probeRawIntegral X (fun t => S.Y j t ω)
        (probeSingleDomain X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R s) ν) := by
  simpa [probeSingleDomain] using
    pull_measurable_probeRawIntegral_singleDomain (S := S) (X := X) (X' := X') j R ν
      (a := 0) (b := s) hX hX'

/-- **Measurability of the restricted field integral.** -/
lemma pull_measurable_pullIntegral
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R : ℝ)
    {a b : ℝ} (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun ω : Ω =>
      pullIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b)) := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX
  have hX'e : Measurable X'e := measurable_extendByZero hX'
  have hRmap : Measurable (fun p : Ω × ℝ => probeR Xe (fun u => S.Y j u p.1) p.2) :=
    pull_measurable_probeR_joint_swap S Xe hXe j
  have hDmap : Measurable (fun p : Ω × ℝ => probeD R X'e (fun u => S.U j u p.1) p.2) :=
    pull_measurable_probeD_joint_swap S R X'e hX'e j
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
  let G : Ω × ℝ → R3 := fun p => gravity (Xe p.2 - S.Y j p.2 p.1)
  have hGmeas : Measurable G := by
    dsimp [G]
    exact measurable_gravity.comp (hXet.sub hYmap)
  let s : Ω → Set ℝ := fun ω =>
    Icc a b ∩ {t | probeD R X' (fun u => S.U j u ω) t ≤
      probeR X (fun u => S.Y j u ω) t}
  let g : Ω × ℝ → R3 := fun p => gravity (X p.2 - S.Y j p.2 p.1)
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
  simpa [s, g, pullIntegral] using hmeas

/-- **Measurability of `probeSingleBounds`.**  For fixed deterministic probes `X, X'` continuous
on `[0,s]`, the event that the deterministic single-characteristic bounds `(eq:single)` hold for
all characteristics is measurable (a finite intersection over `Fin N`). -/
lemma pull_measurableSet_probeSingleBounds
    (S : NewtonSample B N Ω) (X X' : ℝ → R3)
    (R s C : ℝ) (hX : ContinuousOn X (Icc 0 s)) (hX' : ContinuousOn X' (Icc 0 s)) :
    MeasurableSet {ω : Ω |
      probeSingleBounds X X' (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R s C} := by
  classical
  have hfun2 : ∀ j : Fin N,
      Measurable (fun ω : Ω => probeRawIntegral X (fun t => S.Y j t ω)
        (probeSingleDomain X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R s) 2) :=
    fun j => pull_measurable_probeRawIntegral_singleDomain' S X X' j R 2 hX hX'
  have hfun3 : ∀ j : Fin N,
      Measurable (fun ω : Ω => probeRawIntegral X (fun t => S.Y j t ω)
        (probeSingleDomain X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R s) 3) :=
    fun j => pull_measurable_probeRawIntegral_singleDomain' S X X' j R 3 hX hX'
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
lemma pull_measurableSet_pullWindow_fixed
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (R C : ℝ)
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
              pullIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω)
                R (Icc a b)) -
            ∫ t in Icc a b, B.E t (X t)‖ ≤ C * R * probeLog N * probeH N} := by
  classical
  have hcard : Measurable (fun ω : Ω =>
      ((probeHits X X' (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R (Icc a b)).card : ℝ)) :=
    pull_measurable_probeHits_card S X X' R hab hsub hR hX hX'
  have hsum2 : Measurable (fun ω : Ω =>
      ∑ j : Fin N, probeSingularIntegral X X' (fun t => S.Y j t ω)
        (fun t => S.U j t ω) R (Icc a b) 2) := by
    refine Finset.measurable_sum Finset.univ ?_
    intro j _
    exact pull_measurable_probeSingularIntegral S X X' j R 2 hX hX'
  have hsum3 : Measurable (fun ω : Ω =>
      ∑ j : Fin N, probeSingularIntegral X X' (fun t => S.Y j t ω)
        (fun t => S.U j t ω) R (Icc a b) 3) := by
    refine Finset.measurable_sum Finset.univ ?_
    intro j _
    exact pull_measurable_probeSingularIntegral S X X' j R 3 hX hX'
  have hfield : Measurable (fun ω : Ω =>
      ∑ j : Fin N, pullIntegral X X' (fun t => S.Y j t ω)
        (fun t => S.U j t ω) R (Icc a b)) := by
    refine Finset.measurable_sum Finset.univ ?_
    intro j _
    exact pull_measurable_pullIntegral S X X' j R hX hX'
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
      ‖(N : ℝ)⁻¹ • (∑ j : Fin N, pullIntegral X X' (fun t => S.Y j t ω)
          (fun t => S.U j t ω) R (Icc a b)) -
        ∫ t in Icc a b, B.E t (X t)‖) := by
    have hscaled : Measurable (fun ω : Ω =>
        (N : ℝ)⁻¹ • (∑ j : Fin N, pullIntegral X X' (fun t => S.Y j t ω)
          (fun t => S.U j t ω) R (Icc a b))) :=
      hfield.const_smul ((N : ℝ)⁻¹)
    exact (hscaled.sub (measurable_const (a := ∫ t in Icc a b, B.E t (X t)))).norm
  have hD : MeasurableSet {ω : Ω |
      ‖(N : ℝ)⁻¹ • (∑ j : Fin N, pullIntegral X X' (fun t => S.Y j t ω)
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
              pullIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω)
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
        ‖(N : ℝ)⁻¹ • (∑ j : Fin N, pullIntegral X X' (fun t => S.Y j t ω)
            (fun t => S.U j t ω) R (Icc a b)) -
          ∫ t in Icc a b, B.E t (X t)‖ ≤ C * R * probeLog N * probeH N})) := by
    ext ω
    simp
  rw [hset]
  exact hA.inter (hB.inter (hCset.inter hD))

end NewtonI
