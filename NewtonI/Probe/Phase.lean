import NewtonI.Probe.Fubini
 
/-! Newton-I, §3.2. Adapted from CoulombR3.Section1.ProbeFubini.
The characteristics follow the attractive field. -/
open scoped BigOperators Classical ENNReal
open MeasureTheory ProbabilityTheory Set
open CoulombR3.Section1
namespace NewtonI
universe u
set_option maxHeartbeats 1500000

namespace NewtonSample

variable {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The cutoff integrand as a function on phase space at a fixed time. -/
noncomputable def probeCutIntegrandPhase (X X' : ℝ → R3) (R c : ℝ) (ν : ℕ) (t : ℝ)
    (z : PhasePoint) : ℝ :=
  if probeD R X' (fun _ => z.2) t / c ≤ probeR X (fun _ => z.1) t then
    ((probeR X (fun _ => z.1) t) ^ ν)⁻¹ else 0

lemma measurable_probeCutIntegrandPhase (X X' : ℝ → R3) (R c : ℝ) (ν : ℕ) (t : ℝ) :
    Measurable (probeCutIntegrandPhase X X' R c ν t) := by
  unfold probeCutIntegrandPhase
  have hR : Measurable (fun z : PhasePoint => probeR X (fun _ => z.1) t) := by
    unfold probeR
    have h1 : Measurable (fun z : PhasePoint => X t - z.1) :=
      measurable_const.sub measurable_fst
    simpa using h1.norm
  have hD : Measurable (fun z : PhasePoint => probeD R X' (fun _ => z.2) t) := by
    have hnorm : Measurable (fun z : PhasePoint => ‖X' t - z.2‖) :=
      (measurable_const.sub measurable_snd).norm
    have h1 : Measurable (fun _ : PhasePoint => (1 : ℝ)) := measurable_const
    have hsqrt : Measurable (fun _ : PhasePoint => Real.sqrt R) := measurable_const
    have hmin : Measurable (fun z : PhasePoint =>
        min (1 : ℝ) (max (Real.sqrt R) ‖X' t - z.2‖)) := h1.min (hsqrt.max hnorm)
    have h : Measurable (fun z : PhasePoint =>
        R / min (1 : ℝ) (max (Real.sqrt R) ‖X' t - z.2‖)) :=
      measurable_const.div hmin
    simpa [probeD, probeB] using h
  have hcond : MeasurableSet {z : PhasePoint |
      probeD R X' (fun _ => z.2) t / c ≤ probeR X (fun _ => z.1) t} :=
    measurableSet_le (hD.div_const c) hR
  exact Measurable.ite hcond ((hR.pow_const ν).inv) measurable_const

/-- **Reduction of a one-time probe expectation to the phase-space density.** -/
lemma integral_probeCutIntegrand_eq_phaseDensity
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R c : ℝ) (ν : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T) :
    (∫ ω, probeCutIntegrand S X X' j R c ν (ω, t) ∂S.P)
      = ∫ z : PhasePoint,
          probeCutIntegrandPhase X X' R c ν t z ∂(phaseDensity (B.f t)) := by
  let φ : Ω → PhasePoint := fun ω => (S.Y j t ω, S.U j t ω)
  have hmap : Measure.map φ S.P = phaseDensity (B.f t) := S.law_at_time j ht
  have hφ : AEMeasurable φ S.P :=
    ((S.measurable_Y j t).prodMk (S.measurable_U j t)).aemeasurable
  have hmeas : AEStronglyMeasurable (probeCutIntegrandPhase X X' R c ν t)
      (Measure.map φ S.P) :=
    (measurable_probeCutIntegrandPhase X X' R c ν t).aestronglyMeasurable
  have hfun : (∫ ω, probeCutIntegrand S X X' j R c ν (ω, t) ∂S.P)
      = ∫ ω, probeCutIntegrandPhase X X' R c ν t (φ ω) ∂S.P := by
    apply integral_congr_ae
    filter_upwards with ω
    simp [probeCutIntegrand, probeCutIntegrandPhase, φ, probeR, probeD, probeB]
    rfl
  rw [hfun, ← hmap]
  exact (integral_map hφ hmeas).symm

/-- **Phase-space form of the expected raw singular integral.** -/
lemma integral_probeRawIntegral_div_swap_phase
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R c : ℝ) (ν : ℕ) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T) (hR : 0 < R) (hc : 0 < c)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    (∫ ω, probeRawIntegral X (fun t => S.Y j t ω)
        (Icc a b ∩ {t | probeD R X' (fun u => S.U j u ω) t / c ≤
          probeR X (fun t => S.Y j t ω) t}) ν ∂S.P)
      = ∫ t in Icc a b, (∫ z : PhasePoint,
          probeCutIntegrandPhase X X' R c ν t z ∂(phaseDensity (B.f t))) ∂volume := by
  rw [integral_probeRawIntegral_div_swap S X X' j R c ν hab hsub hR hc hX hX']
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  exact integral_probeCutIntegrand_eq_phaseDensity S X X' j R c ν (hsub ht)

/-- The cutoff integrand of the displayed field integral as a function on phase space. -/
noncomputable def probeFieldCutIntegrandPhase (X X' : ℝ → R3) (R : ℝ) (t : ℝ)
    (z : PhasePoint) : R3 :=
  if probeD R X' (fun _ => z.2) t ≤ probeR X (fun _ => z.1) t then
    gravity (X t - z.1) else 0

lemma measurable_probeFieldCutIntegrandPhase (X X' : ℝ → R3) (R : ℝ) (t : ℝ) :
    Measurable (probeFieldCutIntegrandPhase X X' R t) := by
  unfold probeFieldCutIntegrandPhase
  have hR : Measurable (fun z : PhasePoint => probeR X (fun _ => z.1) t) := by
    unfold probeR
    have h1 : Measurable (fun z : PhasePoint => X t - z.1) :=
      measurable_const.sub measurable_fst
    simpa using h1.norm
  have hD : Measurable (fun z : PhasePoint => probeD R X' (fun _ => z.2) t) := by
    have hnorm : Measurable (fun z : PhasePoint => ‖X' t - z.2‖) :=
      (measurable_const.sub measurable_snd).norm
    have h1 : Measurable (fun _ : PhasePoint => (1 : ℝ)) := measurable_const
    have hsqrt : Measurable (fun _ : PhasePoint => Real.sqrt R) := measurable_const
    have hmin : Measurable (fun z : PhasePoint =>
        min (1 : ℝ) (max (Real.sqrt R) ‖X' t - z.2‖)) := h1.min (hsqrt.max hnorm)
    have h : Measurable (fun z : PhasePoint =>
        R / min (1 : ℝ) (max (Real.sqrt R) ‖X' t - z.2‖)) :=
      measurable_const.div hmin
    simpa [probeD, probeB] using h
  have hK : Measurable (fun z : PhasePoint => gravity (X t - z.1)) :=
    measurable_gravity.comp (measurable_const.sub measurable_fst)
  exact Measurable.ite (measurableSet_le hD hR) hK measurable_const

/-- **Reduction of a one-time field-integral expectation to the phase-space density.** -/
lemma integral_probeFieldCutIntegrand_eq_phaseDensity
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T) :
    (∫ ω, probeFieldCutIntegrand S X X' j R (ω, t) ∂S.P)
      = ∫ z : PhasePoint,
          probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t)) := by
  let φ : Ω → PhasePoint := fun ω => (S.Y j t ω, S.U j t ω)
  have hmap : Measure.map φ S.P = phaseDensity (B.f t) := S.law_at_time j ht
  have hφ : AEMeasurable φ S.P :=
    ((S.measurable_Y j t).prodMk (S.measurable_U j t)).aemeasurable
  have hmeas : AEStronglyMeasurable (probeFieldCutIntegrandPhase X X' R t)
      (Measure.map φ S.P) :=
    (measurable_probeFieldCutIntegrandPhase X X' R t).aestronglyMeasurable
  have hfun : (∫ ω, probeFieldCutIntegrand S X X' j R (ω, t) ∂S.P)
      = ∫ ω, probeFieldCutIntegrandPhase X X' R t (φ ω) ∂S.P := by
    apply integral_congr_ae
    filter_upwards with ω
    simp [probeFieldCutIntegrand, probeFieldCutIntegrandPhase, φ, probeR, probeD, probeB]
    rfl
  rw [hfun, ← hmap]
  exact (integral_map hφ hmeas).symm

/-- **Phase-space form of the expected truncated field integral.** -/
lemma integral_pullIntegral_swap_phase
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R : ℝ) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T) (hR : 0 < R)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    (∫ ω, pullIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω)
        R (Icc a b) ∂S.P)
      = ∫ t in Icc a b, (∫ z : PhasePoint,
          probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t))) ∂volume := by
  rw [integral_pullIntegral_swap S X X' j R hab hsub hR hX hX']
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  exact integral_probeFieldCutIntegrand_eq_phaseDensity S X X' j R (hsub ht)


/-- **Change of variables to the phase-space density at a fixed time.** -/
lemma integral_law_at_time
    {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (j : Fin N) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) B.T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (F : PhasePoint → E)
    (hF : AEStronglyMeasurable F (phaseDensity (B.f t))) :
    (∫ ω, F (S.Y j t ω, S.U j t ω) ∂S.P)
      = ∫ z : PhasePoint, F z ∂(phaseDensity (B.f t)) := by
  have hmap := S.law_at_time j ht
  have hφ : AEMeasurable (fun ω : Ω => (S.Y j t ω, S.U j t ω)) S.P :=
    ((S.measurable_Y j t).prodMk (S.measurable_U j t)).aemeasurable
  have hF' : AEStronglyMeasurable F
      (Measure.map (fun ω : Ω => (S.Y j t ω, S.U j t ω)) S.P) := by
    rw [hmap]
    exact hF
  rw [← hmap]
  exact (integral_map hφ hF').symm


lemma measurable_probeB_joint_swap (S : NewtonSample B N Ω) (R : ℝ)
    (X' : ℝ → R3) (hX' : Measurable X') (j : Fin N) :
    Measurable (fun p : Ω × ℝ =>
      probeB R X' (fun u => S.U j u p.1) p.2) := by
  unfold probeB
  have hX'p : Measurable (fun p : Ω × ℝ => X' p.2) := hX'.comp measurable_snd
  have hUp : Measurable (fun p : Ω × ℝ => S.U j p.2 p.1) :=
    (S.measurable_U_joint j).comp measurable_swap
  have hnorm : Measurable (fun p : Ω × ℝ =>
      ‖X' p.2 - S.U j p.2 p.1‖) := (hX'p.sub hUp).norm
  have h1 : Measurable (fun _ : Ω × ℝ => (1 : ℝ)) := measurable_const
  have hsqrt : Measurable (fun _ : Ω × ℝ => Real.sqrt R) := measurable_const
  exact h1.min (hsqrt.max hnorm)


lemma norm_sub_le_of_probeB_le {R Q : ℝ} (hQlow : Real.sqrt R ≤ Q) (hQ1 : Q < 1)
    {X' U : ℝ → R3} {t : ℝ} (h : probeB R X' U t ≤ Q) :
    ‖X' t - U t‖ ≤ Q := by
  unfold probeB at h
  by_contra hd
  push Not at hd
  have hle : Real.sqrt R ≤ ‖X' t - U t‖ := le_trans hQlow hd.le
  have hmax : max (Real.sqrt R) ‖X' t - U t‖ = ‖X' t - U t‖ := max_eq_right hle
  rw [hmax] at h
  rcases min_le_iff.mp h with h1 | h2
  · linarith
  · exact (not_lt_of_ge h2) hd

/-- The cutoff integrand of `probeRawIntegral` restricted to a `b`-shell `Q/2 < b ≤ Q`. -/
noncomputable def probeShellCutIntegrand (S : NewtonSample B N Ω)
    (X X' : ℝ → R3) (j : Fin N) (R Q c : ℝ) (ν : ℕ) (p : Ω × ℝ) : ℝ :=
  if Q / 2 < probeB R X' (fun u => S.U j u p.1) p.2 ∧
      probeB R X' (fun u => S.U j u p.1) p.2 ≤ Q then
    probeCutIntegrand S X X' j R c ν p else 0

lemma measurable_probeShellCutIntegrand (S : NewtonSample B N Ω)
    (X X' : ℝ → R3) (j : Fin N) (R Q c : ℝ) (ν : ℕ)
    (hX : Measurable X) (hX' : Measurable X') :
    Measurable (probeShellCutIntegrand S X X' j R Q c ν) := by
  unfold probeShellCutIntegrand
  have hB : Measurable (fun p : Ω × ℝ =>
      probeB R X' (fun u => S.U j u p.1) p.2) :=
    measurable_probeB_joint_swap S R X' hX' j
  have hset : MeasurableSet {p : Ω × ℝ |
      Q / 2 < probeB R X' (fun u => S.U j u p.1) p.2 ∧
        probeB R X' (fun u => S.U j u p.1) p.2 ≤ Q} :=
    (measurableSet_lt measurable_const hB).inter (measurableSet_le hB measurable_const)
  exact Measurable.ite hset (measurable_probeCutIntegrand S X X' j R c ν hX hX')
    measurable_const

lemma norm_probeShellCutIntegrand_le (S : NewtonSample B N Ω)
    (X X' : ℝ → R3) (j : Fin N) {R Q c : ℝ} (hR : 0 < R) (hc : 0 < c) (ν : ℕ)
    (p : Ω × ℝ) :
    ‖probeShellCutIntegrand S X X' j R Q c ν p‖ ≤ (c / R) ^ ν := by
  unfold probeShellCutIntegrand
  by_cases h : Q / 2 < probeB R X' (fun u => S.U j u p.1) p.2 ∧
      probeB R X' (fun u => S.U j u p.1) p.2 ≤ Q
  · rw [ite_eq_left h]
    exact norm_probeCutIntegrand_le S X X' j hR hc ν p
  · rw [ite_eq_right h, norm_zero]; positivity


/-- **Fubini for a bounded `b`-shell cutoff integrand.** -/

lemma probeShellCutIntegrand_nonneg (S : NewtonSample B N Ω)
    (X X' : ℝ → R3) (j : Fin N) (R Q c : ℝ) (ν : ℕ) (p : Ω × ℝ) :
    0 ≤ probeShellCutIntegrand S X X' j R Q c ν p := by
  unfold probeShellCutIntegrand
  by_cases h : Q / 2 < probeB R X' (fun u => S.U j u p.1) p.2 ∧
      probeB R X' (fun u => S.U j u p.1) p.2 ≤ Q
  · rw [ite_eq_left h]
    unfold probeCutIntegrand
    by_cases hc : probeD R X' (fun u => S.U j u p.1) p.2 / c ≤
        probeR X (fun u => S.Y j u p.1) p.2
    · rw [ite_eq_left hc]
      have hr : 0 ≤ probeR X (fun u => S.Y j u p.1) p.2 := probeR_nonneg _ _ _
      exact inv_nonneg.mpr (pow_nonneg hr ν)
    · rw [ite_eq_right hc]
  · rw [ite_eq_right h]

lemma integral_probeShellCutIntegrand_swap
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R Q c : ℝ) (ν : ℕ) {a b : ℝ}
    (_hab : a ≤ b) (hR : 0 < R) (hc : 0 < c)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    (∫ ω, ∫ t in Icc a b,
        probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂volume ∂S.P)
      = ∫ t in Icc a b, (∫ ω,
        probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂S.P) ∂volume := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX
  have hX'e : Measurable X'e := measurable_extendByZero hX'
  have hgmeas : Measurable (probeShellCutIntegrand S Xe X'e j R Q c ν) :=
    measurable_probeShellCutIntegrand S Xe X'e j R Q c ν hXe hX'e
  have hgbound : ∀ᵐ p ∂(S.P.prod volume),
      p.2 ∈ Icc a b →
        ‖probeShellCutIntegrand S Xe X'e j R Q c ν p‖ ≤ (c / R) ^ ν :=
    Filter.Eventually.of_forall fun p _ =>
      norm_probeShellCutIntegrand_le S Xe X'e j hR hc ν p
  have : IsFiniteMeasure S.P := ⟨by
    rw [S.hP.measure_univ]
    exact ENNReal.one_lt_top⟩
  have hIccfin : volume (Icc a b) < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hswap := integral_integral_swap_probe_of_bounded S.P (J' := Icc a b)
    measurableSet_Icc hIccfin (probeShellCutIntegrand S Xe X'e j R Q c ν) ((c / R) ^ ν)
    hgmeas hgbound
  have hpoint : ∀ t ∈ Icc a b, ∀ ω : Ω,
      probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) =
        probeShellCutIntegrand S X X' j R Q c ν (ω, t) := by
    intro t ht ω
    have hXeq : Xe t = X t := extendByZero_eq (X := X) ht
    have hX'eq : X'e t = X' t := extendByZero_eq (X := X') ht
    simp [probeShellCutIntegrand, probeCutIntegrand,
      probeB_congr_point hX'eq, probeD_congr_point hX'eq, probeR_congr_point hXeq]
  have hleft : (∫ ω, ∫ t in Icc a b,
        probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂volume ∂S.P)
      = ∫ ω, ∫ t in Icc a b,
        probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) ∂volume ∂S.P := by
    apply integral_congr_ae
    filter_upwards with ω
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact (hpoint t ht ω).symm
  have hright : (∫ t in Icc a b, (∫ ω,
        probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) ∂S.P) ∂volume)
      = ∫ t in Icc a b, (∫ ω,
        probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂S.P) ∂volume := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    apply integral_congr_ae
    filter_upwards with ω
    exact hpoint t ht ω
  calc (∫ ω, ∫ t in Icc a b,
        probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂volume ∂S.P)
      = ∫ ω, ∫ t in Icc a b,
        probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) ∂volume ∂S.P := hleft
    _ = ∫ t in Icc a b, (∫ ω,
        probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) ∂S.P) ∂volume := hswap
    _ = ∫ t in Icc a b, (∫ ω,
        probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂S.P) ∂volume := hright


/-- Measurability of `z ↦ probeB` at a fixed time. -/
lemma measurable_probeB_phase (X' : ℝ → R3) (R t : ℝ) :
    Measurable (fun z : PhasePoint => probeB R X' (fun _ => z.2) t) := by
  unfold probeB
  have hnorm : Measurable (fun z : PhasePoint => ‖X' t - z.2‖) :=
    (measurable_const.sub measurable_snd).norm
  have h1 : Measurable (fun _ : PhasePoint => (1 : ℝ)) := measurable_const
  have hsqrt : Measurable (fun _ : PhasePoint => Real.sqrt R) := measurable_const
  exact h1.min (hsqrt.max hnorm)

/-- The `b`-shell cutoff integrand as a function on phase space at a fixed time. -/
noncomputable def probeShellCutIntegrandPhase (X X' : ℝ → R3) (R Q c : ℝ) (ν : ℕ)
    (t : ℝ) (z : PhasePoint) : ℝ :=
  if Q / 2 < probeB R X' (fun _ => z.2) t ∧
      probeB R X' (fun _ => z.2) t ≤ Q then
    probeCutIntegrandPhase X X' R c ν t z else 0

lemma measurable_probeShellCutIntegrandPhase (X X' : ℝ → R3) (R Q c : ℝ) (ν : ℕ)
    (t : ℝ) :
    Measurable (probeShellCutIntegrandPhase X X' R Q c ν t) := by
  unfold probeShellCutIntegrandPhase
  have hB : Measurable (fun z : PhasePoint => probeB R X' (fun _ => z.2) t) :=
    measurable_probeB_phase X' R t
  have hset : MeasurableSet {z : PhasePoint |
      Q / 2 < probeB R X' (fun _ => z.2) t ∧
        probeB R X' (fun _ => z.2) t ≤ Q} :=
    (measurableSet_lt measurable_const hB).inter (measurableSet_le hB measurable_const)
  exact Measurable.ite hset
    (measurable_probeCutIntegrandPhase X X' R c ν t) measurable_const

/-- **Reduction of a one-time `b`-shell expectation to the phase-space density.** -/
lemma integral_probeShellCutIntegrand_eq_phaseDensity
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R Q c : ℝ) (ν : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T) :
    (∫ ω, probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂S.P)
      = ∫ z : PhasePoint,
          probeShellCutIntegrandPhase X X' R Q c ν t z ∂(phaseDensity (B.f t)) := by
  let F : PhasePoint → ℝ := probeShellCutIntegrandPhase X X' R Q c ν t
  have hF : AEStronglyMeasurable F (phaseDensity (B.f t)) :=
    (measurable_probeShellCutIntegrandPhase X X' R Q c ν t).aestronglyMeasurable
  have hfun : (∫ ω, probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂S.P)
      = ∫ ω, F (S.Y j t ω, S.U j t ω) ∂S.P := by
    apply integral_congr_ae
    filter_upwards with ω
    simp [F, probeShellCutIntegrand, probeShellCutIntegrandPhase, probeCutIntegrand,
      probeCutIntegrandPhase, probeR, probeD, probeB]
    rfl
  rw [hfun]
  exact integral_law_at_time S j ht F hF


end NewtonSample

end NewtonI
