import NewtonI.Probe.Measurable
 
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

/-- The cutoff integrand of `probeRawIntegral` over the domain `{d/c ≤ r}`, viewed as a
function of `(ω,t)`. -/
noncomputable def probeCutIntegrand (S : NewtonSample B N Ω)
    (X X' : ℝ → R3) (j : Fin N) (R c : ℝ) (ν : ℕ) (p : Ω × ℝ) : ℝ :=
  if probeD R X' (fun u => S.U j u p.1) p.2 / c ≤
      probeR X (fun u => S.Y j u p.1) p.2 then
    ((probeR X (fun u => S.Y j u p.1) p.2) ^ ν)⁻¹ else 0

lemma measurable_probeCutIntegrand (S : NewtonSample B N Ω)
    (X X' : ℝ → R3) (j : Fin N) (R c : ℝ) (ν : ℕ)
    (hX : Measurable X) (hX' : Measurable X') :
    Measurable (probeCutIntegrand S X X' j R c ν) := by
  unfold probeCutIntegrand
  have hR : Measurable (fun p : Ω × ℝ =>
      probeR X (fun u => S.Y j u p.1) p.2) :=
    pull_measurable_probeR_joint_swap S X hX j
  have hD : Measurable (fun p : Ω × ℝ =>
      probeD R X' (fun u => S.U j u p.1) p.2) :=
    pull_measurable_probeD_joint_swap S R X' hX' j
  have hcond : MeasurableSet {p : Ω × ℝ |
      probeD R X' (fun u => S.U j u p.1) p.2 / c ≤
        probeR X (fun u => S.Y j u p.1) p.2} :=
    measurableSet_le (hD.div_const c) hR
  exact Measurable.ite hcond ((hR.pow_const ν).inv) measurable_const

/-- Uniform bound for the cutoff integrand on `{d/c ≤ r}`: since `d ≥ R`, it is at most
`(c/R)^ν`. -/
lemma norm_probeCutIntegrand_le (S : NewtonSample B N Ω)
    (X X' : ℝ → R3) (j : Fin N) {R c : ℝ} (hR : 0 < R) (hc : 0 < c) (ν : ℕ)
    (p : Ω × ℝ) :
    ‖probeCutIntegrand S X X' j R c ν p‖ ≤ (c / R) ^ ν := by
  unfold probeCutIntegrand
  by_cases h : probeD R X' (fun u => S.U j u p.1) p.2 / c ≤
      probeR X (fun u => S.Y j u p.1) p.2
  · rw [ite_eq_left h]
    have hd : R ≤ probeD R X' (fun u => S.U j u p.1) p.2 :=
      le_probeD hR X' (fun u => S.U j u p.1) p.2
    have hr : R / c ≤ probeR X (fun u => S.Y j u p.1) p.2 := by
      have h1 : R / c ≤ probeD R X' (fun u => S.U j u p.1) p.2 / c := by
        gcongr
      exact h1.trans h
    have hrpos : 0 < probeR X (fun u => S.Y j u p.1) p.2 :=
      lt_of_lt_of_le (div_pos hR hc) hr
    have hnorm : ‖((probeR X (fun u => S.Y j u p.1) p.2) ^ ν)⁻¹‖ =
        ((probeR X (fun u => S.Y j u p.1) p.2) ^ ν)⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hnorm]
    have hpow : (R / c) ^ ν ≤ (probeR X (fun u => S.Y j u p.1) p.2) ^ ν :=
      pow_le_pow_left₀ (by positivity) hr ν
    refine (inv_anti₀ (by positivity) hpow).trans_eq ?_
    rw [← inv_pow, inv_div]
  · rw [ite_eq_right h, norm_zero]
    positivity

set_option maxHeartbeats 1200000 in
/-- **Fubini for the expected raw singular integral on the cutoff domain `{d/c ≤ r}`.** -/
lemma integral_probeRawIntegral_div_swap
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R c : ℝ) (ν : ℕ) {a b : ℝ}
    (_hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T) (hR : 0 < R) (hc : 0 < c)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    (∫ ω, probeRawIntegral X (fun t => S.Y j t ω)
        (Icc a b ∩ {t | probeD R X' (fun u => S.U j u ω) t / c ≤
          probeR X (fun t => S.Y j t ω) t}) ν ∂S.P)
      = ∫ t in Icc a b, (∫ ω,
          probeCutIntegrand S X X' j R c ν (ω, t) ∂S.P) ∂volume := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX
  have hX'e : Measurable X'e := measurable_extendByZero hX'
  have hgmeas : Measurable (probeCutIntegrand S Xe X'e j R c ν) :=
    measurable_probeCutIntegrand S Xe X'e j R c ν hXe hX'e
  have hgbound : ∀ᵐ p ∂(S.P.prod volume),
      p.2 ∈ Icc a b → ‖probeCutIntegrand S Xe X'e j R c ν p‖ ≤ (c / R) ^ ν :=
    Filter.Eventually.of_forall fun p _ => norm_probeCutIntegrand_le S Xe X'e j hR hc ν p
  have : IsFiniteMeasure S.P := ⟨by
    rw [S.hP.measure_univ]
    exact ENNReal.one_lt_top⟩
  have hIccfin : volume (Icc a b) < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hswap := integral_integral_swap_probe_of_bounded S.P (J' := Icc a b)
    measurableSet_Icc hIccfin (probeCutIntegrand S Xe X'e j R c ν) ((c / R) ^ ν)
    hgmeas hgbound
  -- identify the left side of the Fubini swap with the expectation
  have hleft : (∫ ω, probeRawIntegral X (fun t => S.Y j t ω)
        (Icc a b ∩ {t | probeD R X' (fun u => S.U j u ω) t / c ≤
          probeR X (fun t => S.Y j t ω) t}) ν ∂S.P)
      = ∫ ω, ∫ t in Icc a b,
          probeCutIntegrand S Xe X'e j R c ν (ω, t) ∂volume ∂S.P := by
    apply integral_congr_ae
    filter_upwards with ω
    set Y : ℝ → R3 := fun t => S.Y j t ω with hY
    set U : ℝ → R3 := fun t => S.U j t ω with hU
    have hYcont : ContinuousOn (fun t : ℝ => S.Y j t ω) (Icc a b) :=
      (S.continuousOn_Y j ω).mono hsub
    have hUcont : ContinuousOn (fun t : ℝ => S.U j t ω) (Icc a b) :=
      (S.continuousOn_U j ω).mono hsub
    let Ye : ℝ → R3 := (Icc a b).piecewise (fun t => S.Y j t ω) (fun _ => 0)
    let Ue : ℝ → R3 := (Icc a b).piecewise (fun t => S.U j t ω) (fun _ => 0)
    have hYe : Measurable Ye :=
      hYcont.measurable_piecewise continuousOn_const measurableSet_Icc
    have hUe : Measurable Ue :=
      hUcont.measurable_piecewise continuousOn_const measurableSet_Icc
    have hYe_eq : ∀ t ∈ Icc a b, Ye t = S.Y j t ω := by
      intro t ht; simp [Ye, ht]
    have hUe_eq : ∀ t ∈ Icc a b, Ue t = S.U j t ω := by
      intro t ht; simp [Ue, ht]
    have hRe : Measurable (fun t : ℝ => probeR Xe Ye t) := by
      unfold probeR
      exact (hXe.sub hYe).norm
    have hDe : Measurable (fun t : ℝ => probeD R X'e Ue t) := by
      have hnorm : Measurable (fun t : ℝ => ‖X'e t - Ue t‖) := (hX'e.sub hUe).norm
      have h1 : Measurable (fun _ : ℝ => (1 : ℝ)) := measurable_const
      have hsqrt : Measurable (fun _ : ℝ => Real.sqrt R) := measurable_const
      have hmin : Measurable (fun t : ℝ =>
          min (1 : ℝ) (max (Real.sqrt R) ‖X'e t - Ue t‖)) := h1.min (hsqrt.max hnorm)
      have h : Measurable (fun t : ℝ =>
          R / min (1 : ℝ) (max (Real.sqrt R) ‖X'e t - Ue t‖)) :=
        measurable_const.div hmin
      simpa [probeD, probeB] using h
    have hcondmeas : MeasurableSet {t : ℝ |
        probeD R X'e Ue t / c ≤ probeR Xe Ye t} :=
      measurableSet_le (hDe.div_const c) hRe
    have hcut : Icc a b ∩ {t | probeD R X' U t / c ≤ probeR X Y t}
        = Icc a b ∩ {t | probeD R X'e Ue t / c ≤ probeR Xe Ye t} := by
      ext t
      constructor
      · rintro ⟨ht, hc'⟩
        refine ⟨ht, ?_⟩
        have hXeq : Xe t = X t := extendByZero_eq (X := X) ht
        have hX'eq : X'e t = X' t := extendByZero_eq (X := X') ht
        have hUeq : Ue t = U t := by simpa [U] using hUe_eq t ht
        have hYeq : Ye t = Y t := by simpa [Y] using hYe_eq t ht
        simpa [probeD, probeB, probeR, hXeq, hX'eq, hUeq, hYeq] using hc'
      · rintro ⟨ht, hc'⟩
        refine ⟨ht, ?_⟩
        have hXeq : Xe t = X t := extendByZero_eq (X := X) ht
        have hX'eq : X'e t = X' t := extendByZero_eq (X := X') ht
        have hUeq : Ue t = U t := by simpa [U] using hUe_eq t ht
        have hYeq : Ye t = Y t := by simpa [Y] using hYe_eq t ht
        simpa [probeD, probeB, probeR, hXeq, hX'eq, hUeq, hYeq] using hc'
    calc probeRawIntegral X Y (Icc a b ∩ {t | probeD R X' U t / c ≤ probeR X Y t}) ν
        = ∫ t in Icc a b ∩ {t | probeD R X'e Ue t / c ≤ probeR Xe Ye t},
            (probeR X Y t ^ ν)⁻¹ := by
            simp only [probeRawIntegral]
            rw [hcut]
        _ = ∫ t in Icc a b,
            ({t : ℝ | probeD R X'e Ue t / c ≤ probeR Xe Ye t}.indicator
              (fun t => (probeR X Y t ^ ν)⁻¹) t) := by
            rw [← setIntegral_indicator hcondmeas]
        _ = ∫ t in Icc a b, probeCutIntegrand S Xe X'e j R c ν (ω, t) := by
            apply setIntegral_congr_fun measurableSet_Icc
            intro t ht
            by_cases hc' : probeD R X'e Ue t / c ≤ probeR Xe Ye t
            · have hXeq : Xe t = X t := extendByZero_eq (X := X) ht
              have hX'eq : X'e t = X' t := extendByZero_eq (X := X') ht
              have hUeq : Ue t = S.U j t ω := hUe_eq t ht
              have hYeq : Ye t = S.Y j t ω := hYe_eq t ht
              have hc'' : probeD R X'e (fun u => S.U j u ω) t / c ≤
                  probeR Xe (fun u => S.Y j u ω) t := by
                simpa [probeD, probeB, probeR, hX'eq, hUeq, hYeq] using hc'
              have hReq : probeR Xe (fun u => S.Y j u ω) t = probeR X Y t := by
                simp [probeR, hXeq, Y]
              have hc''' : probeD R X'e (fun u => S.U j u ω) t / c ≤
                  probeR X Y t := by simpa [hReq] using hc''
              have hind : t ∈ {t : ℝ | probeD R X'e Ue t / c ≤ probeR Xe Ye t} := hc'
              rw [Set.indicator_of_mem hind]
              simp only [probeCutIntegrand, hReq]
              rw [ite_eq_left hc''']
            · have hc'' : ¬ probeD R X'e (fun u => S.U j u ω) t / c ≤
                  probeR Xe (fun u => S.Y j u ω) t := by
                have hX'eq : X'e t = X' t := extendByZero_eq (X := X') ht
                have hUeq : Ue t = S.U j t ω := hUe_eq t ht
                have hYeq : Ye t = S.Y j t ω := hYe_eq t ht
                simpa [probeD, probeB, probeR, hX'eq, hUeq, hYeq] using hc'
              have hind : t ∉ {t : ℝ |
                  probeD R X'e Ue t / c ≤ probeR Xe Ye t} := hc'
              rw [Set.indicator_of_notMem hind]
              simp only [probeCutIntegrand, ite_eq_right hc'']
  rw [hleft, hswap]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  apply integral_congr_ae
  filter_upwards with ω
  by_cases hc' : probeD R X' (fun u => S.U j u ω) t / c ≤
      probeR X (fun t => S.Y j t ω) t
  · have hXeq : Xe t = X t := extendByZero_eq (X := X) ht
    have hX'eq : X'e t = X' t := extendByZero_eq (X := X') ht
    have hReq : probeR Xe (fun u => S.Y j u ω) t =
        probeR X (fun u => S.Y j u ω) t := by simp [probeR, hXeq]
    have hDeq : probeD R X'e (fun u => S.U j u ω) t =
        probeD R X' (fun u => S.U j u ω) t := by
      simp only [probeD]
      rw [probeB_congr_point hX'eq]
    simp [probeCutIntegrand, hc', hReq, hDeq]
  · have hXeq : Xe t = X t := extendByZero_eq (X := X) ht
    have hX'eq : X'e t = X' t := extendByZero_eq (X := X') ht
    have hReq : probeR Xe (fun u => S.Y j u ω) t =
        probeR X (fun u => S.Y j u ω) t := by simp [probeR, hXeq]
    have hDeq : probeD R X'e (fun u => S.U j u ω) t =
        probeD R X' (fun u => S.U j u ω) t := by
      simp only [probeD]
      rw [probeB_congr_point hX'eq]
    simp [probeCutIntegrand, hc', hReq, hDeq]


/-- The cutoff integrand of the truncated field integral, as a function of `(ω,t)`. -/
noncomputable def probeFieldCutIntegrand (S : NewtonSample B N Ω)
    (X X' : ℝ → R3) (j : Fin N) (R : ℝ) (p : Ω × ℝ) : R3 :=
  if probeD R X' (fun u => S.U j u p.1) p.2 ≤
      probeR X (fun u => S.Y j u p.1) p.2 then
    gravity (X p.2 - S.Y j p.2 p.1) else 0

lemma measurable_probeFieldCutIntegrand (S : NewtonSample B N Ω)
    (X X' : ℝ → R3) (j : Fin N) (R : ℝ)
    (hX : Measurable X) (hX' : Measurable X') :
    Measurable (probeFieldCutIntegrand S X X' j R) := by
  unfold probeFieldCutIntegrand
  have hR : Measurable (fun p : Ω × ℝ =>
      probeR X (fun u => S.Y j u p.1) p.2) :=
    pull_measurable_probeR_joint_swap S X hX j
  have hD : Measurable (fun p : Ω × ℝ =>
      probeD R X' (fun u => S.U j u p.1) p.2) :=
    pull_measurable_probeD_joint_swap S R X' hX' j
  have hcond : MeasurableSet {p : Ω × ℝ |
      probeD R X' (fun u => S.U j u p.1) p.2 ≤
        probeR X (fun u => S.Y j u p.1) p.2} :=
    measurableSet_le hD hR
  have hYmap : Measurable (fun p : Ω × ℝ => S.Y j p.2 p.1) :=
    (S.measurable_Y_joint j).comp measurable_swap
  have hXmap : Measurable (fun p : Ω × ℝ => X p.2) := hX.comp measurable_snd
  have hK : Measurable (fun p : Ω × ℝ =>
      gravity (X p.2 - S.Y j p.2 p.1)) :=
    measurable_gravity.comp (hXmap.sub hYmap)
  exact Measurable.ite hcond hK measurable_const

lemma norm_probeFieldCutIntegrand_le (S : NewtonSample B N Ω)
    (X X' : ℝ → R3) (j : Fin N) {R : ℝ} (hR : 0 < R) (p : Ω × ℝ) :
    ‖probeFieldCutIntegrand S X X' j R p‖ ≤ (R ^ 2)⁻¹ := by
  unfold probeFieldCutIntegrand
  by_cases h : probeD R X' (fun u => S.U j u p.1) p.2 ≤
      probeR X (fun u => S.Y j u p.1) p.2
  · rw [ite_eq_left h]
    rw [norm_gravity]
    have hd : R ≤ probeD R X' (fun u => S.U j u p.1) p.2 :=
      le_probeD hR X' (fun u => S.U j u p.1) p.2
    have hr : R ≤ probeR X (fun u => S.Y j u p.1) p.2 := hd.trans h
    have hpow : R ^ 2 ≤ (probeR X (fun u => S.Y j u p.1) p.2) ^ 2 :=
      pow_le_pow_left₀ hR.le hr 2
    exact inv_anti₀ (by positivity) hpow
  · rw [ite_eq_right h, norm_zero]
    positivity

/-- **Fubini for the expected truncated field integral.** -/
lemma integral_pullIntegral_swap
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R : ℝ) {a b : ℝ}
    (_hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T) (hR : 0 < R)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    (∫ ω, pullIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω)
        R (Icc a b) ∂S.P)
      = ∫ t in Icc a b, (∫ ω,
          probeFieldCutIntegrand S X X' j R (ω, t) ∂S.P) ∂volume := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX
  have hX'e : Measurable X'e := measurable_extendByZero hX'
  have hgmeas : Measurable (probeFieldCutIntegrand S Xe X'e j R) :=
    measurable_probeFieldCutIntegrand S Xe X'e j R hXe hX'e
  have hgbound : ∀ᵐ p ∂(S.P.prod volume),
      p.2 ∈ Icc a b → ‖probeFieldCutIntegrand S Xe X'e j R p‖ ≤ (R ^ 2)⁻¹ :=
    Filter.Eventually.of_forall fun p _ => norm_probeFieldCutIntegrand_le S Xe X'e j hR p
  have : IsFiniteMeasure S.P := ⟨by
    rw [S.hP.measure_univ]
    exact ENNReal.one_lt_top⟩
  have hIccfin : volume (Icc a b) < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hswap := integral_integral_swap_probe_of_bounded S.P (J' := Icc a b)
    measurableSet_Icc hIccfin (probeFieldCutIntegrand S Xe X'e j R) ((R ^ 2)⁻¹)
    hgmeas hgbound
  have hleft : (∫ ω, pullIntegral X X' (fun t => S.Y j t ω)
        (fun t => S.U j t ω) R (Icc a b) ∂S.P)
      = ∫ ω, ∫ t in Icc a b,
          probeFieldCutIntegrand S Xe X'e j R (ω, t) ∂volume ∂S.P := by
    apply integral_congr_ae
    filter_upwards with ω
    set Y : ℝ → R3 := fun t => S.Y j t ω with hY
    set U : ℝ → R3 := fun t => S.U j t ω with hU
    have hYcont : ContinuousOn (fun t : ℝ => S.Y j t ω) (Icc a b) :=
      (S.continuousOn_Y j ω).mono hsub
    have hUcont : ContinuousOn (fun t : ℝ => S.U j t ω) (Icc a b) :=
      (S.continuousOn_U j ω).mono hsub
    let Ye : ℝ → R3 := (Icc a b).piecewise (fun t => S.Y j t ω) (fun _ => 0)
    let Ue : ℝ → R3 := (Icc a b).piecewise (fun t => S.U j t ω) (fun _ => 0)
    have hYe : Measurable Ye :=
      hYcont.measurable_piecewise continuousOn_const measurableSet_Icc
    have hUe : Measurable Ue :=
      hUcont.measurable_piecewise continuousOn_const measurableSet_Icc
    have hYe_eq : ∀ t ∈ Icc a b, Ye t = S.Y j t ω := by
      intro t ht; simp [Ye, ht]
    have hUe_eq : ∀ t ∈ Icc a b, Ue t = S.U j t ω := by
      intro t ht; simp [Ue, ht]
    have hRe : Measurable (fun t : ℝ => probeR Xe Ye t) := by
      unfold probeR
      exact (hXe.sub hYe).norm
    have hDe : Measurable (fun t : ℝ => probeD R X'e Ue t) := by
      have hnorm : Measurable (fun t : ℝ => ‖X'e t - Ue t‖) := (hX'e.sub hUe).norm
      have h1 : Measurable (fun _ : ℝ => (1 : ℝ)) := measurable_const
      have hsqrt : Measurable (fun _ : ℝ => Real.sqrt R) := measurable_const
      have hmin : Measurable (fun t : ℝ =>
          min (1 : ℝ) (max (Real.sqrt R) ‖X'e t - Ue t‖)) := h1.min (hsqrt.max hnorm)
      have h : Measurable (fun t : ℝ =>
          R / min (1 : ℝ) (max (Real.sqrt R) ‖X'e t - Ue t‖)) :=
        measurable_const.div hmin
      simpa [probeD, probeB] using h
    have hcondmeas : MeasurableSet {t : ℝ |
        probeD R X'e Ue t ≤ probeR Xe Ye t} :=
      measurableSet_le hDe hRe
    have hcut : Icc a b ∩ {t | probeD R X' U t ≤ probeR X Y t}
        = Icc a b ∩ {t | probeD R X'e Ue t ≤ probeR Xe Ye t} := by
      ext t
      constructor
      · rintro ⟨ht, hc'⟩
        refine ⟨ht, ?_⟩
        have hXeq : Xe t = X t := extendByZero_eq (X := X) ht
        have hX'eq : X'e t = X' t := extendByZero_eq (X := X') ht
        have hUeq : Ue t = U t := by simpa [U] using hUe_eq t ht
        have hYeq : Ye t = Y t := by simpa [Y] using hYe_eq t ht
        simpa [probeD, probeB, probeR, hXeq, hX'eq, hUeq, hYeq] using hc'
      · rintro ⟨ht, hc'⟩
        refine ⟨ht, ?_⟩
        have hXeq : Xe t = X t := extendByZero_eq (X := X) ht
        have hX'eq : X'e t = X' t := extendByZero_eq (X := X') ht
        have hUeq : Ue t = U t := by simpa [U] using hUe_eq t ht
        have hYeq : Ye t = Y t := by simpa [Y] using hYe_eq t ht
        simpa [probeD, probeB, probeR, hXeq, hX'eq, hUeq, hYeq] using hc'
    calc pullIntegral X X' Y U R (Icc a b)
        = ∫ t in Icc a b ∩ {t | probeD R X'e Ue t ≤ probeR Xe Ye t},
            gravity (X t - Y t) := by
            simp only [pullIntegral]
            rw [hcut]
        _ = ∫ t in Icc a b,
            ({t : ℝ | probeD R X'e Ue t ≤ probeR Xe Ye t}.indicator
              (fun t => gravity (X t - Y t)) t) := by
            rw [← setIntegral_indicator hcondmeas]
        _ = ∫ t in Icc a b, probeFieldCutIntegrand S Xe X'e j R (ω, t) := by
            apply setIntegral_congr_fun measurableSet_Icc
            intro t ht
            by_cases hc' : probeD R X'e Ue t ≤ probeR Xe Ye t
            · have hXeq : Xe t = X t := extendByZero_eq (X := X) ht
              have hX'eq : X'e t = X' t := extendByZero_eq (X := X') ht
              have hUeq : Ue t = S.U j t ω := hUe_eq t ht
              have hYeq : Ye t = S.Y j t ω := hYe_eq t ht
              have hc'' : probeD R X'e (fun u => S.U j u ω) t ≤
                  probeR Xe (fun u => S.Y j u ω) t := by
                simpa [probeD, probeB, probeR, hX'eq, hUeq, hYeq] using hc'
              have hKeq : gravity (X t - S.Y j t ω) =
                  gravity (Xe t - S.Y j t ω) := by rw [hXeq]
              have hind : t ∈ {t : ℝ | probeD R X'e Ue t ≤ probeR Xe Ye t} := hc'
              rw [Set.indicator_of_mem hind]
              simp only [probeFieldCutIntegrand]
              rw [ite_eq_left hc'', hKeq]
            · have hc'' : ¬ probeD R X'e (fun u => S.U j u ω) t ≤
                  probeR Xe (fun u => S.Y j u ω) t := by
                have hX'eq : X'e t = X' t := extendByZero_eq (X := X') ht
                have hUeq : Ue t = S.U j t ω := hUe_eq t ht
                have hYeq : Ye t = S.Y j t ω := hYe_eq t ht
                simpa [probeD, probeB, probeR, hX'eq, hUeq, hYeq] using hc'
              have hind : t ∉ {t : ℝ |
                  probeD R X'e Ue t ≤ probeR Xe Ye t} := hc'
              rw [Set.indicator_of_notMem hind]
              simp only [probeFieldCutIntegrand, ite_eq_right hc'']
  rw [hleft, hswap]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  apply integral_congr_ae
  filter_upwards with ω
  by_cases hc' : probeD R X' (fun u => S.U j u ω) t ≤
      probeR X (fun t => S.Y j t ω) t
  · have hXeq : Xe t = X t := extendByZero_eq (X := X) ht
    have hX'eq : X'e t = X' t := extendByZero_eq (X := X') ht
    have hReq : probeR Xe (fun u => S.Y j u ω) t =
        probeR X (fun u => S.Y j u ω) t := by simp [probeR, hXeq]
    have hDeq : probeD R X'e (fun u => S.U j u ω) t =
        probeD R X' (fun u => S.U j u ω) t := by
      simp only [probeD]
      rw [probeB_congr_point hX'eq]
    have hcond : probeD R X'e (fun u => S.U j u ω) t ≤
        probeR Xe (fun u => S.Y j u ω) t := by simpa [hReq, hDeq] using hc'
    simp [probeFieldCutIntegrand, hReq, hDeq, hXeq]
  · have hXeq : Xe t = X t := extendByZero_eq (X := X) ht
    have hX'eq : X'e t = X' t := extendByZero_eq (X := X') ht
    have hReq : probeR Xe (fun u => S.Y j u ω) t =
        probeR X (fun u => S.Y j u ω) t := by simp [probeR, hXeq]
    have hDeq : probeD R X'e (fun u => S.U j u ω) t =
        probeD R X' (fun u => S.U j u ω) t := by
      simp only [probeD]
      rw [probeB_congr_point hX'eq]
    have hcond : ¬ probeD R X'e (fun u => S.U j u ω) t ≤
        probeR Xe (fun u => S.Y j u ω) t := by simpa [hReq, hDeq] using hc'
    simp [probeFieldCutIntegrand, hReq, hDeq, hXeq]


end NewtonSample

end NewtonI
