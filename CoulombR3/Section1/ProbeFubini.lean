import CoulombR3.Section1.ProbeMeasurable
import CoulombR3.Section1.RadialIntegral

open scoped BigOperators Classical ENNReal
open MeasureTheory Set
open CoulombR3.Section1

namespace CoulombR3
namespace Section1

universe u

/-! ### Generic Fubini/Tonelli helpers for time integrals -/

/-- **Bochner Fubini for a time integral over a measurable set.** -/
lemma integral_integral_swap_probe
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    {J' : Set ℝ} (hJ : MeasurableSet J')
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g : Ω × ℝ → E)
    (hg : Integrable (fun p : Ω × ℝ => if p.2 ∈ J' then g p else 0) (P.prod volume)) :
    (∫ ω, ∫ t in J', g (ω, t) ∂volume ∂P)
      = ∫ t in J', (∫ ω, g (ω, t) ∂P) ∂volume := by
  classical
  let G : Ω × ℝ → E := fun p => if p.2 ∈ J' then g p else 0
  have hG : Integrable G (P.prod volume) := hg
  have hL : (∫ ω, ∫ t in J', g (ω, t) ∂volume ∂P) = ∫ z, G z ∂(P.prod volume) := by
    rw [integral_prod G hG]
    apply integral_congr_ae
    filter_upwards with ω
    have hsec : (fun t => G (ω, t)) = J'.indicator (fun t => g (ω, t)) := by
      funext t
      simp [G, Set.indicator]
    rw [hsec, integral_indicator hJ]
  have hR : (∫ z, G z ∂(P.prod volume))
      = ∫ t in J', (∫ ω, g (ω, t) ∂P) ∂volume := by
    calc ∫ z, G z ∂(P.prod volume) = ∫ ω, ∫ t, G (ω, t) ∂volume ∂P :=
          integral_prod G hG
      _ = ∫ t, ∫ ω, G (ω, t) ∂P ∂volume := integral_integral_swap hG
      _ = ∫ t, J'.indicator (fun t => ∫ ω, g (ω, t) ∂P) t ∂volume := by
            apply integral_congr_ae
            filter_upwards with t
            by_cases ht : t ∈ J'
            · have hsec : ∀ ω, G (ω, t) = g (ω, t) := fun ω => by simp [G, ht]
              simp [G, ht]
            · simp [G, ht]
      _ = ∫ t in J', (∫ ω, g (ω, t) ∂P) ∂volume := integral_indicator hJ
  calc (∫ ω, ∫ t in J', g (ω, t) ∂volume ∂P)
      = ∫ z, G z ∂(P.prod volume) := hL
    _ = ∫ t in J', (∫ ω, g (ω, t) ∂P) ∂volume := hR

/-- **Tonelli/Fubini for nonnegative functions with values in `ENNReal`.** -/
lemma lintegral_lintegral_swap_probe
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    {J' : Set ℝ} (hJ : MeasurableSet J')
    (g : Ω × ℝ → ENNReal)
    (hg : AEMeasurable (fun p : Ω × ℝ => if p.2 ∈ J' then g p else 0) (P.prod volume)) :
    (∫⁻ ω, ∫⁻ t in J', g (ω, t) ∂volume ∂P)
      = ∫⁻ t in J', (∫⁻ ω, g (ω, t) ∂P) ∂volume := by
  classical
  let G : Ω × ℝ → ENNReal := fun p => if p.2 ∈ J' then g p else 0
  have hG : AEMeasurable G (P.prod volume) := hg
  have hL : (∫⁻ ω, ∫⁻ t in J', g (ω, t) ∂volume ∂P) = ∫⁻ z, G z ∂(P.prod volume) := by
    rw [lintegral_prod G hG]
    apply lintegral_congr_ae
    filter_upwards with ω
    have hsec : (fun t => G (ω, t)) = J'.indicator (fun t => g (ω, t)) := by
      funext t
      simp [G, Set.indicator]
    rw [hsec, lintegral_indicator hJ]
  have hR : (∫⁻ z, G z ∂(P.prod volume))
      = ∫⁻ t in J', (∫⁻ ω, g (ω, t) ∂P) ∂volume := by
    calc ∫⁻ z, G z ∂(P.prod volume) = ∫⁻ ω, ∫⁻ t, G (ω, t) ∂volume ∂P :=
          lintegral_prod G hG
      _ = ∫⁻ t, ∫⁻ ω, G (ω, t) ∂P ∂volume := lintegral_lintegral_swap hG
      _ = ∫⁻ t, J'.indicator (fun t => ∫⁻ ω, g (ω, t) ∂P) t ∂volume := by
            apply lintegral_congr_ae
            filter_upwards with t
            by_cases ht : t ∈ J'
            · have hsec : ∀ ω, G (ω, t) = g (ω, t) := fun ω => by simp [G, ht]
              simp [G, ht]
            · simp [G, ht]
      _ = ∫⁻ t in J', (∫⁻ ω, g (ω, t) ∂P) ∂volume := lintegral_indicator hJ _
  calc (∫⁻ ω, ∫⁻ t in J', g (ω, t) ∂volume ∂P)
      = ∫⁻ z, G z ∂(P.prod volume) := hL
    _ = ∫⁻ t in J', (∫⁻ ω, g (ω, t) ∂P) ∂volume := hR

/-- Integrability of a jointly measurable function that is bounded on a measurable time set
and supported on it. -/
lemma integrable_prod_ite_of_bounded
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {J' : Set ℝ} (hJ : MeasurableSet J') (hJfin : volume J' < ⊤)
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (g : Ω × ℝ → E) (C : ℝ)
    (hg_meas : Measurable g)
    (hg_bound : ∀ᵐ p ∂(P.prod volume), p.2 ∈ J' → ‖g p‖ ≤ C) :
    Integrable (fun p : Ω × ℝ => if p.2 ∈ J' then g p else 0) (P.prod volume) := by
  classical
  let G : Ω × ℝ → E := fun p => if p.2 ∈ J' then g p else 0
  have hset : MeasurableSet (univ ×ˢ J' : Set (Ω × ℝ)) := MeasurableSet.univ.prod hJ
  have hGmeas : Measurable G := by
    have hGeq : G = (univ ×ˢ J').indicator g := by
      funext p
      by_cases hp : p ∈ univ ×ˢ J'
      · have hp2 : p.2 ∈ J' := hp.2
        simp [G, Set.indicator, hp, hp2]
      · have hp' : p.2 ∉ J' := by
          intro h
          exact hp ⟨trivial, h⟩
        simp [G, Set.indicator, hp, hp']
    rw [hGeq]
    exact hg_meas.indicator hset
  have hfin : (P.prod volume) (univ ×ˢ J') < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top P univ) hJfin
  have hIntOn : IntegrableOn G (univ ×ˢ J') (P.prod volume) := by
    refine IntegrableOn.of_bound hfin
      (hGmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) C ?_
    filter_upwards [ae_restrict_of_ae hg_bound, ae_restrict_mem hset] with p hb hp
    have hpJ : p.2 ∈ J' := hp.2
    simpa [G, hpJ] using hb hpJ
  have hsupp : Function.support G ⊆ univ ×ˢ J' := by
    intro p hp
    by_contra h
    have hpJ : p.2 ∉ J' := by
      intro h2
      exact h ⟨trivial, h2⟩
    have hzero : G p = 0 := by simp [G, hpJ]
    exact hp hzero
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hIntOn

/-- **Bochner Fubini for a bounded jointly measurable integrand.** -/
lemma integral_integral_swap_probe_of_bounded
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {J' : Set ℝ} (hJ : MeasurableSet J') (hJfin : volume J' < ⊤)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (g : Ω × ℝ → E) (C : ℝ)
    (hg_meas : Measurable g)
    (hg_bound : ∀ᵐ p ∂(P.prod volume), p.2 ∈ J' → ‖g p‖ ≤ C) :
    (∫ ω, ∫ t in J', g (ω, t) ∂volume ∂P)
      = ∫ t in J', (∫ ω, g (ω, t) ∂P) ∂volume := by
  exact integral_integral_swap_probe P hJ g
    (integrable_prod_ite_of_bounded P hJ hJfin g C hg_meas hg_bound)


/-! ### Concrete probe integrands -/

namespace CharacteristicSample

variable {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The cutoff integrand of `probeRawIntegral` over the domain `{d/c ≤ r}`, viewed as a
function of `(ω,t)`. -/
noncomputable def probeCutIntegrand (S : CharacteristicSample B N Ω)
    (X X' : ℝ → R3) (j : Fin N) (R c : ℝ) (ν : ℕ) (p : Ω × ℝ) : ℝ :=
  if probeD R X' (fun u => S.U j u p.1) p.2 / c ≤
      probeR X (fun u => S.Y j u p.1) p.2 then
    ((probeR X (fun u => S.Y j u p.1) p.2) ^ ν)⁻¹ else 0

lemma measurable_probeCutIntegrand (S : CharacteristicSample B N Ω)
    (X X' : ℝ → R3) (j : Fin N) (R c : ℝ) (ν : ℕ)
    (hX : Measurable X) (hX' : Measurable X') :
    Measurable (probeCutIntegrand S X X' j R c ν) := by
  unfold probeCutIntegrand
  have hR : Measurable (fun p : Ω × ℝ =>
      probeR X (fun u => S.Y j u p.1) p.2) :=
    measurable_probeR_joint_swap S X hX j
  have hD : Measurable (fun p : Ω × ℝ =>
      probeD R X' (fun u => S.U j u p.1) p.2) :=
    measurable_probeD_joint_swap S R X' hX' j
  have hcond : MeasurableSet {p : Ω × ℝ |
      probeD R X' (fun u => S.U j u p.1) p.2 / c ≤
        probeR X (fun u => S.Y j u p.1) p.2} :=
    measurableSet_le (hD.div_const c) hR
  exact Measurable.ite hcond ((hR.pow_const ν).inv) measurable_const

/-- Uniform bound for the cutoff integrand on `{d/c ≤ r}`: since `d ≥ R`, it is at most
`(c/R)^ν`. -/
lemma norm_probeCutIntegrand_le (S : CharacteristicSample B N Ω)
    (X X' : ℝ → R3) (j : Fin N) {R c : ℝ} (hR : 0 < R) (hc : 0 < c) (ν : ℕ)
    (p : Ω × ℝ) :
    ‖probeCutIntegrand S X X' j R c ν p‖ ≤ (c / R) ^ ν := by
  unfold probeCutIntegrand
  by_cases h : probeD R X' (fun u => S.U j u p.1) p.2 / c ≤
      probeR X (fun u => S.Y j u p.1) p.2
  · rw [if_pos h]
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
  · rw [if_neg h, norm_zero]
    positivity

set_option maxHeartbeats 1200000 in
/-- **Fubini for the expected raw singular integral on the cutoff domain `{d/c ≤ r}`.** -/
lemma integral_probeRawIntegral_div_swap
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R c : ℝ) (ν : ℕ) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T) (hR : 0 < R) (hc : 0 < c)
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
              rw [if_pos hc''']
            · have hc'' : ¬ probeD R X'e (fun u => S.U j u ω) t / c ≤
                  probeR Xe (fun u => S.Y j u ω) t := by
                have hX'eq : X'e t = X' t := extendByZero_eq (X := X') ht
                have hUeq : Ue t = S.U j t ω := hUe_eq t ht
                have hYeq : Ye t = S.Y j t ω := hYe_eq t ht
                simpa [probeD, probeB, probeR, hX'eq, hUeq, hYeq] using hc'
              have hind : t ∉ {t : ℝ |
                  probeD R X'e Ue t / c ≤ probeR Xe Ye t} := hc'
              rw [Set.indicator_of_notMem hind]
              simp only [probeCutIntegrand, if_neg hc'']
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
noncomputable def probeFieldCutIntegrand (S : CharacteristicSample B N Ω)
    (X X' : ℝ → R3) (j : Fin N) (R : ℝ) (p : Ω × ℝ) : R3 :=
  if probeD R X' (fun u => S.U j u p.1) p.2 ≤
      probeR X (fun u => S.Y j u p.1) p.2 then
    coulombK (X p.2 - S.Y j p.2 p.1) else 0

lemma measurable_probeFieldCutIntegrand (S : CharacteristicSample B N Ω)
    (X X' : ℝ → R3) (j : Fin N) (R : ℝ)
    (hX : Measurable X) (hX' : Measurable X') :
    Measurable (probeFieldCutIntegrand S X X' j R) := by
  unfold probeFieldCutIntegrand
  have hR : Measurable (fun p : Ω × ℝ =>
      probeR X (fun u => S.Y j u p.1) p.2) :=
    measurable_probeR_joint_swap S X hX j
  have hD : Measurable (fun p : Ω × ℝ =>
      probeD R X' (fun u => S.U j u p.1) p.2) :=
    measurable_probeD_joint_swap S R X' hX' j
  have hcond : MeasurableSet {p : Ω × ℝ |
      probeD R X' (fun u => S.U j u p.1) p.2 ≤
        probeR X (fun u => S.Y j u p.1) p.2} :=
    measurableSet_le hD hR
  have hYmap : Measurable (fun p : Ω × ℝ => S.Y j p.2 p.1) :=
    (S.measurable_Y_joint j).comp measurable_swap
  have hXmap : Measurable (fun p : Ω × ℝ => X p.2) := hX.comp measurable_snd
  have hK : Measurable (fun p : Ω × ℝ =>
      coulombK (X p.2 - S.Y j p.2 p.1)) :=
    measurable_coulombK.comp (hXmap.sub hYmap)
  exact Measurable.ite hcond hK measurable_const

lemma norm_probeFieldCutIntegrand_le (S : CharacteristicSample B N Ω)
    (X X' : ℝ → R3) (j : Fin N) {R : ℝ} (hR : 0 < R) (p : Ω × ℝ) :
    ‖probeFieldCutIntegrand S X X' j R p‖ ≤ (R ^ 2)⁻¹ := by
  unfold probeFieldCutIntegrand
  by_cases h : probeD R X' (fun u => S.U j u p.1) p.2 ≤
      probeR X (fun u => S.Y j u p.1) p.2
  · rw [if_pos h]
    rw [norm_coulombK]
    have hd : R ≤ probeD R X' (fun u => S.U j u p.1) p.2 :=
      le_probeD hR X' (fun u => S.U j u p.1) p.2
    have hr : R ≤ probeR X (fun u => S.Y j u p.1) p.2 := hd.trans h
    have hpow : R ^ 2 ≤ (probeR X (fun u => S.Y j u p.1) p.2) ^ 2 :=
      pow_le_pow_left₀ hR.le hr 2
    exact inv_anti₀ (by positivity) hpow
  · rw [if_neg h, norm_zero]
    positivity

/-- **Fubini for the expected truncated field integral.** -/
lemma integral_probeFieldIntegral_swap
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R : ℝ) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T) (hR : 0 < R)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    (∫ ω, probeFieldIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω)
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
  have hleft : (∫ ω, probeFieldIntegral X X' (fun t => S.Y j t ω)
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
    calc probeFieldIntegral X X' Y U R (Icc a b)
        = ∫ t in Icc a b ∩ {t | probeD R X'e Ue t ≤ probeR Xe Ye t},
            coulombK (X t - Y t) := by
            simp only [probeFieldIntegral]
            rw [hcut]
        _ = ∫ t in Icc a b,
            ({t : ℝ | probeD R X'e Ue t ≤ probeR Xe Ye t}.indicator
              (fun t => coulombK (X t - Y t)) t) := by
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
              have hKeq : coulombK (X t - S.Y j t ω) =
                  coulombK (Xe t - S.Y j t ω) := by rw [hXeq]
              have hind : t ∈ {t : ℝ | probeD R X'e Ue t ≤ probeR Xe Ye t} := hc'
              rw [Set.indicator_of_mem hind]
              simp only [probeFieldCutIntegrand]
              rw [if_pos hc'', hKeq]
            · have hc'' : ¬ probeD R X'e (fun u => S.U j u ω) t ≤
                  probeR Xe (fun u => S.Y j u ω) t := by
                have hX'eq : X'e t = X' t := extendByZero_eq (X := X') ht
                have hUeq : Ue t = S.U j t ω := hUe_eq t ht
                have hYeq : Ye t = S.Y j t ω := hYe_eq t ht
                simpa [probeD, probeB, probeR, hX'eq, hUeq, hYeq] using hc'
              have hind : t ∉ {t : ℝ |
                  probeD R X'e Ue t ≤ probeR Xe Ye t} := hc'
              rw [Set.indicator_of_notMem hind]
              simp only [probeFieldCutIntegrand, if_neg hc'']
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
    simp [probeFieldCutIntegrand, hcond, hReq, hDeq, hXeq]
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
    simp [probeFieldCutIntegrand, hcond, hReq, hDeq, hXeq]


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
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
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
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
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
    coulombK (X t - z.1) else 0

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
  have hK : Measurable (fun z : PhasePoint => coulombK (X t - z.1)) :=
    measurable_coulombK.comp (measurable_const.sub measurable_fst)
  exact Measurable.ite (measurableSet_le hD hR) hK measurable_const

/-- **Reduction of a one-time field-integral expectation to the phase-space density.** -/
lemma integral_probeFieldCutIntegrand_eq_phaseDensity
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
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
lemma integral_probeFieldIntegral_swap_phase
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R : ℝ) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T) (hR : 0 < R)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    (∫ ω, probeFieldIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω)
        R (Icc a b) ∂S.P)
      = ∫ t in Icc a b, (∫ z : PhasePoint,
          probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t))) ∂volume := by
  rw [integral_probeFieldIntegral_swap S X X' j R hab hsub hR hX hX']
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  exact integral_probeFieldCutIntegrand_eq_phaseDensity S X X' j R (hsub ht)


/-- **Change of variables to the phase-space density at a fixed time.** -/
lemma integral_law_at_time
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (j : Fin N) {t : ℝ}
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


lemma measurable_probeB_joint_swap (S : CharacteristicSample B N Ω) (R : ℝ)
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
  push_neg at hd
  have hle : Real.sqrt R ≤ ‖X' t - U t‖ := le_trans hQlow hd.le
  have hmax : max (Real.sqrt R) ‖X' t - U t‖ = ‖X' t - U t‖ := max_eq_right hle
  rw [hmax] at h
  rcases min_le_iff.mp h with h1 | h2
  · linarith
  · exact (not_lt_of_ge h2) hd

/-- The cutoff integrand of `probeRawIntegral` restricted to a `b`-shell `Q/2 < b ≤ Q`. -/
noncomputable def probeShellCutIntegrand (S : CharacteristicSample B N Ω)
    (X X' : ℝ → R3) (j : Fin N) (R Q c : ℝ) (ν : ℕ) (p : Ω × ℝ) : ℝ :=
  if Q / 2 < probeB R X' (fun u => S.U j u p.1) p.2 ∧
      probeB R X' (fun u => S.U j u p.1) p.2 ≤ Q then
    probeCutIntegrand S X X' j R c ν p else 0

lemma measurable_probeShellCutIntegrand (S : CharacteristicSample B N Ω)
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

lemma norm_probeShellCutIntegrand_le (S : CharacteristicSample B N Ω)
    (X X' : ℝ → R3) (j : Fin N) {R Q c : ℝ} (hR : 0 < R) (hc : 0 < c) (ν : ℕ)
    (p : Ω × ℝ) :
    ‖probeShellCutIntegrand S X X' j R Q c ν p‖ ≤ (c / R) ^ ν := by
  unfold probeShellCutIntegrand
  by_cases h : Q / 2 < probeB R X' (fun u => S.U j u p.1) p.2 ∧
      probeB R X' (fun u => S.U j u p.1) p.2 ≤ Q
  · rw [if_pos h]
    exact norm_probeCutIntegrand_le S X X' j hR hc ν p
  · rw [if_neg h, norm_zero]; positivity


/-- **Fubini for a bounded `b`-shell cutoff integrand.** -/

lemma probeShellCutIntegrand_nonneg (S : CharacteristicSample B N Ω)
    (X X' : ℝ → R3) (j : Fin N) (R Q c : ℝ) (ν : ℕ) (p : Ω × ℝ) :
    0 ≤ probeShellCutIntegrand S X X' j R Q c ν p := by
  unfold probeShellCutIntegrand
  by_cases h : Q / 2 < probeB R X' (fun u => S.U j u p.1) p.2 ∧
      probeB R X' (fun u => S.U j u p.1) p.2 ≤ Q
  · rw [if_pos h]
    unfold probeCutIntegrand
    by_cases hc : probeD R X' (fun u => S.U j u p.1) p.2 / c ≤
        probeR X (fun u => S.Y j u p.1) p.2
    · rw [if_pos hc]
      have hr : 0 ≤ probeR X (fun u => S.Y j u p.1) p.2 := probeR_nonneg _ _ _
      exact inv_nonneg.mpr (pow_nonneg hr ν)
    · rw [if_neg hc]
  · rw [if_neg h]

lemma integral_probeShellCutIntegrand_swap
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R Q c : ℝ) (ν : ℕ) {a b : ℝ}
    (hab : a ≤ b) (hR : 0 < R) (hc : 0 < c)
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
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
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


end CharacteristicSample

/-- **Bound on a nonnegative phase-space expectation by the Lebesgue integral.**
This is the usable form of `phaseDensity_apply_le` for arbitrary nonnegative observables. -/
lemma integral_phaseDensity_le (B : VlasovBackground) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T)
    {g : PhasePoint → ℝ} (hg_nonneg : ∀ z, 0 ≤ g z) (hg_int : Integrable g volume) :
    (∫ z, g z ∂(phaseDensity (B.f t))) ≤ B.Cf * ∫ z, g z ∂volume := by
  unfold phaseDensity
  have hmeas : Measurable (fun z : PhasePoint => ENNReal.ofReal (B.f t z)) :=
    (B.hf_meas t).ennreal_ofReal
  have htop : ∀ᵐ z ∂volume, ENNReal.ofReal (B.f t z) < ⊤ :=
    Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas htop g]
  have heq : (fun z : PhasePoint => (ENNReal.ofReal (B.f t z)).toReal • g z) =
      fun z => B.f t z * g z := by
    funext z
    rw [smul_eq_mul, ENNReal.toReal_ofReal (B.hf_nonneg t ht z)]
  rw [heq]
  calc ∫ z, B.f t z * g z ∂volume ≤ ∫ z, B.Cf * g z ∂volume := by
        refine integral_mono_of_nonneg ?_ (hg_int.const_mul B.Cf) ?_
        · filter_upwards with z
          exact mul_nonneg (B.hf_nonneg t ht z) (hg_nonneg z)
        · filter_upwards with z
          exact mul_le_mul_of_nonneg_right (B.hf_bound t ht z) (hg_nonneg z)
    _ = B.Cf * ∫ z, g z ∂volume := by rw [integral_const_mul]



/-- The phase-space density is supported in the compact set `‖y‖ + ‖v‖ ≤ C0`. -/
lemma phaseDensity_support_ae (B : VlasovBackground) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T) :
    ∀ᵐ z ∂(phaseDensity (B.f t)), ‖z.1‖ + ‖z.2‖ ≤ B.C0 := by
  have hmeas : MeasurableSet {z : PhasePoint | ‖z.1‖ + ‖z.2‖ ≤ B.C0} :=
    measurableSet_le (measurable_fst.norm.add measurable_snd.norm) measurable_const
  have hzero : phaseDensity (B.f t) {z : PhasePoint | ‖z.1‖ + ‖z.2‖ ≤ B.C0}ᶜ = 0 := by
    rw [phaseDensity, withDensity_apply _ hmeas.compl]
    refine setLIntegral_eq_zero hmeas.compl (fun z hz => ?_)
    have hnot : ¬ ‖z.1‖ + ‖z.2‖ ≤ B.C0 := by simpa using hz
    have hf0 : B.f t z = 0 := by
      by_contra h
      exact hnot (B.hf_support t ht z h)
    simp [hf0]
  rw [ae_iff]
  simpa [Set.compl_setOf, not_le] using hzero

lemma setIntegral_phase_inv_norm_cube_prod (x : R3) {A B : Set R3} :
    (∫ z in A ×ˢ B, (‖x - z.1‖ ^ 3)⁻¹ ∂volume)
      = (∫ y in A, (‖x - y‖ ^ 3)⁻¹ ∂volume) * volume.real B := by
  rw [Measure.volume_eq_prod]
  have h := setIntegral_prod_mul (μ := (volume : Measure R3)) (ν := (volume : Measure R3))
    (fun y : R3 => (‖x - y‖ ^ 3)⁻¹) (fun _ : R3 => (1 : ℝ)) A B
  simpa using h

/-- The constant produced by the dyadic `b`-shell estimate. -/
noncomputable def probeShellConst (B : VlasovBackground) (Cx : ℝ) : ℝ :=
  64 * B.C0 ^ 3 * max (unitBallVolumeR3 ^ 2) 1 *
    (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2)

lemma probeShell_log_bound (B : VlasovBackground) {Cx R a : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1) (hCx : 0 ≤ Cx)
    (ha : 0 < a) (haA : a ≤ 2 * (Cx + B.C0) / R) :
    2 + Real.log a / Real.log 2 ≤
      (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2) * (1 + Real.log (1 / R)) := by
  have hC0pos : 0 < B.C0 := by linarith [B.hC0]
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hApos : 0 < 2 * (Cx + B.C0) / R := by positivity
  have hlog_a : Real.log a ≤ Real.log (2 * (Cx + B.C0) / R) :=
    Real.log_le_log ha haA
  have hlog_expand : Real.log (2 * (Cx + B.C0) / R) =
      Real.log (2 * (Cx + B.C0)) + Real.log (1 / R) := by
    have hrew : 2 * (Cx + B.C0) / R = (2 * (Cx + B.C0)) * (1 / R) := by
      field_simp
    rw [hrew, Real.log_mul (by positivity) (by positivity)]
  have h1R_nonneg : 0 ≤ Real.log (1 / R) := by
    apply Real.log_nonneg
    exact (one_le_div hR).mpr hR1
  have hEge : (1 : ℝ) / Real.log 2 ≤
      2 + Real.log (2 * (Cx + B.C0)) / Real.log 2 := by
    have hlog2half : (1 / 2 : ℝ) < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hone : (1 : ℝ) / Real.log 2 ≤ 2 := by
      rw [div_le_iff₀ hlog2pos]
      linarith
    have hlog_nn : 0 ≤ Real.log (2 * (Cx + B.C0)) := by
      apply Real.log_nonneg
      nlinarith [hC0pos, B.hC0, hCx]
    have hterm_nn : 0 ≤ Real.log (2 * (Cx + B.C0)) / Real.log 2 :=
      div_nonneg hlog_nn hlog2pos.le
    linarith
  have hcoef : Real.log (1 / R) / Real.log 2 ≤
      (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2) * Real.log (1 / R) := by
    rw [div_eq_mul_one_div]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hEge h1R_nonneg
  calc 2 + Real.log a / Real.log 2
      ≤ 2 + Real.log (2 * (Cx + B.C0) / R) / Real.log 2 := by
        have h := div_le_div_of_nonneg_right hlog_a hlog2pos.le
        linarith
    _ = 2 + (Real.log (2 * (Cx + B.C0)) + Real.log (1 / R)) / Real.log 2 := by
        rw [hlog_expand]
    _ = (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2) +
          Real.log (1 / R) / Real.log 2 := by ring
    _ ≤ (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2) +
          (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2) * Real.log (1 / R) := by
        linarith
    _ = (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2) *
          (1 + Real.log (1 / R)) := by ring

/-- **Radial bound on a truncated phase-space expectation.**  The velocity is confined to a
ball of radius `2Q`, which is enough for the dyadic-shell estimates up to the same constant. -/
lemma integral_phaseDensity_inv_norm_cube_le
    (B : VlasovBackground) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T)
    (x v : R3) {C0 Q s : ℝ} (hs : 0 < s) (hQ : 0 < Q) (hC0 : 0 ≤ C0)
    (hsR : s ≤ ‖x‖ + C0) :
    (∫ z in {z : PhasePoint | s ≤ ‖x - z.1‖ ∧ ‖z.1‖ ≤ C0 ∧
        ‖z.2 - v‖ ≤ Q}, (‖x - z.1‖ ^ 3)⁻¹ ∂(phaseDensity (B.f t)))
      ≤ B.Cf * ((2 * Q) ^ 3 * unitBallVolumeR3) *
          (8 * unitBallVolumeR3 *
            (2 + Real.log ((‖x‖ + C0) / s) / Real.log 2)) := by
  classical
  let A : Set R3 := {y : R3 | s ≤ ‖x - y‖ ∧ ‖y‖ ≤ C0}
  let Bv : Set R3 := Metric.ball v (2 * Q)
  let E : Set PhasePoint := {z : PhasePoint | s ≤ ‖x - z.1‖ ∧ ‖z.1‖ ≤ C0 ∧
        ‖z.2 - v‖ ≤ Q}
  let g : PhasePoint → ℝ := fun z => E.indicator (fun z : PhasePoint => (‖x - z.1‖ ^ 3)⁻¹) z
  have hEmeas : MeasurableSet E := by
    have hcont1 : Continuous (fun z : PhasePoint => ‖x - z.1‖) := by fun_prop
    have hcont2 : Continuous (fun z : PhasePoint => ‖z.1‖) := by fun_prop
    have hcont3 : Continuous (fun z : PhasePoint => ‖z.2 - v‖) := by fun_prop
    exact (measurableSet_le measurable_const hcont1.measurable).inter
      ((measurableSet_le hcont2.measurable measurable_const).inter
        (measurableSet_le hcont3.measurable measurable_const))
  have hAmeas : MeasurableSet A := by
    have hcont : Continuous (fun y : R3 => ‖x - y‖) := by fun_prop
    have hcont2 : Continuous (fun y : R3 => ‖y‖) := by fun_prop
    exact (measurableSet_le measurable_const hcont.measurable).inter
      (measurableSet_le hcont2.measurable measurable_const)
  have hBmeas : MeasurableSet Bv := Metric.isOpen_ball.measurableSet
  have hg_nonneg : ∀ z, 0 ≤ g z := by
    intro z
    by_cases hz : z ∈ E
    · simp [g, hz]
    · simp [g, hz]
  have hsub : E ⊆ A ×ˢ Bv := by
    intro z hz
    refine ⟨⟨hz.1, hz.2.1⟩, ?_⟩
    have hlt : ‖z.2 - v‖ < 2 * Q := lt_of_le_of_lt hz.2.2 (by linarith)
    simpa [Bv, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt
  have hfin : volume (A ×ˢ Bv : Set (R3 × R3)) < ⊤ := by
    change (volume.prod volume) (A ×ˢ Bv) < ⊤
    rw [Measure.prod_prod]
    have hAfin : volume A < ⊤ := by
      refine (measure_mono ?_).trans_lt (measure_ball_lt_top (μ := volume) (x := (0 : R3))
        (r := C0 + 1))
      intro y hy
      have h1 : ‖y‖ < C0 + 1 := by
        have h2 : ‖y‖ ≤ C0 := hy.2
        linarith
      simpa [Metric.mem_ball, dist_eq_norm] using h1
    have hBfin : volume Bv < ⊤ := measure_ball_lt_top (μ := volume) (x := v) (r := 2 * Q)
    exact ENNReal.mul_lt_top hAfin hBfin
  have hEmeas' : MeasurableSet (A ×ˢ Bv : Set (R3 × R3)) := hAmeas.prod hBmeas
  have hfun_meas : Measurable (fun z : PhasePoint => (‖x - z.1‖ ^ 3)⁻¹) := by
    exact (((measurable_const.sub measurable_fst : Measurable
      (fun z : PhasePoint => x - z.1)).norm).pow_const 3).inv
  have hg_int : Integrable g volume := by
    have hIntOn : IntegrableOn g (A ×ˢ Bv : Set (R3 × R3)) volume := by
      refine IntegrableOn.of_bound hfin
        (by
          have hgmeas : Measurable g := hfun_meas.indicator hEmeas
          exact hgmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) (s ^ 3)⁻¹ ?_
      filter_upwards [ae_restrict_mem hEmeas'] with z hz
      by_cases hzE : z ∈ E
      · have hgval : g z = (‖x - z.1‖ ^ 3)⁻¹ := by simp [g, hzE]
        rw [hgval, Real.norm_of_nonneg (by positivity)]
        refine inv_anti₀ (by positivity) ?_
        exact pow_le_pow_left₀ (by positivity) hzE.1 3
      · have hgzero : g z = 0 := by simp [g, hzE]
        rw [hgzero, norm_zero]
        positivity
    have hsup : Function.support g ⊆ A ×ˢ Bv := by
      intro z hz
      by_contra hmem
      have hnot : z ∉ E := fun hzE => hmem (hsub hzE)
      have hzero : g z = 0 := by simp [g, hnot]
      exact hz hzero
    exact (integrableOn_iff_integrable_of_support_subset hsup).mp hIntOn
  have hphase_le : (∫ z, g z ∂(phaseDensity (B.f t))) ≤
      B.Cf * ∫ z, g z ∂volume :=
    integral_phaseDensity_le B ht hg_nonneg hg_int
  have hvol_le : (∫ z, g z ∂volume) ≤
      ∫ z in A ×ˢ Bv, (‖x - z.1‖ ^ 3)⁻¹ ∂volume := by
    have hint : IntegrableOn (fun z : PhasePoint => (‖x - z.1‖ ^ 3)⁻¹)
        (A ×ˢ Bv : Set (R3 × R3)) volume := by
      refine IntegrableOn.of_bound hfin
        (hfun_meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) (s ^ 3)⁻¹ ?_
      filter_upwards [ae_restrict_mem hEmeas'] with z hz
      have hzA : z.1 ∈ A := hz.1
      have hval : 0 ≤ (‖x - z.1‖ ^ 3)⁻¹ := by positivity
      rw [Real.norm_of_nonneg hval]
      refine inv_anti₀ (by positivity) ?_
      exact pow_le_pow_left₀ (by positivity) hzA.1 3
    have hmono := setIntegral_mono_set (μ := volume)
      (f := fun z : PhasePoint => (‖x - z.1‖ ^ 3)⁻¹) (s := E) (t := A ×ˢ Bv)
      hint (Filter.Eventually.of_forall fun z => by positivity)
      (Filter.Eventually.of_forall hsub)
    have hg_eq : (∫ z, g z ∂volume) = ∫ z in E, (‖x - z.1‖ ^ 3)⁻¹ ∂volume := by
      simp [g, integral_indicator hEmeas]
    rw [hg_eq]
    exact hmono
  have hprod := setIntegral_phase_inv_norm_cube_prod x (A := A) (B := Bv)
  have hBreal : volume.real Bv = (2 * Q) ^ 3 * unitBallVolumeR3 := by
    simpa [Bv] using volume_real_ball_R3 v (by positivity)
  have hrad := setIntegral_inv_norm_cube_ball_le x hs hC0 hsR
  calc (∫ z in {z : PhasePoint | s ≤ ‖x - z.1‖ ∧ ‖z.1‖ ≤ C0 ∧
        ‖z.2 - v‖ ≤ Q}, (‖x - z.1‖ ^ 3)⁻¹ ∂(phaseDensity (B.f t)))
      = ∫ z, g z ∂(phaseDensity (B.f t)) := by
        exact (integral_indicator hEmeas).symm
      _ ≤ B.Cf * ∫ z, g z ∂volume := hphase_le
      _ ≤ B.Cf * ∫ z in A ×ˢ Bv, (‖x - z.1‖ ^ 3)⁻¹ ∂volume := by
        exact mul_le_mul_of_nonneg_left hvol_le B.hCf.le
      _ = B.Cf * ((∫ y in A, (‖x - y‖ ^ 3)⁻¹ ∂volume) * volume.real Bv) := by
        rw [hprod]
      _ ≤ B.Cf * ((8 * unitBallVolumeR3 *
            (2 + Real.log ((‖x‖ + C0) / s) / Real.log 2)) *
            ((2 * Q) ^ 3 * unitBallVolumeR3)) := by
        rw [hBreal]
        have hBvnn : 0 ≤ (2 * Q) ^ 3 * unitBallVolumeR3 := by
          have := unitBallVolumeR3_nonneg
          positivity
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hrad hBvnn) B.hCf.le
      _ = B.Cf * ((2 * Q) ^ 3 * unitBallVolumeR3) *
            (8 * unitBallVolumeR3 *
              (2 + Real.log ((‖x‖ + C0) / s) / Real.log 2)) := by ring

lemma setIntegral_phase_inv_norm_sq_prod (x : R3) {A B : Set R3} :
    (∫ z in A ×ˢ B, (‖x - z.1‖ ^ 2)⁻¹ ∂volume)
      = (∫ y in A, (‖x - y‖ ^ 2)⁻¹ ∂volume) * volume.real B := by
  rw [Measure.volume_eq_prod]
  have h := setIntegral_prod_mul (μ := (volume : Measure R3)) (ν := (volume : Measure R3))
    (fun y : R3 => (‖x - y‖ ^ 2)⁻¹) (fun _ : R3 => (1 : ℝ)) A B
  simpa using h

/-- **Radial `r⁻²` bound on a truncated phase-space expectation.** -/
lemma integral_phaseDensity_inv_norm_sq_le
    (B : VlasovBackground) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T)
    (x v : R3) {C0 Q s : ℝ} (hs : 0 < s) (hQ : 0 < Q) (hC0 : 0 ≤ C0)
    (hsR : s ≤ ‖x‖ + C0) :
    (∫ z in {z : PhasePoint | s ≤ ‖x - z.1‖ ∧ ‖z.1‖ ≤ C0 ∧
        ‖z.2 - v‖ ≤ Q}, (‖x - z.1‖ ^ 2)⁻¹ ∂(phaseDensity (B.f t)))
      ≤ B.Cf * ((2 * Q) ^ 3 * unitBallVolumeR3) *
          (32 * unitBallVolumeR3 * (‖x‖ + C0)) := by
  classical
  let A : Set R3 := {y : R3 | s ≤ ‖x - y‖ ∧ ‖y‖ ≤ C0}
  let Bv : Set R3 := Metric.ball v (2 * Q)
  let E : Set PhasePoint := {z : PhasePoint | s ≤ ‖x - z.1‖ ∧ ‖z.1‖ ≤ C0 ∧
        ‖z.2 - v‖ ≤ Q}
  let g : PhasePoint → ℝ := fun z => E.indicator (fun z : PhasePoint => (‖x - z.1‖ ^ 2)⁻¹) z
  have hEmeas : MeasurableSet E := by
    have hcont1 : Continuous (fun z : PhasePoint => ‖x - z.1‖) := by fun_prop
    have hcont2 : Continuous (fun z : PhasePoint => ‖z.1‖) := by fun_prop
    have hcont3 : Continuous (fun z : PhasePoint => ‖z.2 - v‖) := by fun_prop
    exact (measurableSet_le measurable_const hcont1.measurable).inter
      ((measurableSet_le hcont2.measurable measurable_const).inter
        (measurableSet_le hcont3.measurable measurable_const))
  have hAmeas : MeasurableSet A := by
    have hcont : Continuous (fun y : R3 => ‖x - y‖) := by fun_prop
    have hcont2 : Continuous (fun y : R3 => ‖y‖) := by fun_prop
    exact (measurableSet_le measurable_const hcont.measurable).inter
      (measurableSet_le hcont2.measurable measurable_const)
  have hBmeas : MeasurableSet Bv := Metric.isOpen_ball.measurableSet
  have hg_nonneg : ∀ z, 0 ≤ g z := by
    intro z
    by_cases hz : z ∈ E
    · simp [g, hz]
    · simp [g, hz]
  have hsub : E ⊆ A ×ˢ Bv := by
    intro z hz
    refine ⟨⟨hz.1, hz.2.1⟩, ?_⟩
    have hlt : ‖z.2 - v‖ < 2 * Q := lt_of_le_of_lt hz.2.2 (by linarith)
    simpa [Bv, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt
  have hfin : volume (A ×ˢ Bv : Set (R3 × R3)) < ⊤ := by
    change (volume.prod volume) (A ×ˢ Bv) < ⊤
    rw [Measure.prod_prod]
    have hAfin : volume A < ⊤ := by
      refine (measure_mono ?_).trans_lt (measure_ball_lt_top (μ := volume) (x := (0 : R3))
        (r := C0 + 1))
      intro y hy
      have h1 : ‖y‖ < C0 + 1 := by
        have h2 : ‖y‖ ≤ C0 := hy.2
        linarith
      simpa [Metric.mem_ball, dist_eq_norm] using h1
    have hBfin : volume Bv < ⊤ := measure_ball_lt_top (μ := volume) (x := v) (r := 2 * Q)
    exact ENNReal.mul_lt_top hAfin hBfin
  have hEmeas' : MeasurableSet (A ×ˢ Bv : Set (R3 × R3)) := hAmeas.prod hBmeas
  have hfun_meas : Measurable (fun z : PhasePoint => (‖x - z.1‖ ^ 2)⁻¹) := by
    exact (((measurable_const.sub measurable_fst : Measurable
      (fun z : PhasePoint => x - z.1)).norm).pow_const 2).inv
  have hg_int : Integrable g volume := by
    have hIntOn : IntegrableOn g (A ×ˢ Bv : Set (R3 × R3)) volume := by
      refine IntegrableOn.of_bound hfin
        (by
          have hgmeas : Measurable g := hfun_meas.indicator hEmeas
          exact hgmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) (s ^ 2)⁻¹ ?_
      filter_upwards [ae_restrict_mem hEmeas'] with z hz
      by_cases hzE : z ∈ E
      · have hgval : g z = (‖x - z.1‖ ^ 2)⁻¹ := by simp [g, hzE]
        rw [hgval, Real.norm_of_nonneg (by positivity)]
        refine inv_anti₀ (by positivity) ?_
        exact pow_le_pow_left₀ (by positivity) hzE.1 2
      · have hgzero : g z = 0 := by simp [g, hzE]
        rw [hgzero, norm_zero]
        positivity
    have hsup : Function.support g ⊆ A ×ˢ Bv := by
      intro z hz
      by_contra hmem
      have hnot : z ∉ E := fun hzE => hmem (hsub hzE)
      have hzero : g z = 0 := by simp [g, hnot]
      exact hz hzero
    exact (integrableOn_iff_integrable_of_support_subset hsup).mp hIntOn
  have hphase_le : (∫ z, g z ∂(phaseDensity (B.f t))) ≤
      B.Cf * ∫ z, g z ∂volume :=
    integral_phaseDensity_le B ht hg_nonneg hg_int
  have hvol_le : (∫ z, g z ∂volume) ≤
      ∫ z in A ×ˢ Bv, (‖x - z.1‖ ^ 2)⁻¹ ∂volume := by
    have hint : IntegrableOn (fun z : PhasePoint => (‖x - z.1‖ ^ 2)⁻¹)
        (A ×ˢ Bv : Set (R3 × R3)) volume := by
      refine IntegrableOn.of_bound hfin
        (hfun_meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) (s ^ 2)⁻¹ ?_
      filter_upwards [ae_restrict_mem hEmeas'] with z hz
      have hzA : z.1 ∈ A := hz.1
      have hval : 0 ≤ (‖x - z.1‖ ^ 2)⁻¹ := by positivity
      rw [Real.norm_of_nonneg hval]
      refine inv_anti₀ (by positivity) ?_
      exact pow_le_pow_left₀ (by positivity) hzA.1 2
    have hmono := setIntegral_mono_set (μ := volume)
      (f := fun z : PhasePoint => (‖x - z.1‖ ^ 2)⁻¹) (s := E) (t := A ×ˢ Bv)
      hint (Filter.Eventually.of_forall fun z => by positivity)
      (Filter.Eventually.of_forall hsub)
    have hg_eq : (∫ z, g z ∂volume) = ∫ z in E, (‖x - z.1‖ ^ 2)⁻¹ ∂volume := by
      simp [g, integral_indicator hEmeas]
    rw [hg_eq]
    exact hmono
  have hprod := setIntegral_phase_inv_norm_sq_prod x (A := A) (B := Bv)
  have hBreal : volume.real Bv = (2 * Q) ^ 3 * unitBallVolumeR3 := by
    simpa [Bv] using volume_real_ball_R3 v (by positivity)
  have hrad := setIntegral_inv_norm_sq_ball_le x hs hC0 hsR
  calc (∫ z in {z : PhasePoint | s ≤ ‖x - z.1‖ ∧ ‖z.1‖ ≤ C0 ∧
        ‖z.2 - v‖ ≤ Q}, (‖x - z.1‖ ^ 2)⁻¹ ∂(phaseDensity (B.f t)))
      = ∫ z, g z ∂(phaseDensity (B.f t)) := by
        exact (integral_indicator hEmeas).symm
      _ ≤ B.Cf * ∫ z, g z ∂volume := hphase_le
      _ ≤ B.Cf * ∫ z in A ×ˢ Bv, (‖x - z.1‖ ^ 2)⁻¹ ∂volume := by
        exact mul_le_mul_of_nonneg_left hvol_le B.hCf.le
      _ = B.Cf * ((∫ y in A, (‖x - y‖ ^ 2)⁻¹ ∂volume) * volume.real Bv) := by
        rw [hprod]
      _ ≤ B.Cf * ((32 * unitBallVolumeR3 * (‖x‖ + C0)) *
            ((2 * Q) ^ 3 * unitBallVolumeR3)) := by
        rw [hBreal]
        have hBvnn : 0 ≤ (2 * Q) ^ 3 * unitBallVolumeR3 := by
          have := unitBallVolumeR3_nonneg
          positivity
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hrad hBvnn) B.hCf.le
      _ = B.Cf * ((2 * Q) ^ 3 * unitBallVolumeR3) *
            (32 * unitBallVolumeR3 * (‖x‖ + C0)) := by ring


namespace CharacteristicSample

variable {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma norm_probeShellCutIntegrandPhase_le (X X' : ℝ → R3) {R Q : ℝ} (hR : 0 < R)
    (t : ℝ) (z : PhasePoint) :
    ‖probeShellCutIntegrandPhase X X' R Q 2 3 t z‖ ≤ (2 / R) ^ 3 := by
  unfold probeShellCutIntegrandPhase probeCutIntegrandPhase
  by_cases hs : Q / 2 < probeB R X' (fun _ => z.2) t ∧
      probeB R X' (fun _ => z.2) t ≤ Q
  · rw [if_pos hs]
    by_cases hc : probeD R X' (fun _ => z.2) t / 2 ≤ probeR X (fun _ => z.1) t
    · rw [if_pos hc]
      have hd : R ≤ probeD R X' (fun _ => z.2) t :=
        le_probeD hR X' (fun _ => z.2) t
      have hr : R / 2 ≤ probeR X (fun _ => z.1) t := by linarith
      have hrpos : 0 < probeR X (fun _ => z.1) t :=
        lt_of_lt_of_le (by positivity) hr
      have hnorm : ‖((probeR X (fun _ => z.1) t) ^ 3)⁻¹‖ =
          ((probeR X (fun _ => z.1) t) ^ 3)⁻¹ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hnorm]
      have hinv : ((probeR X (fun _ => z.1) t) ^ 3)⁻¹ ≤ ((R / 2) ^ 3)⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        exact pow_le_pow_left₀ (by positivity) hr 3
      calc ((probeR X (fun _ => z.1) t) ^ 3)⁻¹ ≤ ((R / 2) ^ 3)⁻¹ := hinv
        _ = (2 / R) ^ 3 := by rw [← inv_pow, inv_div]
    · rw [if_neg hc, norm_zero]
      positivity
  · rw [if_neg hs, norm_zero]
    positivity


/-- **Fixed-time `b`-shell estimate, top shell `Q = 1`.** -/
lemma integral_probeShellCutIntegrandPhase_le_one
    (B : VlasovBackground) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T)
    (X X' : ℝ → R3) {R Cx : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hCx : 0 ≤ Cx) (hXbdd : ‖X t‖ ≤ Cx) :
    (∫ z, probeShellCutIntegrandPhase X X' R 1 2 3 t z ∂(phaseDensity (B.f t)))
      ≤ probeShellConst B Cx * B.Cf * 1 ^ 3 * (1 + Real.log (1 / R)) := by
  classical
  haveI : IsProbabilityMeasure (phaseDensity (B.f t)) := B.hf_prob t ht
  have hC0pos : 0 < B.C0 := by linarith [B.hC0]
  have hC0nn : 0 ≤ B.C0 := hC0pos.le
  have hVnn : 0 ≤ unitBallVolumeR3 := unitBallVolumeR3_nonneg
  let F : PhasePoint → ℝ := probeShellCutIntegrandPhase X X' R 1 2 3 t
  let E0 : Set PhasePoint := {z : PhasePoint | R / 2 ≤ ‖X t - z.1‖ ∧
      ‖z.1‖ ≤ B.C0 ∧ ‖z.2‖ ≤ B.C0}
  let g : PhasePoint → ℝ := E0.indicator (fun z : PhasePoint => (‖X t - z.1‖ ^ 3)⁻¹)
  have hFmeas : Measurable F := measurable_probeShellCutIntegrandPhase X X' R 1 2 3 t
  have hFbound : ∀ z, ‖F z‖ ≤ (2 / R) ^ 3 := by
    intro z
    exact norm_probeShellCutIntegrandPhase_le X X' hR t z
  have hFint : Integrable F (phaseDensity (B.f t)) :=
    Integrable.of_bound hFmeas.aestronglyMeasurable ((2 / R) ^ 3)
      (Filter.Eventually.of_forall hFbound)
  have hE0meas : MeasurableSet E0 := by
    have hc1 : Continuous (fun z : PhasePoint => ‖X t - z.1‖) := by fun_prop
    have hc2 : Continuous (fun z : PhasePoint => ‖z.1‖) := by fun_prop
    have hc3 : Continuous (fun z : PhasePoint => ‖z.2‖) := by fun_prop
    exact (measurableSet_le measurable_const hc1.measurable).inter
      ((measurableSet_le hc2.measurable measurable_const).inter
        (measurableSet_le hc3.measurable measurable_const))
  have hgmeas : Measurable g :=
    (by fun_prop : Measurable (fun z : PhasePoint => (‖X t - z.1‖ ^ 3)⁻¹)).indicator hE0meas
  have hgbound : ∀ z, ‖g z‖ ≤ (2 / R) ^ 3 := by
    intro z
    by_cases hz : z ∈ E0
    · have hr : R / 2 ≤ ‖X t - z.1‖ := hz.1
      have hnorm : ‖(‖X t - z.1‖ ^ 3)⁻¹‖ = (‖X t - z.1‖ ^ 3)⁻¹ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hgz : g z = (‖X t - z.1‖ ^ 3)⁻¹ := by simp [g, hz]
      rw [hgz, hnorm]
      have hinv : (‖X t - z.1‖ ^ 3)⁻¹ ≤ ((R / 2) ^ 3)⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        exact pow_le_pow_left₀ (by positivity) hr 3
      calc (‖X t - z.1‖ ^ 3)⁻¹ ≤ ((R / 2) ^ 3)⁻¹ := hinv
        _ = (2 / R) ^ 3 := by rw [← inv_pow, inv_div]
    · have hgz : g z = 0 := by simp [g, hz]
      rw [hgz, norm_zero]
      positivity
  have hgint : Integrable g (phaseDensity (B.f t)) :=
    Integrable.of_bound hgmeas.aestronglyMeasurable ((2 / R) ^ 3)
      (Filter.Eventually.of_forall hgbound)
  have hae : ∀ᵐ z ∂(phaseDensity (B.f t)), F z ≤ g z := by
    filter_upwards [phaseDensity_support_ae B ht] with z hzsupp
    by_cases hzE : z ∈ E0
    · have hgz : g z = (‖X t - z.1‖ ^ 3)⁻¹ := by simp [g, hzE]
      rw [hgz]
      unfold F probeShellCutIntegrandPhase probeCutIntegrandPhase
      by_cases hs : 1 / 2 < probeB R X' (fun _ => z.2) t ∧
          probeB R X' (fun _ => z.2) t ≤ 1
      · rw [if_pos hs]
        by_cases hc : probeD R X' (fun _ => z.2) t / 2 ≤ probeR X (fun _ => z.1) t
        · rw [if_pos hc]
          simp [probeR]
        · rw [if_neg hc]
          positivity
      · rw [if_neg hs]
        positivity
    · have hFzero : F z = 0 := by
        by_contra hne
        unfold F probeShellCutIntegrandPhase probeCutIntegrandPhase at hne
        by_cases hs : 1 / 2 < probeB R X' (fun _ => z.2) t ∧
            probeB R X' (fun _ => z.2) t ≤ 1
        · rw [if_pos hs] at hne
          by_cases hc : probeD R X' (fun _ => z.2) t / 2 ≤ probeR X (fun _ => z.1) t
          · rw [if_pos hc] at hne
            have hd : R ≤ probeD R X' (fun _ => z.2) t :=
              le_probeD hR X' (fun _ => z.2) t
            have hr : R / 2 ≤ ‖X t - z.1‖ := by
              simp only [probeR] at hc
              linarith
            have hy : ‖z.1‖ ≤ B.C0 := by
              have hle := hzsupp
              have h1 : ‖z.1‖ ≤ ‖z.1‖ + ‖z.2‖ := by
                have := norm_nonneg z.2; linarith
              exact h1.trans hle
            have hv : ‖z.2‖ ≤ B.C0 := by
              have hle := hzsupp
              have h1 : ‖z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := by
                have := norm_nonneg z.1; linarith
              exact h1.trans hle
            exact hzE ⟨hr, hy, hv⟩
          · rw [if_neg hc] at hne
            exact hne rfl
        · rw [if_neg hs] at hne
          exact hne rfl
      have hgz0 : g z = 0 := by simp [g, hzE]
      rw [hFzero, hgz0]
  have hmono : (∫ z, F z ∂(phaseDensity (B.f t))) ≤
      ∫ z, g z ∂(phaseDensity (B.f t)) :=
    integral_mono_ae hFint hgint hae
  have hg_eq : (∫ z, g z ∂(phaseDensity (B.f t))) =
      ∫ z in E0, (‖X t - z.1‖ ^ 3)⁻¹ ∂(phaseDensity (B.f t)) := by
    simp [g, integral_indicator hE0meas]
  have hs : 0 < R / 2 := by positivity
  have hsR : R / 2 ≤ ‖X t‖ + B.C0 := by
    have h1 : R / 2 ≤ 1 / 2 := by linarith [hR1]
    have h2 : (1 : ℝ) ≤ B.C0 := B.hC0
    have h3 : 0 ≤ ‖X t‖ := norm_nonneg _
    linarith
  have hphase := integral_phaseDensity_inv_norm_cube_le B ht (X t) 0 (s := R / 2)
    (Q := B.C0) hs hC0pos hC0nn hsR
  have ha : 0 < (‖X t‖ + B.C0) / (R / 2) := by positivity
  have harg_eq : (‖X t‖ + B.C0) / (R / 2) = 2 * (‖X t‖ + B.C0) / R := by
    field_simp
  have harg_le : (‖X t‖ + B.C0) / (R / 2) ≤ 2 * (Cx + B.C0) / R := by
    rw [harg_eq]
    have h1 : 2 * (‖X t‖ + B.C0) ≤ 2 * (Cx + B.C0) := by linarith [hXbdd]
    exact div_le_div_of_nonneg_right h1 hR.le
  have hlog := probeShell_log_bound B hR hR1 hCx ha harg_le
  have hEpos : 0 < 2 + Real.log (2 * (Cx + B.C0)) / Real.log 2 := by
    have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_nn : 0 ≤ Real.log (2 * (Cx + B.C0)) := by
      apply Real.log_nonneg
      nlinarith [B.hC0, hCx]
    have hterm_nn : 0 ≤ Real.log (2 * (Cx + B.C0)) / Real.log 2 :=
      div_nonneg hlog_nn hlog2pos.le
    linarith
  have h8Vnn : 0 ≤ 8 * unitBallVolumeR3 := by
    have := unitBallVolumeR3_nonneg
    positivity
  have hleft_nn : 0 ≤ B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) := by
    have hBv : 0 ≤ (2 * B.C0) ^ 3 * unitBallVolumeR3 := by positivity
    exact mul_nonneg B.hCf.le hBv
  calc (∫ z, F z ∂(phaseDensity (B.f t)))
      ≤ ∫ z, g z ∂(phaseDensity (B.f t)) := hmono
    _ = ∫ z in E0, (‖X t - z.1‖ ^ 3)⁻¹ ∂(phaseDensity (B.f t)) := hg_eq
    _ ≤ B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) *
          (8 * unitBallVolumeR3 *
            (2 + Real.log ((‖X t‖ + B.C0) / (R / 2)) / Real.log 2)) := by
        simpa [E0] using hphase
    _ ≤ B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) *
          (8 * unitBallVolumeR3 *
            ((2 + Real.log (2 * (Cx + B.C0)) / Real.log 2) *
              (1 + Real.log (1 / R)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hleft_nn
        refine mul_le_mul_of_nonneg_left ?_ h8Vnn
        exact hlog
    _ ≤ probeShellConst B Cx * B.Cf * 1 ^ 3 * (1 + Real.log (1 / R)) := by
        have hV2le : unitBallVolumeR3 ^ 2 ≤ max (unitBallVolumeR3 ^ 2) 1 :=
          le_max_left _ _
        have hnonneg : 0 ≤ B.Cf * (1 + Real.log (1 / R)) := by
          have hlogR : 0 ≤ Real.log (1 / R) := by
            apply Real.log_nonneg
            exact (one_le_div hR).mpr hR1
          exact mul_nonneg B.hCf.le (by linarith)
        have hle : B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) *
              (8 * unitBallVolumeR3 *
                ((2 + Real.log (2 * (Cx + B.C0)) / Real.log 2) *
                  (1 + Real.log (1 / R)))) =
            B.Cf * (64 * B.C0 ^ 3 * unitBallVolumeR3 ^ 2 *
              (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2)) *
              (1 + Real.log (1 / R)) := by ring
        rw [hle]
        have hCV : 64 * B.C0 ^ 3 * unitBallVolumeR3 ^ 2 *
            (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2) ≤
            probeShellConst B Cx := by
          unfold probeShellConst
          have hC0cube : 1 ≤ B.C0 ^ 3 := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) B.hC0 3
            simpa using this
          have hmax : unitBallVolumeR3 ^ 2 ≤ max (unitBallVolumeR3 ^ 2) 1 := le_max_left _ _
          have hEpos' : 0 ≤ 2 + Real.log (2 * (Cx + B.C0)) / Real.log 2 := hEpos.le
          have h64 : 0 ≤ 64 * B.C0 ^ 3 := by positivity
          calc 64 * B.C0 ^ 3 * unitBallVolumeR3 ^ 2 *
                (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2)
              ≤ 64 * B.C0 ^ 3 * max (unitBallVolumeR3 ^ 2) 1 *
                (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2) := by
                refine mul_le_mul_of_nonneg_right ?_ hEpos'
                exact mul_le_mul_of_nonneg_left hmax (by positivity)
          _ = probeShellConst B Cx := by unfold probeShellConst; ring
        calc B.Cf * (64 * B.C0 ^ 3 * unitBallVolumeR3 ^ 2 *
              (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2)) *
                (1 + Real.log (1 / R))
            = (64 * B.C0 ^ 3 * unitBallVolumeR3 ^ 2 *
                (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2)) *
                (B.Cf * (1 + Real.log (1 / R))) := by ring
          _ ≤ probeShellConst B Cx * (B.Cf * (1 + Real.log (1 / R))) := by
                exact mul_le_mul_of_nonneg_right hCV hnonneg
          _ = probeShellConst B Cx * B.Cf * 1 ^ 3 * (1 + Real.log (1 / R)) := by ring



set_option maxHeartbeats 1000000 in
/-- **Fixed-time `b`-shell estimate, nontrivial shells `Q < 1`.** -/
lemma integral_probeShellCutIntegrandPhase_le_lt_one
    (B : VlasovBackground) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T)
    (X X' : ℝ → R3) {R Q Cx : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hQlow : Real.sqrt R ≤ Q) (hQ1 : Q < 1)
    (hCx : 0 ≤ Cx) (hXbdd : ‖X t‖ ≤ Cx) :
    (∫ z, probeShellCutIntegrandPhase X X' R Q 2 3 t z ∂(phaseDensity (B.f t)))
      ≤ probeShellConst B Cx * B.Cf * Q ^ 3 * (1 + Real.log (1 / R)) := by
  classical
  haveI : IsProbabilityMeasure (phaseDensity (B.f t)) := B.hf_prob t ht
  have hC0pos : 0 < B.C0 := by linarith [B.hC0]
  have hC0nn : 0 ≤ B.C0 := hC0pos.le
  have hQpos : 0 < Q := lt_of_lt_of_le (Real.sqrt_pos.mpr hR) hQlow
  let F : PhasePoint → ℝ := probeShellCutIntegrandPhase X X' R Q 2 3 t
  let E1 : Set PhasePoint := {z : PhasePoint | R / (2 * Q) ≤ ‖X t - z.1‖ ∧
      ‖z.1‖ ≤ B.C0 ∧ ‖z.2 - X' t‖ ≤ Q}
  let g : PhasePoint → ℝ := E1.indicator (fun z : PhasePoint => (‖X t - z.1‖ ^ 3)⁻¹)
  have hFmeas : Measurable F := measurable_probeShellCutIntegrandPhase X X' R Q 2 3 t
  have hFbound : ∀ z, ‖F z‖ ≤ (2 / R) ^ 3 := by
    intro z
    exact norm_probeShellCutIntegrandPhase_le X X' hR t z
  have hFint : Integrable F (phaseDensity (B.f t)) :=
    Integrable.of_bound hFmeas.aestronglyMeasurable ((2 / R) ^ 3)
      (Filter.Eventually.of_forall hFbound)
  have hE1meas : MeasurableSet E1 := by
    have hc1 : Continuous (fun z : PhasePoint => ‖X t - z.1‖) := by fun_prop
    have hc2 : Continuous (fun z : PhasePoint => ‖z.1‖) := by fun_prop
    have hc3 : Continuous (fun z : PhasePoint => ‖z.2 - X' t‖) := by fun_prop
    exact (measurableSet_le measurable_const hc1.measurable).inter
      ((measurableSet_le hc2.measurable measurable_const).inter
        (measurableSet_le hc3.measurable measurable_const))
  have hgmeas : Measurable g :=
    (by fun_prop : Measurable (fun z : PhasePoint => (‖X t - z.1‖ ^ 3)⁻¹)).indicator hE1meas
  have hgbound : ∀ z, ‖g z‖ ≤ (2 * Q / R) ^ 3 := by
    intro z
    by_cases hz : z ∈ E1
    · have hr : R / (2 * Q) ≤ ‖X t - z.1‖ := hz.1
      have hnorm : ‖(‖X t - z.1‖ ^ 3)⁻¹‖ = (‖X t - z.1‖ ^ 3)⁻¹ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hgz : g z = (‖X t - z.1‖ ^ 3)⁻¹ := by simp [g, hz]
      rw [hgz, hnorm]
      have hinv : (‖X t - z.1‖ ^ 3)⁻¹ ≤ ((R / (2 * Q)) ^ 3)⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        exact pow_le_pow_left₀ (by positivity) hr 3
      calc (‖X t - z.1‖ ^ 3)⁻¹ ≤ ((R / (2 * Q)) ^ 3)⁻¹ := hinv
        _ = (2 * Q / R) ^ 3 := by
          rw [← inv_pow]
          congr 1
          field_simp [hQpos.ne', hR.ne']
    · have hgz : g z = 0 := by simp [g, hz]
      rw [hgz, norm_zero]
      positivity
  have hgint : Integrable g (phaseDensity (B.f t)) :=
    Integrable.of_bound hgmeas.aestronglyMeasurable ((2 * Q / R) ^ 3)
      (Filter.Eventually.of_forall hgbound)
  have hae : ∀ᵐ z ∂(phaseDensity (B.f t)), F z ≤ g z := by
    filter_upwards [phaseDensity_support_ae B ht] with z hzsupp
    by_cases hzE : z ∈ E1
    · have hgz : g z = (‖X t - z.1‖ ^ 3)⁻¹ := by simp [g, hzE]
      rw [hgz]
      unfold F probeShellCutIntegrandPhase probeCutIntegrandPhase
      by_cases hs : Q / 2 < probeB R X' (fun _ => z.2) t ∧
          probeB R X' (fun _ => z.2) t ≤ Q
      · rw [if_pos hs]
        by_cases hc : probeD R X' (fun _ => z.2) t / 2 ≤ probeR X (fun _ => z.1) t
        · rw [if_pos hc]
          simp [probeR]
        · rw [if_neg hc]
          positivity
      · rw [if_neg hs]
        positivity
    · have hFzero : F z = 0 := by
        by_contra hne
        unfold F probeShellCutIntegrandPhase probeCutIntegrandPhase at hne
        by_cases hs : Q / 2 < probeB R X' (fun _ => z.2) t ∧
            probeB R X' (fun _ => z.2) t ≤ Q
        · rw [if_pos hs] at hne
          by_cases hc : probeD R X' (fun _ => z.2) t / 2 ≤ probeR X (fun _ => z.1) t
          · rw [if_pos hc] at hne
            have hBle : probeB R X' (fun _ => z.2) t ≤ Q := hs.2
            have hvel : ‖X' t - z.2‖ ≤ Q :=
              norm_sub_le_of_probeB_le (R := R) (Q := Q) hQlow hQ1
                (X' := X') (U := fun _ : ℝ => z.2) (t := t) hBle
            have hBpos : 0 < probeB R X' (fun _ => z.2) t :=
              probeB_pos hR X' (fun _ => z.2) t
            have hd_ge : R / Q ≤ probeD R X' (fun _ => z.2) t := by
              unfold probeD
              rw [div_le_div_iff₀ hQpos hBpos]
              exact mul_le_mul_of_nonneg_left hBle hR.le
            have hc' : probeD R X' (fun _ => z.2) t / 2 ≤ ‖X t - z.1‖ := by
              simpa [probeR] using hc
            have hr : R / (2 * Q) ≤ ‖X t - z.1‖ := by
              have hhalf : R / (2 * Q) = (R / Q) / 2 := by field_simp
              linarith
            have hy : ‖z.1‖ ≤ B.C0 := by
              have hle := hzsupp
              have h1 : ‖z.1‖ ≤ ‖z.1‖ + ‖z.2‖ := by
                have := norm_nonneg z.2; linarith
              exact h1.trans hle
            exact hzE ⟨hr, hy, by simpa [norm_sub_rev] using hvel⟩
          · rw [if_neg hc] at hne
            exact hne rfl
        · rw [if_neg hs] at hne
          exact hne rfl
      have hgz0 : g z = 0 := by simp [g, hzE]
      rw [hFzero, hgz0]
  have hmono : (∫ z, F z ∂(phaseDensity (B.f t))) ≤
      ∫ z, g z ∂(phaseDensity (B.f t)) :=
    integral_mono_ae hFint hgint hae
  have hg_eq : (∫ z, g z ∂(phaseDensity (B.f t))) =
      ∫ z in E1, (‖X t - z.1‖ ^ 3)⁻¹ ∂(phaseDensity (B.f t)) := by
    simp [g, integral_indicator hE1meas]
  have hs : 0 < R / (2 * Q) := by positivity
  have hR_le_sqrt : R ≤ Real.sqrt R := by
    have hsqrt_le_one : Real.sqrt R ≤ 1 := Real.sqrt_le_one.mpr hR1
    have hsq : (Real.sqrt R) ^ 2 = R := Real.sq_sqrt hR.le
    have hsqrt_nn : 0 ≤ Real.sqrt R := Real.sqrt_nonneg R
    nlinarith
  have hRleQ : R ≤ Q := le_trans hR_le_sqrt hQlow
  have hsR : R / (2 * Q) ≤ ‖X t‖ + B.C0 := by
    have h1 : R / (2 * Q) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * Q)]
      nlinarith [hRleQ, hQpos]
    have h2 : (1 : ℝ) ≤ B.C0 := B.hC0
    have h3 : 0 ≤ ‖X t‖ := norm_nonneg _
    linarith
  have hphase := integral_phaseDensity_inv_norm_cube_le B ht (X t) (X' t)
    (s := R / (2 * Q)) (Q := Q) hs hQpos hC0nn hsR
  have ha : 0 < (‖X t‖ + B.C0) / (R / (2 * Q)) := by positivity
  have harg_eq : (‖X t‖ + B.C0) / (R / (2 * Q)) =
      2 * Q * (‖X t‖ + B.C0) / R := by
    field_simp [hQpos.ne', hR.ne']
  have harg_le : (‖X t‖ + B.C0) / (R / (2 * Q)) ≤ 2 * (Cx + B.C0) / R := by
    rw [harg_eq]
    have hsum_nn : 0 ≤ ‖X t‖ + B.C0 := by positivity
    have h1 : 2 * Q * (‖X t‖ + B.C0) ≤ 2 * (Cx + B.C0) := by
      have hsum : ‖X t‖ + B.C0 ≤ Cx + B.C0 := by linarith [hXbdd]
      nlinarith [hQ1.le, hQpos, hsum, hsum_nn]
    exact div_le_div_of_nonneg_right h1 hR.le
  have hlog := probeShell_log_bound B hR hR1 hCx ha harg_le
  have hEpos : 0 < 2 + Real.log (2 * (Cx + B.C0)) / Real.log 2 := by
    have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_nn : 0 ≤ Real.log (2 * (Cx + B.C0)) := by
      apply Real.log_nonneg
      nlinarith [B.hC0, hCx]
    have hterm_nn : 0 ≤ Real.log (2 * (Cx + B.C0)) / Real.log 2 :=
      div_nonneg hlog_nn hlog2pos.le
    linarith
  have h8Vnn : 0 ≤ 8 * unitBallVolumeR3 := by
    have := unitBallVolumeR3_nonneg
    positivity
  have hleft_nn : 0 ≤ B.Cf * ((2 * Q) ^ 3 * unitBallVolumeR3) := by
    have hBv : 0 ≤ (2 * Q) ^ 3 * unitBallVolumeR3 := by
      have := unitBallVolumeR3_nonneg
      positivity
    exact mul_nonneg B.hCf.le hBv
  calc (∫ z, F z ∂(phaseDensity (B.f t)))
      ≤ ∫ z, g z ∂(phaseDensity (B.f t)) := hmono
    _ = ∫ z in E1, (‖X t - z.1‖ ^ 3)⁻¹ ∂(phaseDensity (B.f t)) := hg_eq
    _ ≤ B.Cf * ((2 * Q) ^ 3 * unitBallVolumeR3) *
          (8 * unitBallVolumeR3 *
            (2 + Real.log ((‖X t‖ + B.C0) / (R / (2 * Q))) / Real.log 2)) := by
        simpa [E1] using hphase
    _ ≤ B.Cf * ((2 * Q) ^ 3 * unitBallVolumeR3) *
          (8 * unitBallVolumeR3 *
            ((2 + Real.log (2 * (Cx + B.C0)) / Real.log 2) *
              (1 + Real.log (1 / R)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hleft_nn
        refine mul_le_mul_of_nonneg_left ?_ h8Vnn
        exact hlog
    _ ≤ probeShellConst B Cx * B.Cf * Q ^ 3 * (1 + Real.log (1 / R)) := by
        have hnonneg : 0 ≤ B.Cf * (1 + Real.log (1 / R)) := by
          have hlogR : 0 ≤ Real.log (1 / R) := by
            apply Real.log_nonneg
            exact (one_le_div hR).mpr hR1
          exact mul_nonneg B.hCf.le (by linarith)
        have hle : B.Cf * ((2 * Q) ^ 3 * unitBallVolumeR3) *
              (8 * unitBallVolumeR3 *
                ((2 + Real.log (2 * (Cx + B.C0)) / Real.log 2) *
                  (1 + Real.log (1 / R)))) =
            B.Cf * (64 * Q ^ 3 * unitBallVolumeR3 ^ 2 *
              (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2)) *
              (1 + Real.log (1 / R)) := by ring
        rw [hle]
        have hCV : 64 * Q ^ 3 * unitBallVolumeR3 ^ 2 *
            (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2) ≤
            probeShellConst B Cx * Q ^ 3 := by
          unfold probeShellConst
          have hV2le : unitBallVolumeR3 ^ 2 ≤ max (unitBallVolumeR3 ^ 2) 1 :=
            le_max_left _ _
          have hC0cube : 1 ≤ B.C0 ^ 3 := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) B.hC0 3
            simpa using this
          have hEpos' : 0 ≤ 2 + Real.log (2 * (Cx + B.C0)) / Real.log 2 := hEpos.le
          have h64 : 0 ≤ 64 * Q ^ 3 := by positivity
          calc 64 * Q ^ 3 * unitBallVolumeR3 ^ 2 *
                (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2)
              ≤ 64 * Q ^ 3 * max (unitBallVolumeR3 ^ 2) 1 *
                (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2) := by
                refine mul_le_mul_of_nonneg_right ?_ hEpos'
                exact mul_le_mul_of_nonneg_left hV2le (by positivity)
            _ ≤ 64 * Q ^ 3 * max (unitBallVolumeR3 ^ 2) 1 * B.C0 ^ 3 *
                (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2) := by
                have h1 : 0 ≤ 64 * Q ^ 3 * max (unitBallVolumeR3 ^ 2) 1 := by
                  have := unitBallVolumeR3_nonneg
                  positivity
                have hE_le : 2 + Real.log (2 * (Cx + B.C0)) / Real.log 2 ≤
                    B.C0 ^ 3 * (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2) := by
                  nlinarith [hC0cube, hEpos']
                calc 64 * Q ^ 3 * max (unitBallVolumeR3 ^ 2) 1 *
                      (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2)
                    ≤ 64 * Q ^ 3 * max (unitBallVolumeR3 ^ 2) 1 *
                        (B.C0 ^ 3 * (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2)) :=
                        mul_le_mul_of_nonneg_left hE_le h1
                  _ = 64 * Q ^ 3 * max (unitBallVolumeR3 ^ 2) 1 * B.C0 ^ 3 *
                      (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2) := by ring
            _ = (probeShellConst B Cx) * Q ^ 3 := by
                unfold probeShellConst
                ring
        calc B.Cf * (64 * Q ^ 3 * unitBallVolumeR3 ^ 2 *
              (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2)) *
                (1 + Real.log (1 / R))
            = (64 * Q ^ 3 * unitBallVolumeR3 ^ 2 *
                (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2)) *
                (B.Cf * (1 + Real.log (1 / R))) := by ring
          _ ≤ (probeShellConst B Cx * Q ^ 3) *
                (B.Cf * (1 + Real.log (1 / R))) := by
                exact mul_le_mul_of_nonneg_right hCV hnonneg
          _ = probeShellConst B Cx * B.Cf * Q ^ 3 * (1 + Real.log (1 / R)) := by ring


/-- **Fixed-time `b`-shell estimate in the needed `Q` range `√R ≤ Q ≤ 1`.** -/
lemma integral_probeShellCutIntegrandPhase_le
    (B : VlasovBackground) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T)
    (X X' : ℝ → R3) {R Q Cx : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hQlow : Real.sqrt R ≤ Q) (hQ1 : Q ≤ 1)
    (hCx : 0 ≤ Cx) (hXbdd : ‖X t‖ ≤ Cx) :
    (∫ z, probeShellCutIntegrandPhase X X' R Q 2 3 t z ∂(phaseDensity (B.f t)))
      ≤ probeShellConst B Cx * B.Cf * Q ^ 3 * (1 + Real.log (1 / R)) := by
  rcases lt_or_eq_of_le hQ1 with hlt | heq
  · exact integral_probeShellCutIntegrandPhase_le_lt_one B ht X X' hR hR1 hQlow hlt hCx hXbdd
  · subst heq
    simpa using integral_probeShellCutIntegrandPhase_le_one B ht X X' hR hR1 hCx hXbdd


/-- **Time-integrated `b`-shell expectation bound.**  The cutoff is `d/2 ≤ r` (embedded in
`probeShellCutIntegrand`), and the bound is `O(h * Q^3 * log(1/R))`; in the application
`R ≥ N^{-1/2}`, so `log(1/R) = O(log N)`. -/
theorem integral_probeShellCutIntegrand_le
    (B : VlasovBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    {R Q a b Cx : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hQlow : Real.sqrt R ≤ Q) (hQ1 : Q ≤ 1)
    (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b))
    (hCx : 0 ≤ Cx) (hXbdd : ∀ t ∈ Icc a b, ‖X t‖ ≤ Cx) :
    (∫ ω, ∫ t in Icc a b,
        probeShellCutIntegrand S X X' j R Q 2 3 (ω, t) ∂volume ∂S.P)
      ≤ probeShellConst B Cx * B.Cf * (b - a) * Q ^ 3 * (1 + Real.log (1 / R)) := by
  classical
  have hinner_nonneg : ∀ t : ℝ, 0 ≤
      ∫ ω, probeShellCutIntegrand S X X' j R Q 2 3 (ω, t) ∂S.P := by
    intro t
    refine integral_nonneg ?_
    intro ω
    exact probeShellCutIntegrand_nonneg S X X' j R Q 2 3 (ω, t)
  have hbound : ∀ t ∈ Icc a b,
      (∫ ω, probeShellCutIntegrand S X X' j R Q 2 3 (ω, t) ∂S.P)
        ≤ probeShellConst B Cx * B.Cf * Q ^ 3 * (1 + Real.log (1 / R)) := by
    intro t ht
    rw [integral_probeShellCutIntegrand_eq_phaseDensity S X X' j R Q 2 3 (hsub ht)]
    exact integral_probeShellCutIntegrandPhase_le B (hsub ht) X X' hR hR1 hQlow hQ1 hCx
      (hXbdd t ht)
  rw [integral_probeShellCutIntegrand_swap S X X' j R Q 2 3 hab hR (by norm_num) hX hX']
  let K : ℝ := probeShellConst B Cx * B.Cf * Q ^ 3 * (1 + Real.log (1 / R))
  have hIccfin : volume (Icc a b) < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hmono := integral_mono_of_nonneg (μ := volume.restrict (Icc a b))
    (f := fun t : ℝ => ∫ ω,
      probeShellCutIntegrand S X X' j R Q 2 3 (ω, t) ∂S.P)
    (g := fun _ : ℝ => K)
    (Filter.Eventually.of_forall hinner_nonneg)
    (integrableOn_const hIccfin.ne)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hbound t ht)
  calc (∫ t in Icc a b, (∫ ω,
        probeShellCutIntegrand S X X' j R Q 2 3 (ω, t) ∂S.P) ∂volume)
      ≤ ∫ t in Icc a b, K ∂volume := hmono
    _ = K * volume.real (Icc a b) := by
        rw [setIntegral_const]
        simp
        ring
    _ = probeShellConst B Cx * B.Cf * (b - a) * Q ^ 3 * (1 + Real.log (1 / R)) := by
        rw [measureReal_def, Real.volume_Icc]
        have hsubval : (ENNReal.ofReal (b - a)).toReal = b - a :=
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab)
        rw [hsubval]
        unfold K
        ring

end CharacteristicSample

end Section1
end CoulombR3
