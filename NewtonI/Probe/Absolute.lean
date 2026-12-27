import NewtonI.Probe.Variables
 
/-! Newton-I, §3.2. Adapted from CoulombR3.Section1.ProbeConcentration.
The characteristics follow the attractive field. -/
open scoped BigOperators Classical ENNReal
open MeasureTheory ProbabilityTheory Set
open CoulombR3.Section1
namespace NewtonI
universe u
set_option maxHeartbeats 1500000

open CoulombR3.Section1.Prob
/-- The singular integral over the smaller domain `{r ≥ d}` is at most the integral over the
larger domain `{r ≥ d/2}` used in the Step 2 variance estimates. -/
lemma pull_probeSingularIntegral_le_raw_half
    {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R : ℝ) (ν : ℕ)
    {a b : ℝ} (hR0 : 0 < R) (_hR1 : R ≤ 1)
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
    have : IsFiniteMeasure (volume.restrict D2) := by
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
lemma pull_probeAVar_eq_cutIntegral
    {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R : ℝ)
    {a b : ℝ} (hR : 0 < R) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) (ω : Ω) :
    pull_probeAVar B X X' R (Icc a b) (S.Z j ω) =
      ∫ t in Icc a b, NewtonSample.probeCutIntegrand S (extendByZero X a b)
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
  have hcut : ∀ t ∈ Icc a b, NewtonSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t) =
      if d t / 2 ≤ r t then f t else 0 := by
    intro t ht
    have hXe_eq : Xe t = X t := extendByZero_eq (X := X) ht
    have hX'e_eq : X'e t = X' t := extendByZero_eq (X := X') ht
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t = probeR X (fun u => S.Y j u ω) t :=
      probeR_congr_point hXe_eq
    have hD_eq : probeD R X'e (fun u => S.U j u ω) t =
        probeD R X' (fun u => S.U j u ω) t := probeD_congr_point hX'e_eq
    simp [NewtonSample.probeCutIntegrand, r, d, f, hR_eq, hD_eq]
  have h1 : (∫ t in Icc a b, NewtonSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t)) =
      ∫ t in D, f t := by
    rw [← integral_indicator measurableSet_Icc]
    have hcongr : (Icc a b).indicator (fun t =>
          NewtonSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t)) = D.indicator f := by
      funext t
      by_cases ht : t ∈ Icc a b
      · by_cases hc : d t / 2 ≤ r t
        · simp [D, ht, hc, hcut t ht]
        · simp [D, ht, hc, hcut t ht]
      · simp [D, ht]
    rw [hcongr, integral_indicator hDmeas]
  have h3 : pull_probeAVar B X X' R (Icc a b) (S.Z j ω) = ∫ t in D, f t := by
    simp [pull_probeAVar, probeRawIntegral, NewtonSample.Y, NewtonSample.U, D, r, d, f]
  exact h3.trans h1.symm

lemma pull_probeRawIntegral_eq_cutIntegral
    {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N) (R : ℝ) (ν : ℕ)
    {a b : ℝ} (hR : 0 < R) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) (ω : Ω) :
    probeRawIntegral X (fun u => S.Y j u ω)
      (Icc a b ∩ {t | probeD R X' (fun u => S.U j u ω) t / 2 ≤
        probeR X (fun u => S.Y j u ω) t}) ν =
      ∫ t in Icc a b, NewtonSample.probeCutIntegrand S (extendByZero X a b)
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
  have hcut : ∀ t ∈ Icc a b, NewtonSample.probeCutIntegrand S Xe X'e j R 2 ν (ω, t) =
      if d t / 2 ≤ r t then f t else 0 := by
    intro t ht
    have hXe_eq : Xe t = X t := extendByZero_eq (X := X) ht
    have hX'e_eq : X'e t = X' t := extendByZero_eq (X := X') ht
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t = probeR X (fun u => S.Y j u ω) t :=
      probeR_congr_point hXe_eq
    have hD_eq : probeD R X'e (fun u => S.U j u ω) t =
        probeD R X' (fun u => S.U j u ω) t := probeD_congr_point hX'e_eq
    simp [NewtonSample.probeCutIntegrand, r, d, f, hR_eq, hD_eq]
  have h1 : (∫ t in Icc a b, NewtonSample.probeCutIntegrand S Xe X'e j R 2 ν (ω, t)) =
      ∫ t in D, f t := by
    rw [← integral_indicator measurableSet_Icc]
    have hcongr : (Icc a b).indicator (fun t =>
          NewtonSample.probeCutIntegrand S Xe X'e j R 2 ν (ω, t)) = D.indicator f := by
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
    simp [probeRawIntegral, NewtonSample.Y, NewtonSample.U, D, r, d, f]
  exact h3.trans h1.symm

lemma pull_ae_mem_support_phaseDensity (B : NewtonBackground) {t : ℝ}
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
  simpa [support, Set.compl_ofPred, not_le] using hzero

set_option maxHeartbeats 1200000 in
/-- The one-time `r^{-2}` expectation of the cut integrand is bounded by a radial constant. -/
lemma pull_probeCutIntegrandPhase_sq_integral_le
    (B : NewtonBackground) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T)
    (X X' : ℝ → R3) (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) :
    (∫ z, NewtonSample.probeCutIntegrandPhase X X' R 2 2 t z
        ∂(phaseDensity (B.f t)))
      ≤ B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) *
          (32 * unitBallVolumeR3 * (‖X t‖ + B.C0)) := by
  classical
  have : IsProbabilityMeasure (phaseDensity (B.f t)) := B.hf_prob t ht
  let x : R3 := X t
  let Ebig : Set PhasePoint := {z : PhasePoint | R / 2 ≤ ‖x - z.1‖ ∧
    ‖z.1‖ ≤ B.C0 ∧ ‖z.2‖ ≤ B.C0}
  let g : PhasePoint → ℝ := NewtonSample.probeCutIntegrandPhase X X' R 2 2 t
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
  have hg_meas : Measurable g := NewtonSample.measurable_probeCutIntegrandPhase X X' R 2 2 t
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
          simp only [g, NewtonSample.probeCutIntegrandPhase]
          rw [ite_eq_left hcond]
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
          simp only [g, NewtonSample.probeCutIntegrandPhase]
          rw [ite_eq_right hcond]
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
          simp only [g, NewtonSample.probeCutIntegrandPhase]
          rw [ite_eq_left hcond]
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
          simp only [g, NewtonSample.probeCutIntegrandPhase]
          rw [ite_eq_right hcond]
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
    filter_upwards [pull_ae_mem_support_phaseDensity B ht] with z hz
    simp [h, hz]
  have hmono : (∫ z, h z ∂(phaseDensity (B.f t))) ≤
      ∫ z, Ebig.indicator (fun z : PhasePoint => (‖x - z.1‖ ^ 2)⁻¹) z
        ∂(phaseDensity (B.f t)) :=
    integral_mono hh_int hrhs_int hpoint
  have hsR : R / 2 ≤ ‖x‖ + B.C0 := by
    have h0 : (0 : ℝ) ≤ ‖x‖ := norm_nonneg _
    have hC : (1 : ℝ) ≤ B.C0 := B.hC0
    linarith
  have hrad := pull_integral_phaseDensity_inv_norm_sq_le B ht x 0 (C0 := B.C0) (Q := B.C0)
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

end NewtonI
