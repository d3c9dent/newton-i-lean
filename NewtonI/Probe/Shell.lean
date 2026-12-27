import NewtonI.Probe.Phase
import NewtonI.Probe.Radial
 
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

lemma norm_probeShellCutIntegrandPhase_le (X X' : ℝ → R3) {R Q : ℝ} (hR : 0 < R)
    (t : ℝ) (z : PhasePoint) :
    ‖probeShellCutIntegrandPhase X X' R Q 2 3 t z‖ ≤ (2 / R) ^ 3 := by
  unfold probeShellCutIntegrandPhase probeCutIntegrandPhase
  by_cases hs : Q / 2 < probeB R X' (fun _ => z.2) t ∧
      probeB R X' (fun _ => z.2) t ≤ Q
  · rw [ite_eq_left hs]
    by_cases hc : probeD R X' (fun _ => z.2) t / 2 ≤ probeR X (fun _ => z.1) t
    · rw [ite_eq_left hc]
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
    · rw [ite_eq_right hc, norm_zero]
      positivity
  · rw [ite_eq_right hs, norm_zero]
    positivity


/-- **Fixed-time `b`-shell estimate, top shell `Q = 1`.** -/
lemma integral_probeShellCutIntegrandPhase_le_one
    (B : NewtonBackground) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T)
    (X X' : ℝ → R3) {R Cx : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hCx : 0 ≤ Cx) (hXbdd : ‖X t‖ ≤ Cx) :
    (∫ z, probeShellCutIntegrandPhase X X' R 1 2 3 t z ∂(phaseDensity (B.f t)))
      ≤ pull_probeShellConst B Cx * B.Cf * 1 ^ 3 * (1 + Real.log (1 / R)) := by
  classical
  have : IsProbabilityMeasure (phaseDensity (B.f t)) := B.hf_prob t ht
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
    filter_upwards [pull_phaseDensity_support_ae B ht] with z hzsupp
    by_cases hzE : z ∈ E0
    · have hgz : g z = (‖X t - z.1‖ ^ 3)⁻¹ := by simp [g, hzE]
      rw [hgz]
      unfold F probeShellCutIntegrandPhase probeCutIntegrandPhase
      by_cases hs : 1 / 2 < probeB R X' (fun _ => z.2) t ∧
          probeB R X' (fun _ => z.2) t ≤ 1
      · rw [ite_eq_left hs]
        by_cases hc : probeD R X' (fun _ => z.2) t / 2 ≤ probeR X (fun _ => z.1) t
        · rw [ite_eq_left hc]
          simp [probeR]
        · rw [ite_eq_right hc]
          positivity
      · rw [ite_eq_right hs]
        positivity
    · have hFzero : F z = 0 := by
        by_contra hne
        unfold F probeShellCutIntegrandPhase probeCutIntegrandPhase at hne
        by_cases hs : 1 / 2 < probeB R X' (fun _ => z.2) t ∧
            probeB R X' (fun _ => z.2) t ≤ 1
        · rw [ite_eq_left hs] at hne
          by_cases hc : probeD R X' (fun _ => z.2) t / 2 ≤ probeR X (fun _ => z.1) t
          · rw [ite_eq_left hc] at hne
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
          · rw [ite_eq_right hc] at hne
            exact hne rfl
        · rw [ite_eq_right hs] at hne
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
  have hphase := pull_integral_phaseDensity_inv_norm_cube_le B ht (X t) 0 (s := R / 2)
    (Q := B.C0) hs hC0pos hC0nn hsR
  have ha : 0 < (‖X t‖ + B.C0) / (R / 2) := by positivity
  have harg_eq : (‖X t‖ + B.C0) / (R / 2) = 2 * (‖X t‖ + B.C0) / R := by
    field_simp
  have harg_le : (‖X t‖ + B.C0) / (R / 2) ≤ 2 * (Cx + B.C0) / R := by
    rw [harg_eq]
    have h1 : 2 * (‖X t‖ + B.C0) ≤ 2 * (Cx + B.C0) := by linarith [hXbdd]
    exact div_le_div_of_nonneg_right h1 hR.le
  have hlog := pull_probeShell_log_bound B hR hR1 hCx ha harg_le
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
    _ ≤ pull_probeShellConst B Cx * B.Cf * 1 ^ 3 * (1 + Real.log (1 / R)) := by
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
            pull_probeShellConst B Cx := by
          unfold pull_probeShellConst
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
          _ = pull_probeShellConst B Cx := by unfold pull_probeShellConst; ring
        calc B.Cf * (64 * B.C0 ^ 3 * unitBallVolumeR3 ^ 2 *
              (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2)) *
                (1 + Real.log (1 / R))
            = (64 * B.C0 ^ 3 * unitBallVolumeR3 ^ 2 *
                (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2)) *
                (B.Cf * (1 + Real.log (1 / R))) := by ring
          _ ≤ pull_probeShellConst B Cx * (B.Cf * (1 + Real.log (1 / R))) := by
                exact mul_le_mul_of_nonneg_right hCV hnonneg
          _ = pull_probeShellConst B Cx * B.Cf * 1 ^ 3 * (1 + Real.log (1 / R)) := by ring



set_option maxHeartbeats 1000000 in
/-- **Fixed-time `b`-shell estimate, nontrivial shells `Q < 1`.** -/
lemma integral_probeShellCutIntegrandPhase_le_lt_one
    (B : NewtonBackground) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T)
    (X X' : ℝ → R3) {R Q Cx : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hQlow : Real.sqrt R ≤ Q) (hQ1 : Q < 1)
    (hCx : 0 ≤ Cx) (hXbdd : ‖X t‖ ≤ Cx) :
    (∫ z, probeShellCutIntegrandPhase X X' R Q 2 3 t z ∂(phaseDensity (B.f t)))
      ≤ pull_probeShellConst B Cx * B.Cf * Q ^ 3 * (1 + Real.log (1 / R)) := by
  classical
  have : IsProbabilityMeasure (phaseDensity (B.f t)) := B.hf_prob t ht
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
    filter_upwards [pull_phaseDensity_support_ae B ht] with z hzsupp
    by_cases hzE : z ∈ E1
    · have hgz : g z = (‖X t - z.1‖ ^ 3)⁻¹ := by simp [g, hzE]
      rw [hgz]
      unfold F probeShellCutIntegrandPhase probeCutIntegrandPhase
      by_cases hs : Q / 2 < probeB R X' (fun _ => z.2) t ∧
          probeB R X' (fun _ => z.2) t ≤ Q
      · rw [ite_eq_left hs]
        by_cases hc : probeD R X' (fun _ => z.2) t / 2 ≤ probeR X (fun _ => z.1) t
        · rw [ite_eq_left hc]
          simp [probeR]
        · rw [ite_eq_right hc]
          positivity
      · rw [ite_eq_right hs]
        positivity
    · have hFzero : F z = 0 := by
        by_contra hne
        unfold F probeShellCutIntegrandPhase probeCutIntegrandPhase at hne
        by_cases hs : Q / 2 < probeB R X' (fun _ => z.2) t ∧
            probeB R X' (fun _ => z.2) t ≤ Q
        · rw [ite_eq_left hs] at hne
          by_cases hc : probeD R X' (fun _ => z.2) t / 2 ≤ probeR X (fun _ => z.1) t
          · rw [ite_eq_left hc] at hne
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
          · rw [ite_eq_right hc] at hne
            exact hne rfl
        · rw [ite_eq_right hs] at hne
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
  have hphase := pull_integral_phaseDensity_inv_norm_cube_le B ht (X t) (X' t)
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
  have hlog := pull_probeShell_log_bound B hR hR1 hCx ha harg_le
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
    _ ≤ pull_probeShellConst B Cx * B.Cf * Q ^ 3 * (1 + Real.log (1 / R)) := by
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
            pull_probeShellConst B Cx * Q ^ 3 := by
          unfold pull_probeShellConst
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
            _ = (pull_probeShellConst B Cx) * Q ^ 3 := by
                unfold pull_probeShellConst
                ring
        calc B.Cf * (64 * Q ^ 3 * unitBallVolumeR3 ^ 2 *
              (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2)) *
                (1 + Real.log (1 / R))
            = (64 * Q ^ 3 * unitBallVolumeR3 ^ 2 *
                (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2)) *
                (B.Cf * (1 + Real.log (1 / R))) := by ring
          _ ≤ (pull_probeShellConst B Cx * Q ^ 3) *
                (B.Cf * (1 + Real.log (1 / R))) := by
                exact mul_le_mul_of_nonneg_right hCV hnonneg
          _ = pull_probeShellConst B Cx * B.Cf * Q ^ 3 * (1 + Real.log (1 / R)) := by ring


/-- **Fixed-time `b`-shell estimate in the needed `Q` range `√R ≤ Q ≤ 1`.** -/
lemma integral_probeShellCutIntegrandPhase_le
    (B : NewtonBackground) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T)
    (X X' : ℝ → R3) {R Q Cx : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hQlow : Real.sqrt R ≤ Q) (hQ1 : Q ≤ 1)
    (hCx : 0 ≤ Cx) (hXbdd : ‖X t‖ ≤ Cx) :
    (∫ z, probeShellCutIntegrandPhase X X' R Q 2 3 t z ∂(phaseDensity (B.f t)))
      ≤ pull_probeShellConst B Cx * B.Cf * Q ^ 3 * (1 + Real.log (1 / R)) := by
  rcases lt_or_eq_of_le hQ1 with hlt | heq
  · exact integral_probeShellCutIntegrandPhase_le_lt_one B ht X X' hR hR1 hQlow hlt hCx hXbdd
  · subst heq
    simpa using integral_probeShellCutIntegrandPhase_le_one B ht X X' hR hR1 hCx hXbdd


/-- **Time-integrated `b`-shell expectation bound.**  The cutoff is `d/2 ≤ r` (embedded in
`probeShellCutIntegrand`), and the bound is `O(h * Q^3 * log(1/R))`; in the application
`R ≥ N^{-1/2}`, so `log(1/R) = O(log N)`. -/
theorem integral_probeShellCutIntegrand_le
    (B : NewtonBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    {R Q a b Cx : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hQlow : Real.sqrt R ≤ Q) (hQ1 : Q ≤ 1)
    (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b))
    (hCx : 0 ≤ Cx) (hXbdd : ∀ t ∈ Icc a b, ‖X t‖ ≤ Cx) :
    (∫ ω, ∫ t in Icc a b,
        probeShellCutIntegrand S X X' j R Q 2 3 (ω, t) ∂volume ∂S.P)
      ≤ pull_probeShellConst B Cx * B.Cf * (b - a) * Q ^ 3 * (1 + Real.log (1 / R)) := by
  classical
  have hinner_nonneg : ∀ t : ℝ, 0 ≤
      ∫ ω, probeShellCutIntegrand S X X' j R Q 2 3 (ω, t) ∂S.P := by
    intro t
    refine integral_nonneg ?_
    intro ω
    exact probeShellCutIntegrand_nonneg S X X' j R Q 2 3 (ω, t)
  have hbound : ∀ t ∈ Icc a b,
      (∫ ω, probeShellCutIntegrand S X X' j R Q 2 3 (ω, t) ∂S.P)
        ≤ pull_probeShellConst B Cx * B.Cf * Q ^ 3 * (1 + Real.log (1 / R)) := by
    intro t ht
    rw [integral_probeShellCutIntegrand_eq_phaseDensity S X X' j R Q 2 3 (hsub ht)]
    exact integral_probeShellCutIntegrandPhase_le B (hsub ht) X X' hR hR1 hQlow hQ1 hCx
      (hXbdd t ht)
  rw [integral_probeShellCutIntegrand_swap S X X' j R Q 2 3 hab hR (by norm_num) hX hX']
  let K : ℝ := pull_probeShellConst B Cx * B.Cf * Q ^ 3 * (1 + Real.log (1 / R))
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
    _ = pull_probeShellConst B Cx * B.Cf * (b - a) * Q ^ 3 * (1 + Real.log (1 / R)) := by
        rw [measureReal_def, Real.volume_Icc]
        have hsubval : (ENNReal.ofReal (b - a)).toReal = b - a :=
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab)
        rw [hsubval]
        unfold K
        ring

end NewtonSample

end NewtonI
