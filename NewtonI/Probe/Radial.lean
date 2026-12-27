import NewtonI.Probe.Sample
 
/-! Newton-I, §3.2. Adapted from CoulombR3.Section1.ProbeFubini.
The characteristics follow the attractive field. -/
open scoped BigOperators Classical ENNReal
open MeasureTheory ProbabilityTheory Set
open CoulombR3.Section1
namespace NewtonI
universe u
set_option maxHeartbeats 1500000

/-- **Bound on a nonnegative phase-space expectation by the Lebesgue integral.**
This is the usable form of `phaseDensity_apply_le` for arbitrary nonnegative observables. -/
lemma pull_integral_phaseDensity_le (B : NewtonBackground) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T)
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
lemma pull_phaseDensity_support_ae (B : NewtonBackground) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T) :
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
  simpa [Set.compl_ofPred, not_le] using hzero
noncomputable def pull_probeShellConst (B : NewtonBackground) (Cx : ℝ) : ℝ :=
  64 * B.C0 ^ 3 * max (unitBallVolumeR3 ^ 2) 1 *
    (2 + Real.log (2 * (Cx + B.C0)) / Real.log 2)

lemma pull_probeShell_log_bound (B : NewtonBackground) {Cx R a : ℝ}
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
lemma pull_integral_phaseDensity_inv_norm_cube_le
    (B : NewtonBackground) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T)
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
    pull_integral_phaseDensity_le B ht hg_nonneg hg_int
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
/-- **Radial `r⁻²` bound on a truncated phase-space expectation.** -/
lemma pull_integral_phaseDensity_inv_norm_sq_le
    (B : NewtonBackground) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T)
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
    pull_integral_phaseDensity_le B ht hg_nonneg hg_int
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

end NewtonI
