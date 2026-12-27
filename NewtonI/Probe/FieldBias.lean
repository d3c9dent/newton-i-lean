import NewtonI.Probe.Absolute
 
/-! Newton-I, §3.2. Adapted from CoulombR3.Section1.ProbeConcentration.
The characteristics follow the attractive field. -/
open scoped BigOperators Classical ENNReal
open MeasureTheory ProbabilityTheory Set
open CoulombR3.Section1
namespace NewtonI
universe u
set_option maxHeartbeats 1500000

open CoulombR3.Section1.Prob
/-- **Pointwise-in-time omitted-ball error** for the truncated field integral:
`‖∫ probeFieldCutIntegrandPhase d(f_t) - E(t, X(t))‖ ≤ C * R`. -/
lemma pull_norm_integral_probeFieldCutIntegrandPhase_sub_E_le
    (B : NewtonBackground) (X X' : ℝ → R3) {R t : ℝ}
    (hR0 : 0 < R) (hR1 : R ≤ 1) (ht : t ∈ Icc (0 : ℝ) B.T) :
    ‖(∫ z : PhasePoint, NewtonSample.probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t))) -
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
      (∫ z : PhasePoint, NewtonSample.probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t))) =
        ∫ z : PhasePoint, B.f t z • NewtonSample.probeFieldCutIntegrandPhase X X' R t z ∂volume := by
    unfold phaseDensity
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun z => ENNReal.ofReal (B.f t z))
      (ENNReal.measurable_ofReal.comp (B.hf_meas t))
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (B.hf_nonneg t ht z)]
  -- Identify the difference as `- ∫_{Omit} f(t, z) • K(X t - z.1)`.
  have hsub_pt : ∀ z : PhasePoint,
      B.f t z • NewtonSample.probeFieldCutIntegrandPhase X X' R t z - B.f t z • gravity (X t - z.1) =
        -(Omit.indicator (fun z => B.f t z • gravity (X t - z.1)) z) := by
    intro z
    by_cases h : probeD R X' (fun _ => z.2) t ≤ ‖X t - z.1‖
    · have hnot : z ∉ Omit := by simp [Omit, not_lt.mpr h]
      simp [NewtonSample.probeFieldCutIntegrandPhase, probeR, h, hnot]
    · have hlt : z ∈ Omit := by simp [Omit, lt_of_not_ge h]
      simp [NewtonSample.probeFieldCutIntegrandPhase, probeR, h, hlt]
  have hcut_int : Integrable (fun z : PhasePoint =>
      B.f t z • NewtonSample.probeFieldCutIntegrandPhase X X' R t z) volume := by
    have heq : (fun z : PhasePoint => B.f t z • NewtonSample.probeFieldCutIntegrandPhase X X' R t z) =
        Omitᶜ.indicator (fun z => B.f t z • gravity (X t - z.1)) := by
      funext z
      by_cases h : probeD R X' (fun _ => z.2) t ≤ ‖X t - z.1‖
      · have hmem : z ∈ Omitᶜ := by simp [Omit, not_lt.mpr h]
        simp [NewtonSample.probeFieldCutIntegrandPhase, probeR, h, hmem]
      · have hnot : z ∉ Omitᶜ := by simp [Omit, lt_of_not_ge h]
        simp [NewtonSample.probeFieldCutIntegrandPhase, probeR, h, hnot]
    rw [heq]
    exact hE_int.indicator hOmit_meas.compl
  have hdiff_eq :
      (∫ z : PhasePoint, NewtonSample.probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t))) -
          B.E t (X t) =
        -∫ z : PhasePoint, Omit.indicator (fun z => B.f t z • gravity (X t - z.1)) z ∂volume := by
    rw [hphase_eq, hE_eq, ← integral_sub hcut_int hE_int, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall hsub_pt)
  have hnorm_K : ∀ y : R3, ‖gravity y‖ = (‖y‖ ^ 2)⁻¹ := norm_gravity
  have hnorm_le :
      ‖(∫ z : PhasePoint, NewtonSample.probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t))) -
          B.E t (X t)‖ ≤
        ∫ z : PhasePoint, Omit.indicator (fun z => B.f t z * (‖X t - z.1‖ ^ 2)⁻¹) z ∂volume := by
    rw [hdiff_eq, norm_neg]
    calc ‖∫ z : PhasePoint, Omit.indicator (fun z => B.f t z • gravity (X t - z.1)) z ∂volume‖
        ≤ ∫ z : PhasePoint, ‖Omit.indicator (fun z => B.f t z • gravity (X t - z.1)) z‖ ∂volume :=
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
        fun z => ‖Omit.indicator (fun z => B.f t z • gravity (X t - z.1)) z‖ := by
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
  calc ‖(∫ z : PhasePoint, NewtonSample.probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t))) -
          B.E t (X t)‖
      ≤ ∫ z : PhasePoint, Omit.indicator (fun z => B.f t z * (‖X t - z.1‖ ^ 2)⁻¹) z ∂volume := hnorm_le
    _ = ∫ u : R3, (∫ y : R3,
          Omit.indicator (fun z => B.f t z * (‖X t - z.1‖ ^ 2)⁻¹) (y, u) ∂volume) ∂volume := hfubini
    _ ≤ 64 * B.Cf * unitBallVolumeR3 *
          ∫ u in Metric.closedBall (0 : R3) B.C0, probeD R X' (fun _ => u) t ∂volume := houter_le
    _ ≤ 64 * B.Cf * unitBallVolumeR3 * ((33 + B.C0 ^ 3) * unitBallVolumeR3 * R) :=
          mul_le_mul_of_nonneg_left hD_cb_le (by positivity)
    _ = 64 * B.Cf * (33 + B.C0 ^ 3) * unitBallVolumeR3 ^ 2 * R := by ring

end NewtonI
