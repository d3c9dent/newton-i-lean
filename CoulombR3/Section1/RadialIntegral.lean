import CoulombR3.Section1.Defs

open MeasureTheory Set
open scoped BigOperators

namespace CoulombR3
namespace Section1

/-- Lebesgue volume of the unit ball in `R^3`, as a real number. -/
noncomputable def unitBallVolumeR3 : ℝ := (volume (Metric.ball (0 : R3) 1)).toReal

lemma volume_ball_R3 (x : R3) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (r ^ 3) * volume (Metric.ball (0 : R3) 1) := by
  rw [Measure.addHaar_ball volume x hr]
  simp

lemma volume_real_ball_R3 (x : R3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) = r ^ 3 * unitBallVolumeR3 := by
  rw [measureReal_def, volume_ball_R3 x hr]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl


lemma volume_real_closedBall_R3 (x : R3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) = r ^ 3 * unitBallVolumeR3 := by
  rw [Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume x r]
  exact volume_real_ball_R3 x hr

lemma unitBallVolumeR3_nonneg : 0 ≤ unitBallVolumeR3 := by
  unfold unitBallVolumeR3
  exact ENNReal.toReal_nonneg

/-- Pointwise dyadic domination for `r⁻³` on the annulus `s ≤ r ≤ R`. -/
private lemma dyadic_pointwise_cube (x : R3) {s R : ℝ} (hs : 0 < s) (hRs : s ≤ R)
    {y : R3} (hy : s ≤ ‖x - y‖) (hyR : ‖x - y‖ ≤ R) :
    (‖x - y‖ ^ 3)⁻¹ ≤
      ∑ j ∈ Finset.range (Nat.ceil (Real.logb 2 (R / s)) + 1),
        (((2 : ℝ) ^ j * s) ^ 3)⁻¹ *
          (if ‖x - y‖ < (2 : ℝ) ^ (j + 1) * s then (1 : ℝ) else 0) := by
  set r : ℝ := ‖x - y‖ with hr_def
  set J : ℕ := Nat.ceil (Real.logb 2 (R / s)) with hJ_def
  set k : ℕ := Nat.floor (Real.logb 2 (r / s)) with hk_def
  have hrpos : 0 < r := lt_of_lt_of_le hs hy
  have hRpos : 0 < R := lt_of_lt_of_le hs hRs
  have hrR : r ≤ R := hyR
  have hdivpos : 0 < r / s := div_pos hrpos hs
  have hle_rs : s ≤ r := hy
  have hlog_nonneg : 0 ≤ Real.logb 2 (r / s) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hs).mpr hle_rs)
  have hk_le_log : (k : ℝ) ≤ Real.logb 2 (r / s) := by
    rw [hk_def]
    exact Nat.floor_le hlog_nonneg
  have hlog_le_R : Real.logb 2 (r / s) ≤ Real.logb 2 (R / s) := by
    apply Real.logb_le_logb_of_le (by norm_num) hdivpos
    gcongr
  have hlog_le_J : Real.logb 2 (r / s) ≤ (J : ℝ) := by
    have h : Real.logb 2 (R / s) ≤ (J : ℝ) := by
      rw [hJ_def]
      exact Nat.le_ceil _
    exact hlog_le_R.trans h
  have hk_le_J : k ≤ J := by
    have h := Nat.floor_le_floor hlog_le_J
    simpa [hk_def, hJ_def] using h
  have hpow_r_le : r ≤ (2 : ℝ) ^ J * s := by
    have hlogb_le_rpow : r / s ≤ (2 : ℝ) ^ (J : ℝ) :=
      (Real.logb_le_iff_le_rpow (by norm_num) hdivpos).mp hlog_le_J
    have h' : r / s ≤ (2 : ℝ) ^ J := by
      simpa [Real.rpow_natCast] using hlogb_le_rpow
    exact (div_le_iff₀ hs).mp h'
  have hkpowS : (2 : ℝ) ^ k * s ≤ r := by
    have hlogb_k : (k : ℝ) ≤ Real.logb 2 (r / s) := hk_le_log
    have hk_le_r : (2 : ℝ) ^ k ≤ r / s := by
      have h := (Real.le_logb_iff_rpow_le (by norm_num) hdivpos).mp hlogb_k
      simpa [Real.rpow_natCast] using h
    exact (le_div_iff₀ hs).mp hk_le_r
  have hlt : r < (2 : ℝ) ^ (k + 1) * s := by
    have hlt_log : Real.logb 2 (r / s) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt_pow : r / s < (2 : ℝ) ^ ((k : ℝ) + 1) :=
      (Real.logb_lt_iff_lt_rpow (by norm_num) hdivpos).mp hlt_log
    have hpow : (2 : ℝ) ^ ((k : ℝ) + 1) = (2 : ℝ) ^ (k + 1) := by
      rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hpow] at hlt_pow
    exact (div_lt_iff₀ hs).mp hlt_pow
  have hinv : (r ^ 3)⁻¹ ≤ (((2 : ℝ) ^ k * s) ^ 3)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    exact pow_le_pow_left₀ (by positivity) hkpowS 3
  have hterm_eq :
      (((2 : ℝ) ^ k * s) ^ 3)⁻¹ * (if r < (2 : ℝ) ^ (k + 1) * s then (1 : ℝ) else 0)
        = (((2 : ℝ) ^ k * s) ^ 3)⁻¹ := by
    rw [if_pos hlt, mul_one]
  have hk_mem : k ∈ Finset.range (J + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_J)
  have hnonneg : ∀ j ∈ Finset.range (J + 1),
      0 ≤ (((2 : ℝ) ^ j * s) ^ 3)⁻¹ *
        (if r < (2 : ℝ) ^ (j + 1) * s then (1 : ℝ) else 0) := by
    intro j hj
    refine mul_nonneg (by positivity) ?_
    split_ifs <;> norm_num
  have hsingle := Finset.single_le_sum hnonneg hk_mem
  calc (r ^ 3)⁻¹ ≤ (((2 : ℝ) ^ k * s) ^ 3)⁻¹ := hinv
    _ = (((2 : ℝ) ^ k * s) ^ 3)⁻¹ *
          (if r < (2 : ℝ) ^ (k + 1) * s then (1 : ℝ) else 0) := hterm_eq.symm
    _ ≤ ∑ j ∈ Finset.range (J + 1),
          (((2 : ℝ) ^ j * s) ^ 3)⁻¹ *
            (if r < (2 : ℝ) ^ (j + 1) * s then (1 : ℝ) else 0) := hsingle

/-- Pointwise dyadic domination for `r⁻²` on the annulus `s ≤ r ≤ R`. -/
private lemma dyadic_pointwise_sq (x : R3) {s R : ℝ} (hs : 0 < s) (hRs : s ≤ R)
    {y : R3} (hy : s ≤ ‖x - y‖) (hyR : ‖x - y‖ ≤ R) :
    (‖x - y‖ ^ 2)⁻¹ ≤
      ∑ j ∈ Finset.range (Nat.ceil (Real.logb 2 (R / s)) + 1),
        (((2 : ℝ) ^ j * s) ^ 2)⁻¹ *
          (if ‖x - y‖ < (2 : ℝ) ^ (j + 1) * s then (1 : ℝ) else 0) := by
  set r : ℝ := ‖x - y‖ with hr_def
  set J : ℕ := Nat.ceil (Real.logb 2 (R / s)) with hJ_def
  set k : ℕ := Nat.floor (Real.logb 2 (r / s)) with hk_def
  have hrpos : 0 < r := lt_of_lt_of_le hs hy
  have hRpos : 0 < R := lt_of_lt_of_le hs hRs
  have hrR : r ≤ R := hyR
  have hdivpos : 0 < r / s := div_pos hrpos hs
  have hle_rs : s ≤ r := hy
  have hlog_nonneg : 0 ≤ Real.logb 2 (r / s) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hs).mpr hle_rs)
  have hk_le_log : (k : ℝ) ≤ Real.logb 2 (r / s) := by
    rw [hk_def]
    exact Nat.floor_le hlog_nonneg
  have hlog_le_R : Real.logb 2 (r / s) ≤ Real.logb 2 (R / s) := by
    apply Real.logb_le_logb_of_le (by norm_num) hdivpos
    gcongr
  have hlog_le_J : Real.logb 2 (r / s) ≤ (J : ℝ) := by
    have h : Real.logb 2 (R / s) ≤ (J : ℝ) := by
      rw [hJ_def]
      exact Nat.le_ceil _
    exact hlog_le_R.trans h
  have hk_le_J : k ≤ J := by
    have h := Nat.floor_le_floor hlog_le_J
    simpa [hk_def, hJ_def] using h
  have hkpowS : (2 : ℝ) ^ k * s ≤ r := by
    have hk_le_r : (2 : ℝ) ^ k ≤ r / s := by
      have h := (Real.le_logb_iff_rpow_le (by norm_num) hdivpos).mp hk_le_log
      simpa [Real.rpow_natCast] using h
    exact (le_div_iff₀ hs).mp hk_le_r
  have hlt : r < (2 : ℝ) ^ (k + 1) * s := by
    have hlt_log : Real.logb 2 (r / s) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt_pow : r / s < (2 : ℝ) ^ ((k : ℝ) + 1) :=
      (Real.logb_lt_iff_lt_rpow (by norm_num) hdivpos).mp hlt_log
    have hpow : (2 : ℝ) ^ ((k : ℝ) + 1) = (2 : ℝ) ^ (k + 1) := by
      rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hpow] at hlt_pow
    exact (div_lt_iff₀ hs).mp hlt_pow
  have hinv : (r ^ 2)⁻¹ ≤ (((2 : ℝ) ^ k * s) ^ 2)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    exact pow_le_pow_left₀ (by positivity) hkpowS 2
  have hterm_eq :
      (((2 : ℝ) ^ k * s) ^ 2)⁻¹ * (if r < (2 : ℝ) ^ (k + 1) * s then (1 : ℝ) else 0)
        = (((2 : ℝ) ^ k * s) ^ 2)⁻¹ := by
    rw [if_pos hlt, mul_one]
  have hk_mem : k ∈ Finset.range (J + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_J)
  have hnonneg : ∀ j ∈ Finset.range (J + 1),
      0 ≤ (((2 : ℝ) ^ j * s) ^ 2)⁻¹ *
        (if r < (2 : ℝ) ^ (j + 1) * s then (1 : ℝ) else 0) := by
    intro j hj
    refine mul_nonneg (by positivity) ?_
    split_ifs <;> norm_num
  have hsingle := Finset.single_le_sum hnonneg hk_mem
  calc (r ^ 2)⁻¹ ≤ (((2 : ℝ) ^ k * s) ^ 2)⁻¹ := hinv
    _ = (((2 : ℝ) ^ k * s) ^ 2)⁻¹ *
          (if r < (2 : ℝ) ^ (k + 1) * s then (1 : ℝ) else 0) := hterm_eq.symm
    _ ≤ ∑ j ∈ Finset.range (J + 1),
          (((2 : ℝ) ^ j * s) ^ 2)⁻¹ *
            (if r < (2 : ℝ) ^ (j + 1) * s then (1 : ℝ) else 0) := hsingle

/-- Integrability of `y ↦ (‖x-y‖^3)⁻¹` on the annulus `s ≤ ‖x-y‖ ≤ R`. -/
lemma integrableOn_inv_norm_cube_annulus (x : R3) {s R : ℝ} (hs : 0 < s) :
    IntegrableOn (fun y : R3 => (‖x - y‖ ^ 3)⁻¹)
      {y : R3 | s ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R} volume := by
  have hcont : Continuous (fun y : R3 => ‖x - y‖) := by fun_prop
  have hDmeas : MeasurableSet {y : R3 | s ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R} :=
    (measurableSet_le measurable_const hcont.measurable).inter
      (measurableSet_le hcont.measurable measurable_const)
  have hfin : volume {y : R3 | s ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R} < ⊤ := by
    refine (measure_mono ?_).trans_lt (measure_ball_lt_top (x := x) (r := R + 1))
    intro y hy
    have h1 : ‖x - y‖ < R + 1 := by
      have h2 : ‖x - y‖ ≤ R := hy.2
      linarith
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using h1
  have hmeas : Measurable (fun y : R3 => (‖x - y‖ ^ 3)⁻¹) := by
    have h : Measurable (fun y : R3 => ‖x - y‖) := hcont.measurable
    exact (h.pow_const 3).inv
  refine IntegrableOn.of_bound hfin hmeas.aestronglyMeasurable (s ^ 3)⁻¹ ?_
  filter_upwards [ae_restrict_mem hDmeas] with y hy
  have hrpos : 0 < ‖x - y‖ := lt_of_lt_of_le hs hy.1
  have hg_nonneg : 0 ≤ (‖x - y‖ ^ 3)⁻¹ := by positivity
  rw [Real.norm_of_nonneg hg_nonneg]
  refine inv_anti₀ (by positivity) ?_
  exact pow_le_pow_left₀ (by positivity) hy.1 3

/-- Integrability of `y ↦ (‖x-y‖^2)⁻¹` on the annulus `s ≤ ‖x-y‖ ≤ R`. -/
lemma integrableOn_inv_norm_sq_annulus (x : R3) {s R : ℝ} (hs : 0 < s) :
    IntegrableOn (fun y : R3 => (‖x - y‖ ^ 2)⁻¹)
      {y : R3 | s ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R} volume := by
  have hcont : Continuous (fun y : R3 => ‖x - y‖) := by fun_prop
  have hDmeas : MeasurableSet {y : R3 | s ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R} :=
    (measurableSet_le measurable_const hcont.measurable).inter
      (measurableSet_le hcont.measurable measurable_const)
  have hfin : volume {y : R3 | s ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R} < ⊤ := by
    refine (measure_mono ?_).trans_lt (measure_ball_lt_top (x := x) (r := R + 1))
    intro y hy
    have h1 : ‖x - y‖ < R + 1 := by
      have h2 : ‖x - y‖ ≤ R := hy.2
      linarith
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using h1
  have hmeas : Measurable (fun y : R3 => (‖x - y‖ ^ 2)⁻¹) := by
    have h : Measurable (fun y : R3 => ‖x - y‖) := hcont.measurable
    exact (h.pow_const 2).inv
  refine IntegrableOn.of_bound hfin hmeas.aestronglyMeasurable (s ^ 2)⁻¹ ?_
  filter_upwards [ae_restrict_mem hDmeas] with y hy
  have hrpos : 0 < ‖x - y‖ := lt_of_lt_of_le hs hy.1
  have hg_nonneg : 0 ≤ (‖x - y‖ ^ 2)⁻¹ := by positivity
  rw [Real.norm_of_nonneg hg_nonneg]
  refine inv_anti₀ (by positivity) ?_
  exact pow_le_pow_left₀ (by positivity) hy.1 2


lemma measurableSet_annulus (x : R3) (s R : ℝ) :
    MeasurableSet {y : R3 | s ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R} := by
  have hcont : Continuous (fun y : R3 => ‖x - y‖) := by fun_prop
  exact (measurableSet_le measurable_const hcont.measurable).inter
    (measurableSet_le hcont.measurable measurable_const)

lemma volume_annulus_lt_top (x : R3) (s R : ℝ) :
    volume {y : R3 | s ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R} < ⊤ := by
  refine (measure_mono ?_).trans_lt (measure_ball_lt_top (x := x) (r := R + 1))
  intro y hy
  have h1 : ‖x - y‖ < R + 1 := by
    have h2 : ‖x - y‖ ≤ R := hy.2
    linarith
  simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using h1

/-- **Dyadic bound for the `r⁻³` integral on the annulus `s ≤ r ≤ R`.** -/
theorem setIntegral_inv_norm_cube_le (x : R3) {s R : ℝ} (hs : 0 < s) (hRs : s ≤ R) :
    (∫ y in {y : R3 | s ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R}, (‖x - y‖ ^ 3)⁻¹ ∂volume)
      ≤ 8 * unitBallVolumeR3 * (Nat.ceil (Real.logb 2 (R / s)) + 1) := by
  classical
  set J : ℕ := Nat.ceil (Real.logb 2 (R / s)) with hJ_def
  let D : Set R3 := {y : R3 | s ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R}
  let A : ℕ → Set R3 := fun j => {y : R3 | ‖x - y‖ < (2 : ℝ) ^ (j + 1) * s}
  let c : ℕ → ℝ := fun j => (((2 : ℝ) ^ j * s) ^ 3)⁻¹
  let F : R3 → ℝ := fun y =>
    ∑ j ∈ Finset.range (J + 1), c j * (A j).indicator (fun _ => (1 : ℝ)) y
  have hDmeas : MeasurableSet D := measurableSet_annulus x s R
  have hDfin : volume D < ⊤ := volume_annulus_lt_top x s R
  have hAmeas : ∀ j, MeasurableSet (A j) := by
    intro j
    have hcont : Continuous (fun y : R3 => ‖x - y‖) := by fun_prop
    exact measurableSet_lt hcont.measurable measurable_const
  have hg_int : IntegrableOn (fun y : R3 => (‖x - y‖ ^ 3)⁻¹) D volume :=
    integrableOn_inv_norm_cube_annulus x hs
  have hF_int : IntegrableOn F D volume := by
    refine IntegrableOn.of_bound hDfin ?_ (∑ j ∈ Finset.range (J + 1), c j) ?_
    · exact (Finset.measurable_sum (Finset.range (J + 1)) fun j _ =>
        measurable_const.mul ((measurable_const (a := (1 : ℝ))).indicator
          (hAmeas j))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hDmeas] with y hy
      have hcj : ∀ j, 0 ≤ c j := fun j => by positivity
      calc ‖F y‖ ≤ ∑ j ∈ Finset.range (J + 1),
            ‖c j * (A j).indicator (fun _ => (1 : ℝ)) y‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (J + 1), c j := by
          apply Finset.sum_le_sum
          intro j hj
          by_cases hyA : y ∈ A j
          · simp [hyA, Real.norm_of_nonneg (hcj j)]
          · simp [hyA, hcj j]
  have hpoint : ∀ y ∈ D, (‖x - y‖ ^ 3)⁻¹ ≤ F y := by
    intro y hy
    have h := dyadic_pointwise_cube x hs hRs (y := y) hy.1 hy.2
    simpa [F, A, c, hJ_def, Set.indicator, mul_ite, mul_one, mul_zero] using h
  have hmono : (∫ y in D, (‖x - y‖ ^ 3)⁻¹ ∂volume) ≤ ∫ y in D, F y :=
    setIntegral_mono_on hg_int hF_int hDmeas hpoint
  have hF_expand : (∫ y in D, F y ∂volume) =
      ∑ j ∈ Finset.range (J + 1), c j * volume.real (D ∩ A j) := by
    simp only [F]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [integral_const_mul]
      congr 1
      rw [setIntegral_indicator (hAmeas j)]
      simp
    · intro j hj
      refine IntegrableOn.of_bound hDfin ?_ (c j) ?_
      · exact (measurable_const.mul
          (measurable_const.indicator (hAmeas j))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hDmeas] with y hy
        by_cases hyA : y ∈ A j
        · simp [hyA, Real.norm_of_nonneg (show 0 ≤ c j by positivity)]
        · simp [hyA, show 0 ≤ c j by positivity]
  have hterm_le : ∀ j ∈ Finset.range (J + 1),
      c j * volume.real (D ∩ A j) ≤
        c j * (((2 : ℝ) ^ (j + 1) * s) ^ 3 * unitBallVolumeR3) := by
    intro j hj
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : D ∩ A j ⊆ Metric.ball x ((2 : ℝ) ^ (j + 1) * s) := by
      intro y hy
      have h1 : ‖x - y‖ < (2 : ℝ) ^ (j + 1) * s := hy.2
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using h1
    have hle := measureReal_mono hsub (ne_of_lt (measure_ball_lt_top (μ := volume)
      (x := x) (r := (2 : ℝ) ^ (j + 1) * s)))
    rwa [volume_real_ball_R3 x (by positivity)] at hle
  have hfactor : ∀ j, c j * (((2 : ℝ) ^ (j + 1) * s) ^ 3 * unitBallVolumeR3) =
      8 * unitBallVolumeR3 := by
    intro j
    have h8 : c j * (((2 : ℝ) ^ (j + 1) * s) ^ 3) = 8 := by
      have h2 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
        rw [pow_succ]; ring
      have hne2 : (2 : ℝ) ^ j ≠ 0 := (pow_pos (by norm_num) j).ne'
      have hsne : s ≠ 0 := hs.ne'
      simp only [c, h2]
      field_simp [hne2, hsne]
      ring
    calc c j * (((2 : ℝ) ^ (j + 1) * s) ^ 3 * unitBallVolumeR3)
        = (c j * (((2 : ℝ) ^ (j + 1) * s) ^ 3)) * unitBallVolumeR3 := by ring
      _ = 8 * unitBallVolumeR3 := by rw [h8]
  calc (∫ y in D, (‖x - y‖ ^ 3)⁻¹ ∂volume) ≤ ∫ y in D, F y := hmono
    _ = ∑ j ∈ Finset.range (J + 1), c j * volume.real (D ∩ A j) := hF_expand
    _ ≤ ∑ j ∈ Finset.range (J + 1),
          c j * (((2 : ℝ) ^ (j + 1) * s) ^ 3 * unitBallVolumeR3) :=
        Finset.sum_le_sum hterm_le
    _ = ∑ j ∈ Finset.range (J + 1), 8 * unitBallVolumeR3 := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hfactor j
    _ = 8 * unitBallVolumeR3 * (J + 1) := by
        simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_assoc, mul_comm]

/-- Natural-log form of the `r⁻³` dyadic bound. -/
theorem setIntegral_inv_norm_cube_le_log (x : R3) {s R : ℝ} (hs : 0 < s) (hRs : s ≤ R) :
    (∫ y in {y : R3 | s ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R}, (‖x - y‖ ^ 3)⁻¹ ∂volume)
      ≤ 8 * unitBallVolumeR3 * (2 + Real.log (R / s) / Real.log 2) := by
  have hlog_nonneg : 0 ≤ Real.logb 2 (R / s) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hs).mpr hRs)
  have hbound : ((Nat.ceil (Real.logb 2 (R / s)) : ℕ) : ℝ) + 1 ≤
      Real.log (R / s) / Real.log 2 + 2 := by
    have hlt := Nat.ceil_lt_add_one hlog_nonneg
    have hlog : Real.log (R / s) / Real.log 2 = Real.logb 2 (R / s) := Real.log_div_log
    rw [hlog]
    linarith
  have hV : 0 ≤ 8 * unitBallVolumeR3 := by
    have := unitBallVolumeR3_nonneg
    positivity
  calc (∫ y in {y : R3 | s ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R}, (‖x - y‖ ^ 3)⁻¹ ∂volume)
      ≤ 8 * unitBallVolumeR3 * (Nat.ceil (Real.logb 2 (R / s)) + 1) :=
        setIntegral_inv_norm_cube_le x hs hRs
    _ ≤ 8 * unitBallVolumeR3 * (2 + Real.log (R / s) / Real.log 2) := by
        apply mul_le_mul_of_nonneg_left _ hV
        linarith

/-- **Dyadic bound for the `r⁻²` integral on the annulus `s ≤ r ≤ R`.** -/
theorem setIntegral_inv_norm_sq_le (x : R3) {s R : ℝ} (hs : 0 < s) (hRs : s ≤ R) :
    (∫ y in {y : R3 | s ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R}, (‖x - y‖ ^ 2)⁻¹ ∂volume)
      ≤ 32 * unitBallVolumeR3 * R := by
  classical
  set J : ℕ := Nat.ceil (Real.logb 2 (R / s)) with hJ_def
  let D : Set R3 := {y : R3 | s ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R}
  let A : ℕ → Set R3 := fun j => {y : R3 | ‖x - y‖ < (2 : ℝ) ^ (j + 1) * s}
  let c : ℕ → ℝ := fun j => (((2 : ℝ) ^ j * s) ^ 2)⁻¹
  let F : R3 → ℝ := fun y =>
    ∑ j ∈ Finset.range (J + 1), c j * (A j).indicator (fun _ => (1 : ℝ)) y
  have hDmeas : MeasurableSet D := measurableSet_annulus x s R
  have hDfin : volume D < ⊤ := volume_annulus_lt_top x s R
  have hAmeas : ∀ j, MeasurableSet (A j) := by
    intro j
    have hcont : Continuous (fun y : R3 => ‖x - y‖) := by fun_prop
    exact measurableSet_lt hcont.measurable measurable_const
  have hg_int : IntegrableOn (fun y : R3 => (‖x - y‖ ^ 2)⁻¹) D volume :=
    integrableOn_inv_norm_sq_annulus x hs
  have hF_int : IntegrableOn F D volume := by
    refine IntegrableOn.of_bound hDfin ?_ (∑ j ∈ Finset.range (J + 1), c j) ?_
    · exact (Finset.measurable_sum (Finset.range (J + 1)) fun j _ =>
        measurable_const.mul ((measurable_const (a := (1 : ℝ))).indicator
          (hAmeas j))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hDmeas] with y hy
      have hcj : ∀ j, 0 ≤ c j := fun j => by positivity
      calc ‖F y‖ ≤ ∑ j ∈ Finset.range (J + 1),
            ‖c j * (A j).indicator (fun _ => (1 : ℝ)) y‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (J + 1), c j := by
          apply Finset.sum_le_sum
          intro j hj
          by_cases hyA : y ∈ A j
          · simp [hyA, Real.norm_of_nonneg (hcj j)]
          · simp [hyA, hcj j]
  have hpoint : ∀ y ∈ D, (‖x - y‖ ^ 2)⁻¹ ≤ F y := by
    intro y hy
    have h := dyadic_pointwise_sq x hs hRs (y := y) hy.1 hy.2
    simpa [F, A, c, hJ_def, Set.indicator, mul_ite, mul_one, mul_zero] using h
  have hmono : (∫ y in D, (‖x - y‖ ^ 2)⁻¹ ∂volume) ≤ ∫ y in D, F y :=
    setIntegral_mono_on hg_int hF_int hDmeas hpoint
  have hF_expand : (∫ y in D, F y ∂volume) =
      ∑ j ∈ Finset.range (J + 1), c j * volume.real (D ∩ A j) := by
    simp only [F]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [integral_const_mul]
      congr 1
      rw [setIntegral_indicator (hAmeas j)]
      simp
    · intro j hj
      refine IntegrableOn.of_bound hDfin ?_ (c j) ?_
      · exact (measurable_const.mul
          (measurable_const.indicator (hAmeas j))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hDmeas] with y hy
        by_cases hyA : y ∈ A j
        · simp [hyA, Real.norm_of_nonneg (show 0 ≤ c j by positivity)]
        · simp [hyA, show 0 ≤ c j by positivity]
  have hterm_le : ∀ j ∈ Finset.range (J + 1),
      c j * volume.real (D ∩ A j) ≤
        c j * (((2 : ℝ) ^ (j + 1) * s) ^ 3 * unitBallVolumeR3) := by
    intro j hj
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : D ∩ A j ⊆ Metric.ball x ((2 : ℝ) ^ (j + 1) * s) := by
      intro y hy
      have h1 : ‖x - y‖ < (2 : ℝ) ^ (j + 1) * s := hy.2
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using h1
    have hle := measureReal_mono hsub (ne_of_lt (measure_ball_lt_top (μ := volume)
      (x := x) (r := (2 : ℝ) ^ (j + 1) * s)))
    rwa [volume_real_ball_R3 x (by positivity)] at hle
  have hfactor : ∀ j, c j * (((2 : ℝ) ^ (j + 1) * s) ^ 3 * unitBallVolumeR3) =
      8 * unitBallVolumeR3 * ((2 : ℝ) ^ j * s) := by
    intro j
    have h8 : c j * (((2 : ℝ) ^ (j + 1) * s) ^ 3) = 8 * ((2 : ℝ) ^ j * s) := by
      have h2 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
        rw [pow_succ]; ring
      have hne2 : (2 : ℝ) ^ j ≠ 0 := (pow_pos (by norm_num) j).ne'
      have hsne : s ≠ 0 := hs.ne'
      simp only [c, h2]
      field_simp [hne2, hsne]
      ring
    calc c j * (((2 : ℝ) ^ (j + 1) * s) ^ 3 * unitBallVolumeR3)
        = (c j * (((2 : ℝ) ^ (j + 1) * s) ^ 3)) * unitBallVolumeR3 := by ring
      _ = (8 * ((2 : ℝ) ^ j * s)) * unitBallVolumeR3 := by rw [h8]
      _ = 8 * unitBallVolumeR3 * ((2 : ℝ) ^ j * s) := by ring
  have hgeom : ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ j * s)
      = s * ((2 : ℝ) ^ (J + 1) - 1) := by
    rw [← Finset.sum_mul, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    norm_num
    ring
  have hpow_bound : (2 : ℝ) ^ (J + 1) * s ≤ 4 * R := by
    have hRdiv : 0 < R / s := div_pos (lt_of_lt_of_le hs hRs) hs
    by_cases hJ0 : J = 0
    · rw [hJ0]
      norm_num
      linarith
    · have hJpos : 0 < J := Nat.pos_of_ne_zero hJ0
      have hlt_nat : J - 1 < J := Nat.sub_lt hJpos (by norm_num)
      have hlt : ((J - 1 : ℕ) : ℝ) < Real.logb 2 (R / s) := by
        have h := (Nat.lt_ceil (a := Real.logb 2 (R / s)) (n := J - 1)).mp ?_
        · exact h
        · simpa [hJ_def] using hlt_nat
      have hle : (2 : ℝ) ^ ((J - 1 : ℕ) : ℝ) ≤ R / s :=
        (Real.le_logb_iff_rpow_le (by norm_num) hRdiv).1 (le_of_lt hlt)
      have hle' : (2 : ℝ) ^ (J - 1) ≤ R / s := by
        simpa [Real.rpow_natCast] using hle
      have hmul : (2 : ℝ) ^ (J - 1) * s ≤ R := (le_div_iff₀ hs).mp hle'
      have hexp : J + 1 = (J - 1) + 2 := by omega
      rw [hexp, pow_add]
      norm_num
      calc (2 : ℝ) ^ (J - 1) * 4 * s = 4 * ((2 : ℝ) ^ (J - 1) * s) := by ring
        _ ≤ 4 * R := by gcongr
  have hV : 0 ≤ unitBallVolumeR3 := unitBallVolumeR3_nonneg
  calc (∫ y in D, (‖x - y‖ ^ 2)⁻¹ ∂volume) ≤ ∫ y in D, F y := hmono
    _ = ∑ j ∈ Finset.range (J + 1), c j * volume.real (D ∩ A j) := hF_expand
    _ ≤ ∑ j ∈ Finset.range (J + 1),
          c j * (((2 : ℝ) ^ (j + 1) * s) ^ 3 * unitBallVolumeR3) :=
        Finset.sum_le_sum hterm_le
    _ = ∑ j ∈ Finset.range (J + 1), 8 * unitBallVolumeR3 * ((2 : ℝ) ^ j * s) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hfactor j
    _ = 8 * unitBallVolumeR3 * (s * ((2 : ℝ) ^ (J + 1) - 1)) := by
        rw [← Finset.mul_sum, hgeom]
    _ ≤ 32 * unitBallVolumeR3 * R := by
        have h1 : s * ((2 : ℝ) ^ (J + 1) - 1) ≤ 4 * R := by
          have := hpow_bound
          nlinarith
        have h2 : 0 ≤ 8 * unitBallVolumeR3 := by positivity
        calc 8 * unitBallVolumeR3 * (s * ((2 : ℝ) ^ (J + 1) - 1))
            ≤ 8 * unitBallVolumeR3 * (4 * R) := by gcongr
          _ = 32 * unitBallVolumeR3 * R := by ring


/-- **Radial `r⁻³` bound for `y` in a ball of radius `C0`.**  The set is empty when
`s > ‖x‖ + C0`. -/
theorem setIntegral_inv_norm_cube_ball_le (x : R3) {C0 s : ℝ} (hs : 0 < s) (_hC0 : 0 ≤ C0)
    (hsR : s ≤ ‖x‖ + C0) :
    (∫ y in {y : R3 | s ≤ ‖x - y‖ ∧ ‖y‖ ≤ C0}, (‖x - y‖ ^ 3)⁻¹ ∂volume)
      ≤ 8 * unitBallVolumeR3 *
          (2 + Real.log ((‖x‖ + C0) / s) / Real.log 2) := by
  have hsub : {y : R3 | s ≤ ‖x - y‖ ∧ ‖y‖ ≤ C0} ⊆
      {y : R3 | s ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ ‖x‖ + C0} := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ ‖x‖ + C0 := by gcongr; exact hy.2
  have hmono : (∫ y in {y : R3 | s ≤ ‖x - y‖ ∧ ‖y‖ ≤ C0},
        (‖x - y‖ ^ 3)⁻¹ ∂volume)
      ≤ ∫ y in {y : R3 | s ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ ‖x‖ + C0},
          (‖x - y‖ ^ 3)⁻¹ ∂volume := by
    refine setIntegral_mono_set
      (integrableOn_inv_norm_cube_annulus x (R := ‖x‖ + C0) hs) ?_ ?_
    · filter_upwards with y
      positivity
    · filter_upwards with y hy
      exact hsub hy
  exact hmono.trans (setIntegral_inv_norm_cube_le_log x hs hsR)

/-- **Radial `r⁻²` bound for `y` in a ball of radius `C0`.** -/
theorem setIntegral_inv_norm_sq_ball_le (x : R3) {C0 s : ℝ} (hs : 0 < s) (_hC0 : 0 ≤ C0)
    (hsR : s ≤ ‖x‖ + C0) :
    (∫ y in {y : R3 | s ≤ ‖x - y‖ ∧ ‖y‖ ≤ C0}, (‖x - y‖ ^ 2)⁻¹ ∂volume)
      ≤ 32 * unitBallVolumeR3 * (‖x‖ + C0) := by
  have hsub : {y : R3 | s ≤ ‖x - y‖ ∧ ‖y‖ ≤ C0} ⊆
      {y : R3 | s ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ ‖x‖ + C0} := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ ‖x‖ + C0 := by gcongr; exact hy.2
  have hmono : (∫ y in {y : R3 | s ≤ ‖x - y‖ ∧ ‖y‖ ≤ C0},
        (‖x - y‖ ^ 2)⁻¹ ∂volume)
      ≤ ∫ y in {y : R3 | s ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ ‖x‖ + C0},
          (‖x - y‖ ^ 2)⁻¹ ∂volume := by
    refine setIntegral_mono_set
      (integrableOn_inv_norm_sq_annulus x (R := ‖x‖ + C0) hs) ?_ ?_
    · filter_upwards with y
      positivity
    · filter_upwards with y hy
      exact hsub hy
  exact hmono.trans (setIntegral_inv_norm_sq_le x hs hsR)

/-- Version of the `r⁻³` radial bound that is valid for all `s > 0`; the set is empty when
`s > ‖x‖ + C0`. -/
theorem setIntegral_inv_norm_cube_ball_le_max (x : R3) {C0 s : ℝ} (hs : 0 < s)
    (_hC0 : 0 ≤ C0) :
    (∫ y in {y : R3 | s ≤ ‖x - y‖ ∧ ‖y‖ ≤ C0}, (‖x - y‖ ^ 3)⁻¹ ∂volume)
      ≤ 8 * unitBallVolumeR3 *
          (2 + Real.log (max 1 ((‖x‖ + C0) / s)) / Real.log 2) := by
  by_cases hsR : s ≤ ‖x‖ + C0
  · have hmax : max 1 ((‖x‖ + C0) / s) = (‖x‖ + C0) / s := by
      rw [max_eq_right]
      exact (one_le_div hs).mpr hsR
    rw [hmax]
    exact setIntegral_inv_norm_cube_ball_le x hs _hC0 hsR
  · have hempty : {y : R3 | s ≤ ‖x - y‖ ∧ ‖y‖ ≤ C0} = ∅ := by
      ext y
      constructor
      · rintro ⟨h1, h2⟩
        have hle : ‖x - y‖ ≤ ‖x‖ + C0 := by
          calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
            _ ≤ ‖x‖ + C0 := by gcongr
        linarith
      · simp
    rw [hempty]
    simp only [setIntegral_empty]
    have hlog_nonneg : 0 ≤ Real.log (max 1 ((‖x‖ + C0) / s)) / Real.log 2 := by
      have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hmax1 : 1 ≤ max 1 ((‖x‖ + C0) / s) := le_max_left _ _
      have hlog : 0 ≤ Real.log (max 1 ((‖x‖ + C0) / s)) := Real.log_nonneg hmax1
      exact div_nonneg hlog hlog2pos.le
    have hV : 0 ≤ 8 * unitBallVolumeR3 := by
      have := unitBallVolumeR3_nonneg
      positivity
    exact mul_nonneg hV (by linarith)

end Section1
end CoulombR3
