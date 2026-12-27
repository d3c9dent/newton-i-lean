import NewtonI.TV.Blocks

/-! An event test for one block. The logarithm occurs only in a scalar
inequality, so no absolute-continuity condition on the target density
enters the event test. -/
open MeasureTheory Set Function Filter
open scoped ENNReal Classical
namespace NewtonI.Blocks
noncomputable section
set_option maxHeartbeats 700000

lemma exp_quad {d : ℝ} (hd : |d| ≤ 1/2) :
    Real.exp (d - 2*d^2) ≤ 1 + d := by
  have h0 : 0 < 1 + d := by linarith [(abs_le.mp hd).1]
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr h0)
  rw [Real.log_inv] at hl
  have hq : d - 2*d^2 ≤ 1 - (1+d)⁻¹ := by
    field_simp
    nlinarith [mul_nonneg (sq_nonneg d) (show 0 ≤ 1 + 2*d by linarith [(abs_le.mp hd).1])]
  exact (Real.exp_le_exp.mpr (show d - 2*d^2 ≤ Real.log (1+d) by linarith)).trans_eq
    (Real.exp_log h0)

variable {X : Type*}
def shift (A : Set X) (r : ℝ) (x : X) := A.indicator (1 : X → ℝ) x - r
def tilt (A : Set X) (r a : ℝ) (x : X) := 1 + a * shift A r x
def score (A : Set X) (r a : ℝ) (x : X) := a * shift A r x - 2*a^2

lemma shift_abs (A : Set X) {r : ℝ} (hr : r ∈ Icc 0 1) (x : X) :
    |shift A r x| ≤ 1 := by
  have hx : A.indicator (1 : X → ℝ) x ∈ Icc (0:ℝ) 1 := by
    by_cases h : x ∈ A <;> simp [h]
  exact abs_sub_le_iff.mpr ⟨by linarith [hx.2,hr.1],by linarith [hr.2,hx.1]⟩

lemma tilt_bound (A : Set X) {r a : ℝ} (hr : r ∈ Icc 0 1) (ha : |a| ≤ 1/2) (x : X) :
    Real.exp (score A r a x) ≤ tilt A r a x := by
  have hd : |a * shift A r x| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (shift_abs A hr x)
  apply le_trans _ (exp_quad (hd.trans ha))
  apply Real.exp_le_exp.mpr
  unfold score
  have hh := pow_le_pow_left₀ (abs_nonneg _) hd 2
  simp only [sq_abs] at hh
  linarith

variable [MeasurableSpace X] {A : Set X} {μ : Measure X} [IsFiniteMeasure μ]

lemma shift_meas (h : MeasurableSet A) (r : ℝ) : Measurable (shift A r) :=
  (measurable_const.indicator h).sub_const _
lemma tilt_meas (h : MeasurableSet A) (r a : ℝ) : Measurable (tilt A r a) :=
  measurable_const.add (measurable_const.mul (shift_meas h r))
lemma shift_integrable (h : MeasurableSet A) (r : ℝ) :
    Integrable (shift A r) μ :=
  ((integrable_const 1).indicator h).sub (integrable_const r)
lemma tilt_integrable (h : MeasurableSet A) (r a : ℝ) :
    Integrable (tilt A r a) μ :=
  (integrable_const 1).add ((shift_integrable h r).const_mul a)
lemma score_integrable (h : MeasurableSet A) (r a : ℝ) :
    Integrable (score A r a) μ :=
  ((shift_integrable h r).const_mul a).sub (integrable_const _)

lemma integral_shift (h : MeasurableSet A) (r : ℝ) :
    ∫ x, shift A r x ∂μ = μ.real A - μ.real univ * r := by
  unfold shift
  have hi : Integrable (A.indicator (1:X → ℝ)) μ := (integrable_const (1:ℝ)).indicator h
  rw [integral_sub hi (integrable_const r),
    integral_indicator_one h,integral_const,smul_eq_mul]

lemma integral_score (h : MeasurableSet A) (r a : ℝ) :
    ∫ x, score A r a x ∂μ = a * (μ.real A - μ.real univ * r) - μ.real univ * (2*a^2) := by
  unfold score
  rw [integral_sub ((shift_integrable h r).const_mul a) (integrable_const _),
    integral_const_mul,integral_shift h,integral_const,smul_eq_mul]

lemma integral_tilt (ν : Measure X) [IsProbabilityMeasure ν] (h : MeasurableSet A) (a : ℝ) :
    ∫ x, tilt A (ν.real A) a x ∂ν = 1 := by
  unfold tilt
  rw [integral_add (integrable_const _) ((shift_integrable h _).const_mul a),integral_const_mul,
    integral_shift h,probReal_univ,integral_const,probReal_univ]
  simp

end
end NewtonI.Blocks
