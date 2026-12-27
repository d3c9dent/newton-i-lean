import NewtonI.Pair.Jacobian

/-! Quantitative Lipschitz control of the Kepler force derivative away
from the origin, with an arbitrary inverse-radius budget. -/
open Set Function
open scoped RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Pair
noncomputable section
set_option maxHeartbeats 900000
variable {x y : R3} {R : ℝ}

def direction (x : R3) := ‖x‖⁻¹ • x
def flipRadial (x z : R3) := z - (3*⟪x,z⟫) • x

lemma direction_norm (hx : 0 < ‖x‖) : ‖direction x‖ = 1 := by
  rw [direction,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹),inv_mul_cancel₀ hx.ne']

lemma inv_norm_diff (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    |‖x‖⁻¹ - ‖y‖⁻¹| ≤ ‖x‖⁻¹ * ‖y‖⁻¹ * ‖x-y‖ := by
  have he : ‖x‖⁻¹ - ‖y‖⁻¹ = ‖x‖⁻¹ * ‖y‖⁻¹ * (‖y‖-‖x‖) := by field_simp
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < ‖x‖⁻¹ * ‖y‖⁻¹),abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)

lemma direction_lip (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) (hr : ‖x‖⁻¹ ≤ R) :
    ‖direction x-direction y‖ ≤ 2*R*‖x-y‖ := by
  have he : direction x - direction y =
      ‖x‖⁻¹ • (x-y) + (‖x‖⁻¹-‖y‖⁻¹) • y := by unfold direction; module
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹),Real.norm_eq_abs]
  have hh := mul_le_mul_of_nonneg_right (inv_norm_diff hx hy) hy.le
  rw [show ‖x‖⁻¹ * ‖y‖⁻¹ * ‖x-y‖ * ‖y‖ = ‖x‖⁻¹ * ‖x-y‖ by field_simp] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hr (norm_nonneg (x-y))]

lemma cube_lip {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : a ≤ R) (hy : b ≤ R) :
    |a^3-b^3| ≤ 3*R^2*|a-b| := by
  rw [show a^3-b^3 = (a^2+a*b+b^2)*(a-b) by ring,abs_mul,abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith only [pow_le_pow_left₀ ha hx 2,pow_le_pow_left₀ hb hy 2,mul_le_mul hx hy hb (ha.trans hx)]

lemma inv_cube_lip (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) (hr : ‖x‖⁻¹ ≤ R) (hs : ‖y‖⁻¹ ≤ R) :
    |(‖x‖^3)⁻¹-(‖y‖^3)⁻¹| ≤ 3*R^4*‖x-y‖ := by
  rw [← inv_pow,← inv_pow]
  apply (cube_lip (inv_pos.mpr hx).le (inv_pos.mpr hy).le hr hs).trans
  have h := (inv_norm_diff hx hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hr hs (inv_pos.mpr hy).le ((inv_pos.mpr hx).le.trans hr)) (norm_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg R)]

lemma flip_eq (x z : R3) :
    flipRadial (direction x) z = z - (3*⟪x,z⟫/‖x‖^2) • x := by
  rw [flipRadial,direction,real_inner_smul_left,smul_smul]
  congr 2; ring
lemma flip_le (hx : 0 < ‖x‖) (z : R3) : ‖flipRadial (direction x) z‖ ≤ 2*‖z‖ :=
  (congrArg norm (flip_eq x z)).le.trans (reflection_bound hx z)
lemma flip_lip (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (z : R3) :
    ‖flipRadial x z-flipRadial y z‖ ≤ 6*‖x-y‖*‖z‖ := by
  have he : flipRadial x z-flipRadial y z =
      -(3*⟪x-y,z⟫) • x - (3*⟪y,z⟫) • (x-y) := by
    rw [inner_sub_left]; unfold flipRadial; module
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,hx,norm_neg,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 3)]
  have h₁ : |⟪x-y,z⟫| ≤ ‖x-y‖*‖z‖ := norm_inner_le_norm (𝕜:=ℝ) _ _
  have h₂ : |⟪y,z⟫| ≤ ‖y‖*‖z‖ := norm_inner_le_norm (𝕜:=ℝ) _ _
  rw [hy] at h₂
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (norm_nonneg (x-y))]

end
end NewtonI.Pair
