import NewtonI.Transfer.Convex
import NewtonI.Pair.WorkGain

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

/-! Escape with an additive primitive. All estimates use only its size.
The derivative in the virial identity is that of ⟪y,u⟫, not ⟪y,u+g⟫. -/
def J (y u : ℝ → R3) (t : ℝ) := ⟪y t,u t⟫
def rate (m : ℝ) (y u g F : ℝ → R3) (t : ℝ) :=
  2*en m y u t + 2*m*‖y t‖⁻¹ + ⟪y t,F t⟫ + ⟪g t,u t⟫
def dr (y u g : ℝ → R3) (t : ℝ) := 2*(J y u t + ⟪y t,g t⟫)
def slope (a m R : ℝ) := Real.sqrt (a^2 + m*R⁻¹)

variable {s m H t a T G R : ℝ} {y u g F : ℝ → R3}
    (o : Orbit s m H y u g F) (w : WorkTest s m H T a G y u g)

lemma slope_sq (hm : 0 < m) (hR : 0 < R) :
    slope a m R ^ 2 = a^2 + m*R⁻¹ := Real.sq_sqrt (by positivity)
lemma le_slope (hm : 0 < m) (hR : 0 < R) : a ≤ slope a m R :=
  le_of_sq_le_sq (by rw [slope_sq hm hR]; linarith [show 0 < m*R⁻¹ by positivity])
    (Real.sqrt_nonneg _)

include o
lemma dJ (ht : t ∈ Icc 0 s) :
    HasDerivWithinAt (J y u) (rate m y u g F t) (Icc 0 s) t :=
  virial (o.dy _ ht) (o.du _ ht) (o.pos _ ht)

lemma dr_sq (ht : t ∈ Icc 0 s) :
    HasDerivWithinAt (fun v => ‖y v‖^2) (dr y u g t) (Icc 0 s) t := by
  refine (o.dy _ ht).norm_sq.congr_deriv ?_
  rw [dr,J,inner_add_right]

include w
lemma speed_sq (ht : t ∈ Icc 0 s) : ‖u t‖^2 ≤ 4/3*a^2 + 4*m*‖y t‖⁻¹ := by
  have h := (o.workgain w ht).2.1
  rw [w.speed] at h
  rw [Orbit.energy_exact m y u t]
  linarith [(abs_lt.mp h).2]

lemma G_error (ht : t ∈ Icc 0 s) : |⟪g t,u t⟫| ≤ a^2/20 + m*‖y t‖⁻¹ := by
  rw [← Real.norm_eq_abs]
  apply (norm_inner_le_norm _ _).trans
  have hg := pow_le_pow_left₀ (norm_nonneg _) ((w.primitive _ ht).trans w.short) 2
  have hm := o.mass
  linarith [sq_nonneg a,sq_nonneg (20*‖g t‖-‖u t‖),speed_sq o w ht,
    show 0 < m*‖y t‖⁻¹ from mul_pos hm (inv_pos.mpr (o.pos _ ht))]

lemma rate_lower (ht : t ∈ Icc 0 s) :
    a^2/5 + m*‖y t‖⁻¹ ≤ rate m y u g F t := by
  unfold rate
  linarith [(o.workgain w ht).2.2,(abs_le.mp (G_error o w ht)).1]

lemma J_mono : MonotoneOn (J y u) (Icc 0 s) := by
  have hm := o.mass
  exact nondec (fun _ h => dJ o h) fun _ h => le_trans (by positivity) (rate_lower o w h)

lemma J_bound (ht : t ∈ Icc 0 s) (hr : ‖y t‖ ≤ R) :
    |J y u t| ≤ 2*R*slope a m R := by
  have hR := (o.pos _ ht).trans_le hr
  have hm := o.mass
  have hh := (o.workgain w ht).2.1
  rw [w.speed] at hh
  rw [J,← Real.norm_eq_abs]
  apply (norm_inner_le_norm _ _).trans
  apply le_of_sq_le_sq _ (show 0 ≤ 2*R*slope a m R by unfold slope; positivity)
  rw [o.radial_exact ht,mul_pow,slope_sq hm hR]
  have he : (2*R)^2*(a^2 + m*R⁻¹) = 4*a^2*R^2 + 4*m*R := by field_simp; ring
  rw [he]
  apply add_le_add _ (mul_le_mul_of_nonneg_left hr (by positivity))
  exact mul_le_mul (show 2*en m y u t ≤ 4*a^2 by linarith [(abs_lt.mp hh).2,sq_nonneg a])
    (pow_le_pow_left₀ (norm_nonneg _) hr 2) (sq_nonneg _) (by positivity)

omit o in
lemma dr_err (ht : t ∈ Icc 0 s) (hr : ‖y t‖ ≤ R) :
    |dr y u g t - 2*J y u t| ≤ 2*R*G := by
  rw [dr,mul_add,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    ← Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul hr (w.primitive _ ht) (norm_nonneg _) ((norm_nonneg _).trans hr))) (by norm_num)

end
end NewtonI.Passage
