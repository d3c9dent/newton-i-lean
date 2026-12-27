import NewtonI.Tube.Direction
import NewtonI.Tube.Linear

/-! Quantitative control in the relative tube. The singular derivative
costs only one fixed constant after the tube thickness is included. -/
open Set Function Metric
open scoped RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500
namespace Pair
variable {x y : R3} {R : ℝ}

theorem DK_lip (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) (hr : ‖x‖⁻¹ ≤ R) (hs : ‖y‖⁻¹ ≤ R) :
    ‖DK x-DK y‖ ≤ 18*R^4*‖x-y‖ := by
  have hp := (inv_pos.mpr hx).trans_le hr
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have he : (DK x-DK y) z =
      ((‖x‖^3)⁻¹-(‖y‖^3)⁻¹) • flipRadial (direction x) z +
      (‖y‖^3)⁻¹ • (flipRadial (direction x) z-flipRadial (direction y) z) := by
    change DK x z-DK y z = _
    rw [DK_factor hx,DK_factor hy,flip_eq,flip_eq]; module
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (‖y‖^3)⁻¹),Real.norm_eq_abs]
  have h₁ := mul_le_mul (inv_cube_lip hx hy hr hs) (flip_le hx z)
    (norm_nonneg _) (by positivity)
  have h₂ := flip_lip (direction_norm hx) (direction_norm hy) z
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (direction_lip hx hy hr) (by norm_num : (0:ℝ) ≤ 6)) (norm_nonneg _))
  have h₄ : (‖y‖^3)⁻¹ ≤ R^3 := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (inv_pos.mpr hy).le hs _
  linarith only [h₁,mul_le_mul h₄ h₃ (norm_nonneg _) (by positivity)]

end Pair

namespace Tube
open Pair Binary
variable {b : ℝ} {x y z : R3}

def radius (b : ℝ) := (b^100)⁻¹
lemma radius_pos (hb : 2 ≤ b) : 0 < radius b := by
  have : 0 < b := by linarith
  unfold radius; positivity
lemma radius_one (hb : 2 ≤ b) : radius b ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : 1 ≤ b))
lemma radius_small (hb : 2 ≤ b) : radius b ≤ (b^20)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by decide : 20 ≤ 100))
lemma safe (hb : 2 ≤ b) (hz : threshold b < ‖z‖) (hx : ‖x-z‖ ≤ radius b) :
    (b^20)⁻¹ < ‖x‖ := by
  rw [threshold,div_eq_mul_inv] at hz
  linarith only [hz,hx,radius_small hb,norm_sub_norm_le z x,norm_sub_rev x z]

lemma derivative_change (hb : 2 ≤ b) (hz : threshold b < ‖z‖) (hx : ‖x-z‖ ≤ radius b) :
    ‖DK x - DK z‖ ≤ 1 := by
  have hp : 0 < b := by linarith
  have hu := safe hb hz hx
  have hv : (b^20)⁻¹ < ‖z‖ := by
    apply safe (x:=z) hb hz; rw [sub_self,norm_zero]; exact (radius_pos hb).le
  have hr : 0 < (b^20)⁻¹ := by positivity
  have hh {v : R3} (h : (b^20)⁻¹ < ‖v‖) : ‖v‖⁻¹ ≤ b^20 := by
    simpa only [inv_inv] using (inv_anti₀ hr h.le)
  apply (DK_lip (hr.trans hu) (hr.trans hv) (hh hu) (hh hv)).trans
  apply (mul_le_mul_of_nonneg_left hx (by positivity)).trans
  rw [radius,← pow_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hb 20
  rw [show 100 = 20*4+20 by decide,pow_add,one_mul]
  apply (mul_comm _ _).le.trans
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem force_defect (hb : 2 ≤ b) (hz : threshold b < ‖z‖)
    (hx : ‖x-z‖ ≤ radius b) (hy : ‖y-z‖ ≤ radius b) :
    ‖coulombK x-coulombK y-DK z (x-y)‖ ≤ ‖x-y‖ := by
  have hd (u) (hu : u ∈ closedBall z (radius b)) :
      HasFDerivWithinAt (fun v => coulombK v - DK z v) (DK u-DK z)
        (closedBall z (radius b)) u := by
    rw [mem_closedBall,dist_eq_norm] at hu
    have hp : 0 < b := by linarith
    have hr := lt_trans (by positivity : 0 < (b^20)⁻¹) (safe hb hz hu)
    exact ((DK_deriv hr).sub (DK z).hasFDerivAt).hasFDerivWithinAt
  have h := (convex_closedBall z (radius b)).norm_image_sub_le_of_norm_hasFDerivWithin_le hd
    (fun u hu => derivative_change (x:=u) hb hz (by rwa [mem_closedBall,dist_eq_norm] at hu))
    (show y ∈ closedBall z (radius b) by rwa [mem_closedBall,dist_eq_norm])
    (show x ∈ closedBall z (radius b) by rwa [mem_closedBall,dist_eq_norm])
  rw [map_sub,show coulombK x-coulombK y-(DK z x-DK z y) =
    coulombK x-DK z x-(coulombK y-DK z y) by abel]
  simpa only [one_mul] using h

end Tube
end
end NewtonI
