import NewtonI.Secant.Normalized

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Secant
noncomputable section
set_option maxHeartbeats 950000

open Pair
set_option maxRecDepth 3500
variable {N R δ S : ℝ} {x y z : R3}

lemma change_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b A B U V : ℝ} {u v : E} (ha : |a| ≤ A) (hd : |a-b| ≤ B)
    (hv : ‖v‖ ≤ V) (hu : ‖u-v‖ ≤ U) : ‖a • u-b • v‖ ≤ A*U+B*V := by
  rw [show a • u-b • v = a • (u-v)+(a-b) • v by module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul ha hu (norm_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hd hv (norm_nonneg _) ((abs_nonneg _).trans hd))

lemma h_abs (a : Close x y R δ) (z : R3) : |h y z| ≤ R := by
  rw [abs_of_nonneg (show 0 ≤ h y z by unfold h; positivity)]
  exact h_le a z

lemma sum_diff (a : Close x y R δ) (b : Close x z R δ) :
    |(‖x‖+‖x‖)-(‖y‖+‖z‖)| ≤ δ+δ := by
  rw [abs_sub_comm,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add ((abs_norm_sub_norm_le _ _).trans a.near)
    ((abs_norm_sub_norm_le _ _).trans b.near))

lemma h_diff (a : Close x y R δ) (b : Close x z R δ) (c : Close x x R δ) :
    |h y z - h x x| ≤ 2*R^2*δ := by
  have hh : h y z - h x x = h y z * h x x * ((‖x‖+‖x‖)-(‖y‖+‖z‖)) := by
    have hp := add_pos a.pos b.pos
    have hq := add_pos c.pos c.pos
    have hx := c.pos; unfold h; field_simp
  rw [hh,abs_mul,abs_mul]
  exact (mul_le_mul (mul_le_mul (h_abs a z) (h_abs c x) (abs_nonneg _) a.r.le)
    (sum_diff a b) (abs_nonneg _) (mul_nonneg a.r.le a.r.le)).trans_eq (by ring)

lemma d_le (a : Close x y R δ) (z : R3) : ‖d y z‖ ≤ 1 := by
  have hp := add_pos_of_pos_of_nonneg a.pos (norm_nonneg z)
  rw [d,norm_smul,h,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp,mul_one]
  exact norm_add_le _ _

lemma d_diff (a : Close x y R δ) (b : Close x z R δ) (c : Close x x R δ) :
    ‖d y z-d x x‖ ≤ 4*R*δ := by
  have he (u v : R3) (hp : 0 < ‖u‖) : (‖u‖+‖v‖) • d u v = u+v :=
    smul_inv_smul₀ (add_pos_of_pos_of_nonneg hp (norm_nonneg v)).ne' _
  have hp := add_pos a.pos b.pos
  have hh : (‖y‖+‖z‖) • (d y z - d x x) =
      ((y-x)+(z-x)) + ((‖x‖+‖x‖)-(‖y‖+‖z‖)) • d x x := by
    rw [smul_sub,he _ _ a.pos,sub_smul,he _ _ c.pos]; abel
  have ha : ‖(‖y‖+‖z‖) • (d y z - d x x)‖ ≤ 4*δ := by
    rw [hh]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    linarith only [(norm_add_le _ _).trans (add_le_add a.near b.near),
      mul_le_mul (sum_diff a b) (d_le c x) (norm_nonneg _) (add_nonneg a.nn a.nn)]
  rw [norm_smul,Real.norm_of_nonneg hp.le] at ha
  have ht := (le_inv_mul_iff₀ hp).mpr ha
  exact ht.trans ((mul_le_mul_of_nonneg_right (h_le a z) (by have := a.nn; positivity :
    (0:ℝ) ≤ 4*δ)).trans_eq (by ring))

end
end NewtonI.Secant
