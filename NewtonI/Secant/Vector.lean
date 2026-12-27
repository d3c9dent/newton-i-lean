import NewtonI.Secant.Distance

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Secant
noncomputable section
set_option maxHeartbeats 950000

open Pair
set_option maxRecDepth 3500
variable {N R δ S : ℝ} {x y z : R3}

lemma Close.single (a : Close x y R δ) (c : Close x x R δ) :
    ‖‖y‖⁻¹ • direction y-‖x‖⁻¹ • direction x‖ ≤ 3*R^2*δ := by
  have ha := a.inv
  rw [← abs_of_pos (inv_pos.mpr a.pos)] at ha
  exact (change_smul ha (a.diff c) (direction_norm c.pos).le (a.dir c)).trans_eq (by ring)

lemma w_diff (a : Close x y R δ) (b : Close x z R δ) (c : Close x x R δ) :
    ‖w y z - w x x‖ ≤ 14*R^2*δ := by
  have hv := (norm_add_le _ _).trans (add_le_add (direction_norm c.pos).le (direction_norm c.pos).le)
  have hu : ‖direction y + direction z - (direction x + direction x)‖ ≤ 2*R*δ+2*R*δ := by
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (a.dir c) (b.dir c))
  have hh := change_smul (h_abs a z) (h_diff a b c) hv hu
  rw [w,w,add_sub_add_comm,add_sub_add_comm]
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hh (a.single c))) (b.single c))).trans_eq (by ring)

lemma w_le (a : Close x y R δ) (b : Close x z R δ) : ‖w y z‖ ≤ 4*R := by
  have he (u : R3) (hu : Close x u R δ) : ‖‖u‖⁻¹ • direction u‖ ≤ R := by
    rw [norm_smul,direction_norm hu.pos,mul_one,Real.norm_of_nonneg (inv_pos.mpr hu.pos).le]
    exact hu.inv
  have hh : ‖h y z • (direction y + direction z)‖ ≤ R*(1+1) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (h_abs a z) ((norm_add_le _ _).trans
      (add_le_add (direction_norm a.pos).le (direction_norm b.pos).le)) (norm_nonneg _) a.r.le
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hh (he _ a))) (he _ b))).trans_eq (by ring)

lemma dot_le {v u : R3} (hu : ‖u‖ ≤ R) : |⟪u,v⟫| ≤ R*‖v‖ :=
  le_trans (norm_inner_le_norm (𝕜:=ℝ) _ _) (mul_le_mul_of_nonneg_right hu (norm_nonneg _))

lemma inner_le (a : Close x y R δ) (b : Close x z R δ) (v : R3) :
    ‖innerPart y z v‖ ≤ 6*R*‖v‖ := by
  unfold innerPart
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h_abs a z) (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg v))
    (mul_le_mul (dot_le (d_le a z)) (w_le a b) (norm_nonneg _) (by positivity))).trans_eq (by ring)

lemma inner_diff (a : Close x y R δ) (b : Close x z R δ) (c : Close x x R δ) (v : R3) :
    ‖innerPart y z v - innerPart x x v‖ ≤ 34*R^2*δ*‖v‖ := by
  have hd : |⟪d y z,v⟫-⟪d x x,v⟫| ≤ 4*R*δ*‖v‖ := by
    rw [← inner_sub_left]; exact dot_le (d_diff a b c)
  have hw := change_smul (dot_le (v:=v) (d_le a z)) hd (w_le c c) (w_diff a b c)
  rw [innerPart,innerPart,sub_sub_sub_comm,← sub_smul,← mul_sub]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h_diff a b c) (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg v))
    hw).trans_eq (by ring)

end
end NewtonI.Secant
