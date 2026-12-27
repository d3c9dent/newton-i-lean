import NewtonI.Secant.Vector

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Secant
noncomputable section
set_option maxHeartbeats 950000

open Pair
set_option maxRecDepth 3500
variable {N R δ S : ℝ} {x y z : R3}

lemma coeff_diff (a : Close x y R δ) (b : Close x z R δ) (c : Close x x R δ) :
    |(‖y‖*‖z‖)⁻¹-(‖x‖*‖x‖)⁻¹| ≤ 2*R^3*δ := by
  have ha : |‖y‖⁻¹| ≤ R := by rw [abs_of_pos (inv_pos.mpr a.pos)]; exact a.inv
  have hb : ‖‖x‖⁻¹‖ ≤ R := by rw [Real.norm_of_nonneg (inv_pos.mpr c.pos).le]; exact c.inv
  have hh := change_smul ha (a.diff c) hb (show ‖‖z‖⁻¹-‖x‖⁻¹‖ ≤ R^2*δ from b.diff c)
  rw [mul_inv,mul_inv]
  exact hh.trans_eq (by ring)

theorem lip (a : Close x y R δ) (b : Close x z R δ) (c : Close x x R δ) :
    ‖matrix 1 y z - matrix 1 x x‖ ≤ 46*R^4*δ := by
  have nn := a.nn
  have hp : |(‖y‖*‖z‖)⁻¹| ≤ R^2 := by
    rw [abs_of_pos (inv_pos.mpr (mul_pos a.pos b.pos)),mul_inv,sq]
    exact mul_le_mul a.inv b.inv (inv_pos.mpr b.pos).le a.r.le
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖matrix 1 y z v - matrix 1 x x v‖ ≤ _
  rw [formula,formula,one_mul,one_mul,neg_sub_neg,norm_sub_rev]
  exact (change_smul hp (coeff_diff a b c) (inner_le c c v) (inner_diff a b c v)).trans_eq (by ring)

theorem attractive (hs : 0 < S) (hS : S^3=N⁻¹) (a : Close x y R δ)
    (b : Close x z R δ) (c : Close x x R δ) :
    ‖matrix N (S • y) (S • z) - -DK x‖ ≤ 46*R^4*δ := by
  have hh := lip a b c
  rw [diagonal one_pos c.pos,inv_one,one_smul] at hh
  rw [scale hs hS]
  exact hh

end
end NewtonI.Secant
