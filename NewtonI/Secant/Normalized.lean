import NewtonI.Secant.Matrix
import NewtonI.Tube.Direction

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Secant
noncomputable section
set_option maxHeartbeats 950000

open Pair
set_option maxRecDepth 3500
variable {N R δ S : ℝ} {x y z : R3}

def h (y z : R3) := (‖y‖+‖z‖)⁻¹
def d (y z : R3) := h y z • (y+z)
def w (y z : R3) := h y z • (direction y + direction z) +
  ‖y‖⁻¹ • direction y + ‖z‖⁻¹ • direction z
def innerPart (y z v : R3) := (2*h y z) • v - ⟪d y z,v⟫ • w y z

lemma formula (N : ℝ) (y z v : R3) :
    matrix N y z v = -((N*‖y‖*‖z‖)⁻¹ • innerPart y z v) := by
  unfold innerPart h
  rw [← div_eq_mul_inv]
  rfl

lemma direction_scale (hs : 0 < S) (y : R3) : direction (S • y) = direction y := by
  rw [direction,direction,norm_smul,Real.norm_of_nonneg hs.le,smul_smul,mul_inv,
    mul_right_comm,inv_mul_cancel₀ hs.ne',one_mul]
lemma h_scale (hs : 0 < S) (y z : R3) : h (S • y) (S • z) = S⁻¹*h y z := by
  rw [h,h,norm_smul,norm_smul,Real.norm_of_nonneg hs.le,← mul_add,mul_inv]
lemma d_scale (hs : 0 < S) (y z : R3) : d (S • y) (S • z) = d y z := by
  rw [d,d,h_scale hs,← smul_add,smul_smul,mul_right_comm,inv_mul_cancel₀ hs.ne',one_mul]
lemma w_scale (hs : 0 < S) (y z : R3) : w (S • y) (S • z) = S⁻¹ • w y z := by
  rw [w,w,h_scale hs,direction_scale hs,direction_scale hs,norm_smul,norm_smul,
    Real.norm_of_nonneg hs.le,mul_inv,mul_inv,smul_add (S⁻¹),smul_add (S⁻¹),smul_smul,smul_smul,smul_smul]
lemma scale (hs : 0 < S) (hS : S^3 = N⁻¹) (y z : R3) :
    matrix N (S • y) (S • z) = matrix 1 y z := by
  ext1 v
  rw [formula,formula,innerPart,innerPart,h_scale hs,d_scale hs,w_scale hs,
    norm_smul,norm_smul,Real.norm_of_nonneg hs.le,one_mul]
  have hh : (N*(S*‖y‖)*(S*‖z‖))⁻¹ * S⁻¹ = (‖y‖*‖z‖)⁻¹ := by
    simp only [mul_inv,← hS]
    field_simp
  rw [← hh, mul_smul _ (S⁻¹),smul_sub (S⁻¹),smul_smul,smul_comm (S⁻¹),mul_left_comm (2:ℝ)]
  module

structure Close (x y : R3) (R δ : ℝ) : Prop where
  pos : 0 < ‖y‖
  inv : ‖y‖⁻¹ ≤ R
  near : ‖y-x‖ ≤ δ

lemma Close.r (a : Close x y R δ) : 0 < R := (inv_pos.mpr a.pos).trans_le a.inv
lemma Close.nn (a : Close x y R δ) : 0 ≤ δ := (norm_nonneg _).trans a.near
lemma Close.dir (a : Close x y R δ) (b : Close x x R δ) :
    ‖direction y-direction x‖ ≤ 2*R*δ :=
  (direction_lip a.pos b.pos a.inv).trans
    (mul_le_mul_of_nonneg_left a.near (by have := a.r; positivity))
lemma Close.diff (a : Close x y R δ) (b : Close x x R δ) :
    |‖y‖⁻¹-‖x‖⁻¹| ≤ R^2*δ :=
  (inv_norm_diff a.pos b.pos).trans (mul_le_mul (by rw [sq]; exact mul_le_mul a.inv b.inv (inv_pos.mpr b.pos).le a.r.le) a.near (norm_nonneg _) (sq_nonneg _))
lemma h_le (a : Close x y R δ) (z : R3) : h y z ≤ R :=
  (one_div_le_one_div_of_le a.pos (le_add_of_nonneg_right (norm_nonneg z)) |>.trans_eq
    (one_div _)) |> fun k => (one_div (‖y‖+‖z‖)).symm.le.trans (k.trans a.inv)

end
end NewtonI.Secant
