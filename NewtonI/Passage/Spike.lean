import NewtonI.Passage.Distribution

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

namespace Arc
variable (P : Arc) {t : ℝ}

def excess (t : ℝ) := max 0 (P.fall t-4)
lemma cfall : ContinuousOn P.fall P.J₀ :=
  (continuousOn_const.mul (P.orbit.cy.norm.inv₀ fun _ h => (P.rr h).ne')).sqrt
lemma cexcess : ContinuousOn P.excess P.J₀ :=
  continuousOn_const.sup (P.cfall.sub continuousOn_const)
lemma excess_nn (t : ℝ) : 0 ≤ P.excess t := le_max_left _ _
lemma fall_excess (t : ℝ) : P.fall t ≤ 4 + P.excess t := by
  linarith only [show P.fall t-4 ≤ P.excess t from le_max_right _ _]

lemma cube_fall (ht : t ∈ P.J₀) :
    P.fall t^3 * |t-P.τ| ≤ 60*P.m := by
  have hr := P.rr ht
  rw [pow_succ,mul_assoc,P.fall_sq]
  apply (mul_le_mul_of_nonneg_left (P.fall_time ht)
    (mul_nonneg P.mm.le (inv_pos.mpr hr).le)).trans_eq
  field_simp

theorem spike (ht : t ∈ P.J₀) (hd : P.m ≤ |t-P.τ|) : P.fall t ≤ 4 := by
  have hf := P.fall_pos ht
  apply (pow_le_pow_iff_left₀ hf.le (by norm_num : (0:ℝ) ≤ 4) (by decide : 3 ≠ (0:ℕ))).mp
  apply (mul_le_mul_iff_left₀ P.mm).mp
  linarith only [mul_le_mul_of_nonneg_left hd (pow_pos hf 3).le,P.cube_fall ht,P.mm]

theorem travel (ht : t ∈ P.J₀) (hd : 0 < |t-P.τ|) :
    P.fall t ≤ 4*P.S*|t-P.τ|^((-1:ℝ)/3) := by
  have hs := P.SS
  apply (pow_le_pow_iff_left₀ (P.fall_pos ht).le (by positivity) (by decide : 3 ≠ (0:ℕ))).mp
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hd.le,show (-1:ℝ)/3*↑(3:ℕ) = -1 by norm_num,
    Real.rpow_neg_one,show P.S^3 = P.m from scale_cube _,← div_eq_mul_inv,le_div_iff₀ hd]
  linarith only [P.cube_fall ht,P.mm]

lemma balance : P.S * P.m^((2:ℝ)/3) = P.m := by
  rw [← show P.S^3 = P.m from scale_cube _,← Real.rpow_natCast_mul P.SS.le,
    show ↑(3:ℕ)*((2:ℝ)/3) = 2 by norm_num,Real.rpow_two]
  ring

end Arc

end
end NewtonI.Passage
