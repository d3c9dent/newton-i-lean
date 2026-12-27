import NewtonI.Secant.Anchor

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

namespace Extra
variable {P : Pulse} (E : Extra P) {a x w : ℝ}

abbrev both (k : ℕ) := E.stamp (k-1) + E.stamp k
lemma stamp_zero : E.stamp 0 = 0 := by
  unfold stamp Density.block
  rw [show blockTrunc P.T P.N P.s 0 = {0} from P.slice_zero]
  simp
lemma stamp_bound (k : ℕ) : E.Λ*P.mass k ≤ E.stamp k := by
  rw [E.eq_stamp]
  apply le_add_of_nonneg_right
  exact div_nonneg (setIntegral_nonneg (P.slice_meas k) (fun t ht =>
    mul_nonneg (E.nn t ht.2) (P.D_nn ht.2))) P.ZZ.le

lemma both_nn (k : ℕ) : 0 ≤ E.both k :=
  add_nonneg (E.ω.block_nonneg _ _ _) (E.ω.block_nonneg _ _ _)
lemma both_bound (k : ℕ) : E.Λ*P.dual k ≤ E.both k := by
  rw [Pulse.dual,mul_add]
  exact add_le_add (E.stamp_bound _) (E.stamp_bound _)
lemma total_bound : E.Λ * P.raw.mass ≤ E.w := by
  rw [← P.sum_raw,← E.sum_stamp,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => E.stamp_bound i)

abbrev cost (a w : ℝ) := P.due (a/E.Λ*w)

lemma cost_bound (ha : 1 ≤ a) (_hx : 0 ≤ x) (he : E.Λ*x ≤ w) :
    Real.sqrt a * P.due x ≤ E.cost a w := by
  have hp := E.pos
  have h := mul_le_mul_of_nonneg_left he (zero_le_one.trans ha)
  unfold cost Pulse.due
  rw [← Real.sqrt_mul (zero_le_one.trans ha)]
  apply Real.sqrt_le_sqrt
  rw [mul_left_comm a P.N,mul_left_comm a P.Z]
  apply mul_le_mul_of_nonneg_left _ P.nn.le
  apply mul_le_mul_of_nonneg_left _ P.ZZ.le
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [h]

lemma cost_i (ha : 1 ≤ a) (_hx : 0 ≤ x) (he : E.Λ*x ≤ w) {y : ℝ} (hy : y ≤ x) :
    P.due y ≤ E.cost a w :=
  (P.due_mono hy).trans ((le_mul_of_one_le_left (Real.sqrt_nonneg _)
    (Real.one_le_sqrt.mpr ha)).trans (E.cost_bound ha _hx he))

theorem cost_mul {Q : Pulse} (F : Extra Q) (hn : P.N = Q.N) (hz : P.Z = Q.Z)
    {b v : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hw : 0 ≤ w) (_hv : 0 ≤ v) :
    E.cost a w * F.cost b v = P.N*P.Z*Real.sqrt (a*b/(E.Λ*F.Λ))*Real.sqrt (w*v) := by
  have hp := E.pos
  have hq := F.pos
  have h₁ := P.nn
  have h₂ := P.ZZ
  have h₃ := zero_lt_one.trans_le ha
  have h₄ := zero_lt_one.trans_le hb
  unfold cost Pulse.due
  rw [← hn,← hz,← Real.sqrt_mul (by positivity),← mul_assoc,← Real.sqrt_mul_self
    (mul_pos h₁ h₂).le,← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
  congr 1
  ring

end Extra

end
end NewtonI.Weights
