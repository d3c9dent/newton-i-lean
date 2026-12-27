import NewtonI.Cycles.Mix

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing Sync SimpleGraph
open scoped Classical Sym2
set_option maxRecDepth 3800
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {l : PairId A.n}
variable {ζ a b δ : ℝ} {r g : ℕ} {G : SimpleGraph (Fin A.n)} {D H : G.Subgraph}

open Words Focus
variable (S : Trial A) {k c d ξ ε : ℝ} {M j : ℕ}
def visitPower (ξ : ℝ) (r M : ℕ) := 6*ξ*((2*r+M:ℕ):ℝ)
def priceFits (q : Settings) (p : ℕ) (k d ξ ε : ℝ) (r M j : ℕ) :=
  visitPower ξ r M + q.κ*(mixExponent p r j:ℝ) + 2*(Focus.power k+1)*d ≤ ε

lemma visit_payment (hk : 0 ≤ k) (hc : extraConst k ≤ A.b)
    (h : priceFits R.q (profilePower A) k d ξ ε r M j) (c : ℝ) :
    R.N^visitPower ξ r M * R.fixedFee S k c d r j ≤ R.N^ε := by
  unfold fixedFee
  have hp := R.nn
  have he := mul_le_mul_of_nonneg_right (R.mix_total S hk hc c r j)
    (Real.rpow_pos_of_pos hp (2*(Focus.power k+1)*d)).le
  refine (mul_le_mul_of_nonneg_left he (Real.rpow_pos_of_pos hp _).le).trans ?_
  rw [← mul_assoc,← Real.rpow_add hp,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le R.one h

lemma gain (m : ℕ) : (R.liftZ⁻¹)^m = R.N^(-((m:ℝ)*(R.L.chi/5))) := by
  rw [liftZ,inv_pow,← Real.rpow_mul_natCast R.nn.le,Real.rpow_neg R.nn.le,mul_comm (m:ℝ)]

lemma payment {X Y Z : ℝ} (hx : X ≤ R.N^ε) (hy : 0 ≤ Y) (hz : 0 ≤ Z) (m : ℕ) :
    X*Y*(R.liftZ⁻¹)^m*Z ≤ R.N^(ε-(m:ℝ)*(R.L.chi/5))*Y*Z := by
  rw [R.gain m,sub_eq_add_neg,Real.rpow_add R.nn,mul_right_comm X Y]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    hx (Real.rpow_pos_of_pos R.nn _).le) hy) hz

lemma wordFactor_nn (hk : 0 ≤ k) (c : ℝ) : 0 ≤ R.wordC S k c*R.P.a.A₀*Real.log R.N := by
  rw [mul_assoc]
  exact mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (R.blockFactor_one S hk c)))
    R.Z_pos.le

end
end NewtonI.Physical.Trial
