import NewtonI.Slow.Both

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Slow
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q M a b c K B d : ℝ}


def total (x Q : ℝ) := 8 * (Q*x^3)
def common (x : ℝ) := 13940168*((1+x)*(1+x))
def near (b L : ℝ) := 27648016*(1+L*Real.log b+L*Real.log b)
def slowPower (k : ℕ) := (1+5*k)+500000000*(k+1)

lemma common_one (hx : 1 ≤ a) : 1 ≤ common a := by unfold common; nlinarith
lemma total_one (hx : 1 ≤ a) (hq : 1 ≤ q) : 1 ≤ total a q :=
  one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le hq (one_le_pow₀ hx))

lemma slow_price {k : ℕ} (hb : 20000000000 ≤ b) (hH : K ≤ Real.log b) (hq : 1 ≤ q) :
    price (total (b^k) q) (common (b^k)) (4 + 4*near b k+4*K) ≤ b^slowPower k*q := by
  have hb1 : 1 ≤ b := by linarith
  have hp : 0 < b := by linarith
  have hl : 1 ≤ Real.log b := by
    rw [Real.le_log_iff_exp_le hp]
    linarith [Real.exp_one_lt_d9]
  have hx := one_le_pow₀ hb1 (n:=k)
  have hi : 7*ceiling (total (b^k) q) (common (b^k)) ≤ b^(1+5*k)*q := by
    have x : 3+4*common (b^k) ≤ 230000000*(b^k)^2 := by
      unfold common
      linarith only [hx,one_le_pow₀ hx (n:=2),mul_le_mul_of_nonneg_right hx (show 0 ≤ b^k by positivity)]
    rw [pow_add,pow_one,mul_comm 5,pow_mul]
    unfold ceiling total
    linarith only [mul_le_mul_of_nonneg_right x (show 0 ≤ q*(b^k)^3 by positivity),
      mul_le_mul_of_nonneg_right hb (show 0 ≤ q*(b^k)^5 by positivity),show 0 ≤ q*(b^k)^5 by positivity]
  have he : Real.exp (2*(4 + 4*near b k+4*K)) ≤ b^(500000000*(k+1)) := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp,Real.log_pow]
    unfold near
    push_cast
    linarith only [hH,hl,show 0 ≤ (k:ℝ)*Real.log b from mul_nonneg (by positivity) (by linarith)]
  rw [slowPower,pow_add,mul_right_comm]
  exact mul_le_mul hi he (Real.exp_pos _).le (by positivity)

end
end NewtonI.Slow

