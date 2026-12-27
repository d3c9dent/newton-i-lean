import NewtonI.Start.Tree
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartSeries.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


def labelRate (k : ℕ) := Real.exp 1 * 4^k
def graphFee (k : ℕ) := 2^k * (1 + 2 * labelRate k)
lemma rate_pos (k : ℕ) : 0 < labelRate k := by unfold labelRate; positivity

lemma choose_tree (n j : ℕ) :
    (n.choose j:ℝ) * (j:ℝ)^j ≤ (Real.exp 1 * n)^j := by
  refine (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div j n)
      (by positivity : 0 ≤ (j:ℝ)^j)).trans ?_
  rw [mul_pow,←Real.exp_natCast_mul,mul_one]
  calc
    _ = (j:ℝ)^j / j.factorial * (n:ℝ)^j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ (by positivity) _)
      (by positivity)

lemma polynomial (j k : ℕ) :
    (2 * ((j:ℝ)+1)^2)^k ≤ 2^k * (4^k:ℝ)^j := by
  have t : (j:ℝ)+1 ≤ 2^j := by exact_mod_cast (Nat.lt_two_pow_self (n:=j))
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have l := pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ)+1) t 2
  refine (pow_le_pow_left₀ (by positivity) l k).trans (le_of_eq ?_)
  rw [←pow_mul,←pow_mul,mul_comm j,pow_mul,pow_mul]
  norm_num

lemma geom_pay (n k j : ℕ) {P : ℝ} (hp : 0 ≤ P)
    (budget : labelRate k * n * P ≤ 1/2) :
    (n.choose (j+1):ℝ) * (((j+1:ℕ):ℝ)^(j+1) *
      (2*((j+1:ℕ)+1:ℝ)^2)^k * P^((j+1)-1)) ≤
      2^k * labelRate k * n * (1/2)^j := by
  rw [←mul_assoc,←mul_assoc,Nat.add_sub_cancel]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (choose_tree n (j+1))
    (polynomial (j+1) k) (by positivity) (by positivity)) (by positivity : 0 ≤ P^j)).trans ?_
  have r := rate_pos k
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) budget j) (by positivity : (0:ℝ) ≤ 2^k * labelRate k * n))
  unfold labelRate
  simp only [mul_pow,pow_succ]
  ring

end
end NewtonI.Start
