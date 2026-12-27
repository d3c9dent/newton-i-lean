import CoulombR3.Section3.CountProbability
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Counting
open Section1 Section2 SimpleGraph
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {m h n : ℕ} {z U : ℝ}


lemma exp_term {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n ≤ Real.exp x * n.factorial :=
  (div_le_iff₀ (by positivity : (0:ℝ) < n.factorial)).mp
    (Real.pow_div_factorial_le_exp x hx n)

lemma group_fact (i j : ℕ) :
    (i.factorial:ℝ) * j.factorial ≤ (i+j).factorial := by
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (i+j))
    (Nat.factorial_mul_factorial_dvd_factorial_add i j)

lemma fanout {x : ℝ} (hx : 0 ≤ x) (i j : ℕ) :
    (x * i)^j ≤ Real.exp x ^ i * j.factorial := by
  rw [←Real.exp_natCast_mul,mul_comm (i:ℝ)]
  exact exp_term (by positivity) _

def seriesFee (x U : ℝ) := Real.exp (x * shapeFee U * Real.exp (x * Real.exp x))

lemma seriesFee_pos (x U : ℝ) : 0 < seriesFee x U := Real.exp_pos _

lemma tier_sum {x : ℝ} (hx : 0 ≤ x) (h j l : ℕ) (U : ℝ) :
    x ^ (h+j+l) * (shapeFee U ^ h * (h:ℝ)^j * (j:ℝ)^l) ≤
    seriesFee x U * (h+j+l).factorial := by
  have hk := shapeFee_pos U
  calc
    _ = (x * shapeFee U)^h * (x * h)^j * (x * j)^l := by
      rw [pow_add,pow_add,mul_pow,mul_pow,mul_pow]; ring
    _ ≤ (x * shapeFee U)^h * (x * h)^j * (Real.exp x ^ j * l.factorial) :=
      mul_le_mul_of_nonneg_left (fanout hx _ _) (by positivity)
    _ = (x * shapeFee U)^h * ((x * Real.exp x) * h)^j * l.factorial := by
      simp only [mul_pow]; ring
    _ ≤ (x * shapeFee U)^h *
        (Real.exp (x * Real.exp x) ^ h * j.factorial) * l.factorial := by
      gcongr
      exact fanout (by positivity) _ _
    _ = (x * shapeFee U * Real.exp (x * Real.exp x))^h * (j.factorial * (l.factorial:ℝ)) := by
      rw [mul_pow]; ring
    _ ≤ (seriesFee x U * h.factorial) * (j.factorial * (l.factorial:ℝ)) :=
      mul_le_mul_of_nonneg_right (exp_term (by positivity) h) (by positivity)
    _ = seriesFee x U * ((h.factorial:ℝ) * j.factorial * l.factorial) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (group_fact h j) (by positivity)).trans
        (group_fact _ _)) (seriesFee_pos _ _).le

end
end CoulombR3.Section3.Counting
