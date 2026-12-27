import CoulombR3.Section3.CountSeries
import CoulombR3.Section3.CountLayers
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Counting
open Section1 Section2 SimpleGraph
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {m h n : ℕ} {z U : ℝ}


lemma total_family (hm : 0 < m) (hn : Fintype.card V ≤ 101*m) (U : ℝ) (c : Colors V) :
    ∑ t : Family c, prob t.1.1 m U ≤
      shapeFee U ^ pop c 0 * (pop c 0:ℝ) ^ pop c 1 * (pop c 1:ℝ) ^ pop c 2 := by
  have hp : (0:ℝ) < (pop c 0:ℝ) ^ pop c 0 := by
    by_cases e : pop c 0 = 0
    · simp [e]
    · positivity
  apply le_of_mul_le_mul_left _ hp
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _t : Family c, shapeFee U ^ pop c 0 := by
      apply Finset.sum_le_sum
      intro t _
      have q : pop c 0 = height t.1.1 := (congrArg (fun d => pop d 0) t.2.symm).trans
        (pop_center t.1)
      rw [q]
      exact priced t.1.2 hm hn
    _ = (Fintype.card (Family c):ℝ) * shapeFee U ^ pop c 0 := by simp
    _ ≤ ((pop c 0:ℝ) ^ pop c 0 * (pop c 0:ℝ) ^ pop c 1 * (pop c 1:ℝ) ^ pop c 2) *
          shapeFee U ^ pop c 0 := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast family_bound c)
        (pow_nonneg (shapeFee_pos U).le _)
    _ = _ := by ring

def treeMass (V : Type) [Fintype V] (m : ℕ) (U : ℝ) :=
  ∑ t : Trees V, prob t.val m U

lemma total_layers (hm : 0 < m) (hn : Fintype.card V ≤ 101*m) (hz : 0 ≤ z) (U : ℝ) :
    z ^ Fintype.card V * treeMass V m U ≤
    3 ^ Fintype.card V * (seriesFee z U * (Fintype.card V).factorial) := by
  rw [treeMass,←Fintype.sum_fiberwise color, Finset.mul_sum]
  calc
    _ ≤ ∑ _c : Colors V, seriesFee z U * (Fintype.card V).factorial := by
      apply Finset.sum_le_sum
      intro c _
      refine (mul_le_mul_of_nonneg_left (total_family hm hn U c) (by positivity :
        (0:ℝ) ≤ z ^ Fintype.card V)).trans ?_
      rw [←pop_sum c]
      exact tier_sum hz _ _ _ _
    _ = _ := by simp [Colors]

def sizeMass (m n : ℕ) (U : ℝ) := treeMass (Fin n) m U

lemma weighted_size (hm : 0 < m) (hn : n ≤ 101*m) (hz : 0 ≤ z) (U : ℝ) :
    z ^ n / n.factorial * sizeMass m n U ≤ seriesFee (6*z) U * (1/2)^n := by
  have t := total_layers (V:=Fin n) hm (by simpa using hn) (z:=6*z) (by positivity) U
  rw [Fintype.card_fin] at t
  rw [sizeMass,div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < n.factorial)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 6^n)
  rw [←mul_assoc,←mul_pow]
  refine t.trans (le_of_eq ?_)
  have e : (6:ℝ)^n * (1/2)^n = 3^n := by rw [←mul_pow]; norm_num
  rw [←e]; ring

end
end CoulombR3.Section3.Counting
