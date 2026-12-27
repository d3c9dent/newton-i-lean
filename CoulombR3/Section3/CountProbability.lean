import CoulombR3.Section3.CountTilt
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Counting
open Section1 Section2 SimpleGraph
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {m h n : ℕ} {z U : ℝ}


lemma tags_card (D : SimpleGraph V) (m : ℕ) :
    Fintype.card (Tags D m) = m ^ D.edgeFinset.card := by
  unfold Tags
  rw [Fintype.card_fun,Fintype.card_fin]
  simp [SimpleGraph.edgeFinset]

lemma probability_bound (tr : D.IsTree) (hm : 0 < m) (hh : 1 ≤ h) (hhm : h ≤ 101*m) :
    prob D m U ≤ Real.exp (h * U) * (103 / (h:ℝ)) ^ (comparisons D).card := by
  have hp : 0 < Fintype.card (Tags D m) := by rw [tags_card]; positivity
  rw [prob,div_le_iff₀ (Nat.cast_pos.mpr hp),mul_assoc]
  exact feasible_card tr hm hh hhm

def shapeFee (U : ℝ) := 103 * Real.exp (U + (2*U + 2))
lemma shapeFee_pos (U : ℝ) : 0 < shapeFee U := by unfold shapeFee; positivity

lemma absorb_degree {r : ℕ} (hp : 1 ≤ h) (rh : r ≤ h)
    (hr : (h:ℝ) ≤ r + 2*U + 2) :
    (h:ℝ)^h * (Real.exp (h * U) * (103 / (h:ℝ)) ^ r) ≤ shapeFee U ^ h := by
  have he : (0:ℝ) < h := Nat.cast_pos.mpr hp
  have hh : (h:ℝ) ^ (h-r) ≤ Real.exp ((h:ℝ)*(2*U+2)) := by
    refine le_trans (pow_le_pow_left₀ he.le (show (h:ℝ) ≤ Real.exp h by linarith [Real.add_one_le_exp (h:ℝ)]) (h-r)) ?_
    rw [←Real.exp_natCast_mul,Real.exp_le_exp,mul_comm,Nat.cast_sub rh]
    apply mul_le_mul_of_nonneg_left _ he.le
    linarith
  have t : (103:ℝ)^r ≤ 103^h := pow_le_pow_right₀ (by norm_num) rh
  calc
    _ = 103^r * (Real.exp (h * U) * (h:ℝ)^(h-r)) := by
      rw [div_pow]
      have eq := pow_add (h:ℝ) (h-r) r
      rw [Nat.sub_add_cancel rh] at eq
      rw [eq]; field_simp
    _ ≤ 103^h * (Real.exp (h * U) * Real.exp ((h:ℝ)*(2*U+2))) :=
      mul_le_mul t (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
        (by positivity) (by positivity)
    _ = _ := by rw [shapeFee,mul_pow,←Real.exp_natCast_mul,mul_add (h:ℝ) U,Real.exp_add]

lemma priced (tr : D.IsTree) (hm : 0 < m) (hn : Fintype.card V ≤ 101*m) :
    (height D : ℝ) ^ height D * prob D m U ≤ shapeFee U ^ height D := by
  rcases (feasible D m U).eq_empty_or_nonempty with e | ⟨a,ha⟩
  · simp only [prob,e,Finset.card_empty,Nat.cast_zero,zero_div,mul_zero]
    exact pow_nonneg (shapeFee_pos U).le _
  refine (mul_le_mul_of_nonneg_left (probability_bound tr hm (height_pos D)
    ((height_card tr).trans hn)) (by positivity)).trans ?_
  exact absorb_degree (height_pos D)
    ((Finset.card_le_card compare_sub).trans (le_max_right _ _))
    (comparison_lower tr a (Finset.mem_filter.mp ha).2)

end
end CoulombR3.Section3.Counting
