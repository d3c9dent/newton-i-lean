import CoulombR3.Section3.CountTheorem
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Counting
open Section1 Section2 SimpleGraph
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {m h n : ℕ} {z U : ℝ}


/-! Per-stamp extraction, also for exceptional pins without block decay. -/
variable {B C P : ℝ} {p : ℕ}

lemma exceptional (hm : 0 < m) (hc : 1 ≤ C) (hb : 1 ≤ B)
    (s : Finset I) (hs : s.card ≤ p) (b : I → ℝ) (bn : ∀ i, 0 ≤ b i)
    (normal : ∀ i ∉ s, b i ≤ C/m) (full : ∀ i ∈ s, b i ≤ B) :
    ∏ i, b i ≤ (C / m) ^ Fintype.card I * (m * B) ^ p := by
  have mp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have cm : 1 ≤ (m:ℝ)*B := one_le_mul_of_one_le_of_one_le mp hb
  calc
    _ ≤ ∏ i, (C/m * (if i ∈ s then (m:ℝ) * B else 1)) := by
      refine Finset.prod_le_prod₀ (fun i _ => bn i) ?_
      intro i _
      split
      next hi =>
        rw [←mul_assoc,div_mul_cancel₀ _ (by positivity)]
        exact (full i hi).trans (le_mul_of_one_le_left (by linarith) hc)
      next hi => simpa using normal i hi
    _ = (C / m) ^ Fintype.card I * (m * B) ^ s.card := by
      rw [Finset.prod_mul_distrib,←Finset.prod_filter]
      simp [div_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ cm hs)
      (pow_nonneg (div_nonneg (by linarith) (by positivity)) _)

lemma sum_tags (D : SimpleGraph V) (_hm : 0 < m) (f : Tags D m → ℝ)
    (cost : ∀ a ∈ feasible D m U, f a ≤ P * (C/m) ^ D.edgeFinset.card) :
    ∑ a ∈ feasible D m U, f a ≤ P * C ^ D.edgeFinset.card * prob D m U := by
  refine (Finset.sum_le_sum cost).trans (le_of_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,prob,tags_card,Nat.cast_pow,div_pow]
  ring

lemma tags_with_exceptions (D : SimpleGraph V) (hm : 0 < m) (hc : 1 ≤ C)
    (hb : 1 ≤ B) (hp : 0 ≤ P)
    (f : Tags D m → ℝ) (s : Finset D.edgeSet) (hs : s.card ≤ p)
    (b : D.edgeSet → Fin m → ℝ) (bn : ∀ i j, 0 ≤ b i j)
    (normal : ∀ i ∉ s, ∀ j, b i j ≤ C/m) (full : ∀ i ∈ s, ∀ j, b i j ≤ B)
    (cost : ∀ a ∈ feasible D m U, f a ≤ P * ∏ i, b i (a i)) :
    ∑ a ∈ feasible D m U, f a ≤
      P * (m * B) ^ p * C ^ D.edgeFinset.card * prob D m U := by
  apply sum_tags D hm
  intro a ha
  have bnd := exceptional hm hc hb s hs (fun i => b i (a i))
    (fun i => bn _ _) (fun i h => normal _ h _) (fun i h => full _ h _)
  have e : Fintype.card D.edgeSet = D.edgeFinset.card := by simp [SimpleGraph.edgeFinset]
  rw [e] at bnd
  refine (cost a ha).trans ((mul_le_mul_of_nonneg_left bnd hp).trans (le_of_eq ?_))
  ring

end
end CoulombR3.Section3.Counting
