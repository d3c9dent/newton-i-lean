import CoulombR3.Section3.CountSize
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Counting
open Section1 Section2 SimpleGraph
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {m h n : ℕ} {z U : ℝ}


lemma geom_half (S : Finset ℕ) :
    ∑ n ∈ S, (1/2:ℝ)^n ≤ 2 := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact (h.summable.sum_le_tsum S (fun _ _ => by positivity)).trans
    (by rw [h.tsum_eq]; norm_num)

def treeFee (z U : ℝ) := seriesFee (6*z) U * 2

theorem treesum (hm : 0 < m) (hz : 0 ≤ z) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≤ 101*m) (U : ℝ) :
    ∑ n ∈ S, z ^ n / n.factorial * sizeMass m n U ≤ treeFee z U := by
  refine (Finset.sum_le_sum (fun n hn => weighted_size hm (hS n hn) hz U)).trans ?_
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (geom_half _) (seriesFee_pos _ _).le

/-- §3.10, l:treesum, with arbitrary labelling size bound ≤ 101m. -/
theorem lemma_3_11_treesum (hz : 0 < z) (U : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m k : ℕ), 0 < m → k ≤ 101*m →
      ∑ n ∈ Finset.Icc 1 k, z ^ n / n.factorial *
        sizeMass m n U ≤ C :=
  ⟨treeFee z U,mul_pos (seriesFee_pos _ _) (by norm_num), fun _ _ hm h =>
    treesum hm hz.le _ (fun _ hn => (Finset.mem_Icc.mp hn).2.trans h) U⟩

lemma card_trees (V : Type) [Fintype V] : Fintype.card (Trees V) ≤
    Fintype.card V ^ Fintype.card V := by
  refine le_trans (Fintype.card_le_of_injective (fun t : Trees V => up t.2) ?_)
    (Fintype.card_fun.le)
  exact fun s t h => Subtype.ext (same_parent s.2 t.2 (center s.2) (center t.2) h)

lemma labelled_trees (V : Type) [Fintype V] (N : ℕ) :
    (N.choose (Fintype.card V) : ℝ) * Fintype.card (Trees V) ≤
    (Real.exp 1 * N) ^ Fintype.card V := by
  let n := Fintype.card V
  have ht := card_trees V
  calc
    _ ≤ ((N:ℝ)^n / n.factorial) * ((n:ℝ)^n) :=
      mul_le_mul (Nat.choose_le_pow_div n N) (by exact_mod_cast ht)
        (by positivity) (by positivity)
    _ = (n:ℝ)^n / n.factorial * N^n := by ring
    _ ≤ _ := by
      rw [mul_pow,←Real.exp_natCast_mul,mul_one]
      exact mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ (by positivity) _)
        (by positivity)

end
end CoulombR3.Section3.Counting
