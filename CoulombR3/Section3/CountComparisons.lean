import CoulombR3.Section3.CountCore
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Counting
open Section1 Section2 SimpleGraph
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {m h n : ℕ} {z U : ℝ}


lemma compare_sub : comparisons D ⊆ nodes (core D) := by
  intro v hv
  rw [in_nodes]
  by_contra hn
  have a := (Finset.mem_filter.mp hv).2
  rw [subDeg_eq_zero_of_not_mem _ hn] at a
  contradiction

lemma height_pos (D : SimpleGraph V) : 1 ≤ height D := le_max_left _ _

lemma height_card (tr : D.IsTree) : height D ≤ Fintype.card V :=
  max_le (Fintype.card_pos_iff.mpr tr.connected.nonempty) (Finset.card_le_univ _)

lemma comparison_lower (tr : D.IsTree) (a : Tags D m)
    (ok : stampVariation (tagged D a) ≤ U) :
    (height D : ℝ) ≤ (comparisons D).card + 2 * U + 2 := by
  have nn := (stampVariation_nonneg _).trans ok
  have e := core_edges tr
  let b (s : Finset V) v := if v ∈ s then (1:ℝ) else 0
  have f (s : Finset V) : ∑ v, b s v = s.card := by
    simp [b]
  have x : ∑ v, (subDeg (core D) v : ℝ) ≤
      ∑ v, (b (nodes (core D)) v + b (comparisons D) v +
          2 * vertexVariation (tagged D a) v) := by
    apply Finset.sum_le_sum
    intro v _
    have nn' := vertexVariation_nonneg (tagged D a) v
    by_cases hv : v ∈ (core D).verts
    · by_cases d : 3 ≤ subDeg (core D) v
      · have dv : vertexVariation (tagged D a) v = (subDeg (core D) v:ℝ) - 2 :=
          ite_eq_left d
        have dp : (3:ℝ) ≤ subDeg (core D) v := by exact_mod_cast d
        have dn : subDeg (core D) v ≠ 2 := by omega
        simp [b,hv,comparisons,dn,dv]
        linarith
      · by_cases dd : subDeg (core D) v = 2
        · simp [b,hv,comparisons,dd]
          linarith
        · have dp : (subDeg (core D) v:ℝ) ≤ 1 := by exact_mod_cast (show subDeg (core D) v ≤ 1 by omega)
          simp [b,hv,comparisons,dd]
          linarith
    · simp [b,hv,comparisons,subDeg_eq_zero_of_not_mem _ hv]
      exact nn'
  rw [←Nat.cast_sum,Diagonal.degree_sum,Finset.sum_add_distrib,
    Finset.sum_add_distrib,f,f,← Finset.mul_sum] at x
  have ep : ((nodes (core D)).card:ℝ) ≤ (Diagonal.edges (core D)).card + 1 := by
    exact_mod_cast e
  push_cast at x
  unfold stampVariation at ok
  rw [height,Nat.cast_max,Nat.cast_one]
  apply max_le <;> linarith [Nat.cast_nonneg (α:=ℝ) (comparisons D).card]

end
end CoulombR3.Section3.Counting
