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


def resample [DecidableEq I] (i : I) (m : ℕ) :
    ((I → Fin m) × Fin m) ≃ ((I → Fin m) × Fin m) :=
  let f : (I → Fin m) × Fin m → (I → Fin m) × Fin m := fun p => (update p.1 i p.2, p.1 i)
  have hf : Function.Involutive f := by intro p; simp [f]
  ⟨f,f,hf,hf⟩

lemma resample_sum [DecidableEq I] (i : I) (f : (I → Fin m) → ℝ) :
    ∑ a, ∑ j, f (update a i j) = (m:ℝ) * ∑ a, f a := by
  have s := Fintype.sum_equiv (resample i m)
    (fun p => f (update p.1 i p.2)) (fun p => f p.1) (by intro; rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at s
  simpa [Finset.mul_sum] using s

lemma terminal_pair (tr : D.IsTree) {S : Finset V} (hs : S ⊆ comparisons D)
    (ne : S.Nonempty) :
    ∃ x ∈ S, ∃ u v, u ∉ S ∧ u ≠ v ∧ subNhd (core D) x = {u,v} := by
  obtain ⟨o⟩ := tr.connected.nonempty
  obtain ⟨x,hx,hm⟩ := Finset.exists_max_image S (D.dist o) ne
  obtain ⟨u,v,uv,eq⟩ := Finset.card_eq_two.mp
    (show (subNhd (core D) x).card = 2 from (Finset.mem_filter.mp (hs hx)).2)
  refine ⟨x,hx,?_⟩
  by_cases hu : u ∈ S
  · refine ⟨v,u,?_,uv.symm,eq.trans (Finset.pair_comm _ _)⟩
    intro hv
    have a : D.Adj x u := (doublePrune_le (graph D)).2
      (show (core D).Adj x u from (Finset.mem_filter.mp
        (show u ∈ subNhd (core D) x by simp [eq])).2)
    have b : D.Adj x v := (doublePrune_le (graph D)).2
      (show (core D).Adj x v from (Finset.mem_filter.mp
        (show v ∈ subNhd (core D) x by simp [eq])).2)
    have da := tr.dist_eq_dist_add_one_of_adj o a
    have db := tr.dist_eq_dist_add_one_of_adj o b
    have ha := hm u hu
    have hb := hm v hv
    exact uv ((exists_unique_treeParent D tr o x (by omega)).unique
      ⟨a, by omega⟩ ⟨b, by omega⟩)
  · exact ⟨u,v,hu,uv,eq⟩

end
end CoulombR3.Section3.Counting
