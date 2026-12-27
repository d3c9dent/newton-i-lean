import CoulombR3.Section2.ReduceBlocks
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

namespace Blocks
variable {W E : Type} [Fintype W] [Fintype E]

def inside (l r : E → W) (S : Finset W) :=
  Finset.univ.filter fun i => l i ∈ S ∧ r i ∈ S

lemma side_positive (l r : E → W) (S : Finset W) (e : E)
    (bridge : ∀ i, i ≠ e → (l i ∈ S ↔ r i ∈ S))
    (core : ∀ x ∈ S, 2 ≤ deg l r x) : S.card ≤ (inside l r S).card := by
  have a : 2*S.card ≤ ∑ x ∈ S, deg l r x := by
    simpa [mul_comm] using Finset.sum_le_sum core
  unfold deg at a
  rw [Finset.sum_comm] at a
  have b (i : E) :
      (∑ x ∈ S, ((if l i = x then 1 else 0) + (if r i = x then 1 else 0))) ≤
      (if l i ∈ S ∧ r i ∈ S then 2 else 0) + (if i = e then 1 else 0) := by
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq]
    by_cases hi : i = e
    · subst i; split_ifs <;> simp_all
    · simp [hi,bridge i hi]; split <;> simp
  have c := a.trans (Finset.sum_le_sum (s:=Finset.univ) fun i _ => b i)
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _),smul_eq_mul] at c
  unfold inside
  omega

lemma bridge_budget (l r : E → W) (root : Option W) (S : Finset W) (e : E)
    (cut : l e ∈ S) (out : r e ∉ S)
    (bridge : ∀ i, i ≠ e → (l i ∈ S ↔ r i ∈ S))
    (core : ∀ x, root ≠ some x → 2 ≤ deg l r x)
    (side : ∀ x, root = some x → x ∈ S)
    (link : Linked l r) :
    let d₁ := (inside l r S).card+1-S.card
    let d₂ := (inside l r Sᶜ).card+1-Sᶜ.card
    componentBudget root.isSome d₁ + componentBudget false d₂ + 1 ≤
      componentBudget root.isSome (Fintype.card E + 1 - Fintype.card W) := by
  intro d₁ d₂
  let f := fun x => if x ∈ S then x else l e
  have connected : S.card ≤ (inside l r S).card+1 := by
    have sub : S ⊆ Finset.univ.image f := fun x hx =>
      Finset.mem_image.mpr ⟨x,Finset.mem_univ x,by simp [f,hx]⟩
    refine (Finset.card_le_card sub).trans (color_count l r link _ f ?_ (l e))
    intro i hi
    by_cases h : i = e
    · subst i; simp [f,cut,out]
    · have nr : r i ∉ S := fun u => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(bridge i h).mpr u,u⟩)
      simp [f,bridge i h,nr]
  have dis : Disjoint (inside l r S) (inside l r Sᶜ) := by
    simp [Finset.disjoint_left,inside]; grind
  have eq : inside l r S ∪ inside l r Sᶜ = Finset.univ.erase e := by
    ext i
    simp only [inside,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl,
      Finset.mem_erase,and_true]
    by_cases h : i = e
    · subst i; simp [cut,out]
    · simp [h,bridge i h]; tauto
  have num := Finset.card_union_of_disjoint dis
  rw [eq,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ] at num
  have ep : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e⟩
  have vv := Finset.card_compl_add_card S
  have p := side_positive l r Sᶜ e (fun i h => by simp [bridge i h])
    (fun x hx => core x (fun h => (Finset.mem_compl.mp hx) (side x h)))
  have dp : 1 ≤ d₂ := by unfold d₂; omega
  rw [show Fintype.card E + 1 - Fintype.card W = d₁+d₂ by unfold d₁ d₂; omega]
  cases root with
  | some x => exact deletion_budget_bridge_rooted _ _ dp
  | none =>
    have pos := side_positive l r S e bridge (fun x _ => core x (by simp))
    exact deletion_budget_bridge_unrooted _ _ (by unfold d₁; omega) dp

end Blocks

end
end CoulombR3.Section2.Reduction

