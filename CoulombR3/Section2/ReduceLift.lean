import CoulombR3.Section2.ReduceRun
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) liveEq (D M : SimpleGraph V) : DecidableEq (Live D M) := fun x y => Classical.propDecidable (x = y)
def liftGraph (S : Finset (Live D M)) : SimpleGraph V :=
  M ⊔ fromEdgeSet ((fun e : Live D M => e.val) '' (↑S : Set (Live D M)))

lemma original (sub : M ≤ D) : liftGraph (D:=D) (M:=M) Finset.univ = D := by
  ext x y
  rw [liftGraph,sup_adj]
  rw [fromEdgeSet_adj]
  constructor
  · rintro (h | ⟨⟨e,_,eq⟩,_⟩)
    · exact sub h
    rw [← mem_edgeSet,← eq]; exact e.property.1
  intro h
  by_cases m : M.Adj x y
  · exact .inl m
  exact .inr ⟨⟨⟨_,h,m⟩,Finset.mem_univ _,rfl⟩,h.ne⟩

lemma leaf_cut {S : Finset (Live D M)} {root : Option M.ConnectedComponent}
    {e : Live D M} {v} (h : Leaf left right root S v e) :
    ¬ (liftGraph (S.erase e)).Reachable (ends e.val).1 (ends e.val).2 := by
  let P (x : V) := M.connectedComponentMk x = v
  have adj {x y : V} (a : (liftGraph (S.erase e)).Adj x y) : P x ↔ P y := by
    rw [liftGraph,sup_adj] at a
    rcases a with m|a
    · unfold P; rw [ConnectedComponent.sound m.reachable]
    rw [fromEdgeSet_adj] at a
    obtain ⟨⟨f,hf,eq⟩,_⟩ := a
    have no := (leaf_free h).2 f hf
    unfold touches left right at no
    have p := (ends_eq f.val).trans eq
    unfold P
    rcases Sym2.eq_iff.mp p with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] at no <;> tauto
  have prop {x y : V} (p : (liftGraph (S.erase e)).Walk x y) : P x ↔ P y := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (adj h).trans ih
  intro reach
  have eq : left e = v ↔ right e = v := prop reach.some
  have a := h.2.2.1
  unfold touches at a
  exact (leaf_free h).1 (by grind)

lemma peel_lift {S K : Finset (Live D M)} {root : Option M.ConnectedComponent} {L}
    (p : Pruned left right root S K L) (ac : (liftGraph K).IsAcyclic) :
    (liftGraph S).IsAcyclic := by
  induction p with
  | stop => exact ac
  | @step v e S J L h p ih =>
    have new := (ih ac).sup_edge_of_not_reachable (leaf_cut h)
    apply new.anti
    intro x y a
    rw [liftGraph,sup_adj] at a
    rcases a with m|a
    · exact Or.inl (Or.inl m)
    rw [fromEdgeSet_adj] at a
    obtain ⟨⟨f,hf,eq⟩,ne⟩ := a
    by_cases fe : f = e
    · subst f
      apply Or.inr
      have q := (ends_eq e.val).trans eq
      simp only [SimpleGraph.edge,fromEdgeSet_adj,Set.mem_singleton_iff]
      exact ⟨q.symm,ne⟩
    exact Or.inl (Or.inr ((fromEdgeSet_adj ..).mpr ⟨⟨f,Finset.mem_erase.mpr ⟨fe,hf⟩,eq⟩,ne⟩))

lemma lift_delete (sub : M ≤ D) (L : List (Live D M)) :
    liftGraph (Finset.univ \ L.toFinset) = D.deleteEdges {e | e ∈ L.map Subtype.val} := by
  ext x y
  simp only [liftGraph,sup_adj,fromEdgeSet_adj,deleteEdges_adj,Set.mem_setOf_eq,
    List.mem_map,Set.mem_image,Finset.mem_coe,Finset.mem_sdiff,Finset.mem_univ,true_and,List.mem_toFinset]
  constructor
  · rintro (m|⟨⟨f,n,eq⟩,neq⟩)
    · refine ⟨sub m,?_⟩
      rintro ⟨f,_,eq⟩
      exact f.property.2 (eq.symm ▸ (show s(x,y) ∈ M.edgeSet from m))
    · refine ⟨by rw [← mem_edgeSet,← eq]; exact f.property.1,?_⟩
      rintro ⟨g,hg,eg⟩
      exact n ((Subtype.ext (eg.trans eq.symm) : g = f) ▸ hg)
  rintro ⟨a,b⟩
  by_cases m : M.Adj x y
  · exact .inl m
  exact .inr ⟨⟨⟨_,a,m⟩,fun h => b ⟨_,h,rfl⟩,rfl⟩,a.ne⟩
end Blocks

end
end CoulombR3.Section2.Reduction


