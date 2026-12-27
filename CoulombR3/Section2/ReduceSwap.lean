import CoulombR3.Section2.ReduceRootStop
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

namespace Blocks
variable {H A : SimpleGraph V}
def trim (H A : SimpleGraph V) (Y : List (Sym2 V)) :=
  H.deleteEdges (A.edgeSet \ (restoreBridges A Y).edgeSet)

lemma swapped_tree (hc : H.Connected) (ae : A ≤ H) (P Q : List (Sym2 V))
    (p : (A.deleteEdges {e | e ∈ P}).IsAcyclic)
    (q : (A.deleteEdges {e | e ∈ Q}).IsAcyclic)
    (t : (trim H A P).IsTree) : (trim H A Q).IsTree := by
  have r := (remove_internal hc ae P p).2.2.2
  obtain ⟨c,_,_,s⟩ := remove_internal hc ae Q q
  change (trim H A Q).Connected at c
  change graphNullity (trim H A P) + _ = _ at r
  change graphNullity (trim H A Q) + _ = _ at s
  have z : graphNullity (trim H A Q) = 0 := by
    have u : graphNullity (trim H A P) = 0 := by
      unfold graphNullity
      rw [t.isAcyclic.ncard_edgeSet_add_card_connectedComponent,Nat.sub_self]
    omega
  unfold graphNullity at z
  rw [card_connectedComponent_eq_one_iff.mpr c] at z
  have le := c.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq] at le
  apply isTree_iff_connected_and_card.mpr
  refine ⟨c,?_⟩
  simp only [Nat.card_coe_set_eq]
  omega

theorem swap_restore (hc : H.Connected) (ae : A ≤ H) (P X Y : List (Sym2 V))
    (p : (A.deleteEdges {e | e ∈ P}).IsAcyclic)
    (q : (A.deleteEdges {e | e ∈ Y}).IsAcyclic)
    (outside : ∀ e ∈ X, e ∉ A.edgeSet ∧ e ∈ H.edgeSet)
    (inside : ∀ e ∈ Y, e ∈ A.edgeSet) (dx : X.Nodup) (dy : Y.Nodup)
    (t : (restoreBridges (trim H A P) X).IsTree) :
    (H.deleteEdges {e | e ∈ X++Y}).IsAcyclic ∧
      (restoreBridges H (X++Y)).IsTree ∧
      restoreBridges H (X++Y) ⊓ A = restoreBridges A Y := by
  let D := trim H A P
  let R := restoreBridges D X
  let B := R ⊔ A
  have rd : R ≤ D := restoreBridges_le ..
  have ta : restoreBridges A P ≤ A := restoreBridges_le ..
  have tr : restoreBridges A P ≤ R := by
    apply le_trans _ (survive D X)
    intro x y a
    unfold D trim
    rw [deleteEdges_adj,deleteEdges_adj]
    exact ⟨⟨ae (ta a),fun m => m.2 a⟩,fun m => (outside _ m).1 (ta a)⟩
  have eq : trim B A P = R := by
    apply le_antisymm
    · intro x y a
      rw [trim,deleteEdges_adj] at a
      rcases a.1 with h|h
      · exact h
      exact tr (show (restoreBridges A P).Adj x y from
        Classical.byContradiction fun n => a.2 ⟨h,n⟩)
    intro x y a
    have m := rd a
    unfold D at m
    rw [trim,deleteEdges_adj] at m ⊢
    exact ⟨Or.inl a,m.2⟩
  have st := swapped_tree (H:=B) (t.connected.mono (show R ≤ B from le_sup_left))
    le_sup_right P Y p q (by rw [eq]; exact t)
  have out (e) (m : e ∈ X) : e ∈ D.edgeSet ∧ e ∉ A.edgeSet := by
    obtain ⟨n,u⟩ := outside e m
    exact ⟨(Set.ext_iff.mp (H.edgeSet_deleteEdges _) e).mpr ⟨u,fun z => n z.1⟩,n⟩
  have upper := restore_join (D:=D) (deleteEdges_le _) ae
    (remove_internal hc ae P p).2.2.1 X Y out inside dx dy
  have other := restore_join (D:=H.deleteEdges A.edgeSet) (deleteEdges_le _) ae
    (by
      intro x y a
      by_cases h : A.Adj x y
      · exact Or.inr h
      exact Or.inl ((deleteEdges_adj ..).mpr ⟨a,h⟩)) X Y (by
        intro e m
        obtain ⟨n,u⟩ := outside e m
        rw [edgeSet_deleteEdges]
        exact ⟨⟨u,n⟩,n⟩) inside dx dy
  have le : restoreBridges H (X++Y) ≤ trim B A Y := by
    intro x y a
    rw [trim,deleteEdges_adj]
    refine ⟨(sup_le_sup_left (restoreBridges_le A Y) R) (upper a),?_⟩
    intro n
    rcases other a with h|h
    · exact ((deleteEdges_adj ..).mp (restoreBridges_le _ _ h)).2 n.1
    exact n.2 h
  have ac := st.isAcyclic.anti ((survive H (X++Y)).trans le)
  have tree := restoreBridges_isTree H hc (X++Y) ac
  have id := le_antisymm le ((isTree_iff_minimal_connected.mp st).2 tree.connected le)
  refine ⟨ac,tree,?_⟩
  rw [id]
  apply le_antisymm
  · intro x y a
    exact Classical.byContradiction fun n => ((deleteEdges_adj ..).mp a.1).2 ⟨a.2,n⟩
  apply le_inf _ (restoreBridges_le ..)
  intro x y a
  exact (deleteEdges_adj ..).mpr ⟨Or.inr (restoreBridges_le _ _ a),fun n => n.2 a⟩
end Blocks
end
end CoulombR3.Section2.Reduction


