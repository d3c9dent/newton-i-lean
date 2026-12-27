import NewtonI.Words.Layer

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Cycles
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 Sync
open scoped Classical Sym2
set_option maxRecDepth 3400
variable {V : Type} [Fintype V] {G D H : SimpleGraph V} {S : Finset (Sym2 V)}

omit [Fintype V] in
lemma edge_mem (h : loopSet H S) {e : Sym2 V} (he : e ∈ S) : e ∈ H.edgeSet := by
  obtain ⟨v,p,_,rfl⟩ := h
  exact p.edges_subset_edgeSet (List.mem_toFinset.mp he)

omit [Fintype V] in
lemma transfer (h : loopSet H S) (hs : ∀ e ∈ S, e ∈ D.edgeSet) : loopSet D S := by
  obtain ⟨v,p,hp,rfl⟩ := h
  have hi : ∀ e ∈ p.edges, e ∈ D.edgeSet := fun e he => hs e (List.mem_toFinset.mpr he)
  exact ⟨v,p.transfer D hi,hp.transfer _,by rw [Walk.edges_transfer]⟩

lemma rank_le (h : ∀ S, loopSet H S → ∀ e ∈ S, e ∈ D.edgeSet) :
    graphNullity H ≤ graphNullity D := by
  suffices ∀ n, graphNullity H ≤ n → graphNullity H ≤ graphNullity D from this _ le_rfl
  intro n
  induction n generalizing H D with
  | zero => exact fun hn => hn.trans (Nat.zero_le _)
  | succ n ih =>
    intro hn
    by_cases ac : H.IsAcyclic
    · exact (rank_drop_bound H H ac).trans (by simp)
    unfold IsAcyclic at ac
    push Not at ac
    obtain ⟨v,p,hp⟩ := ac
    have hl : loopSet H p.edges.toFinset := ⟨v,p,hp,rfl⟩
    obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < p.edges.toFinset.card by
      have := loop_card hl; omega)
    have u := drop_rank (cyclic_iff.mpr ⟨_,hl,he⟩)
    have v' := drop_rank (cyclic_iff.mpr ⟨_,transfer hl (h _ hl),he⟩)
    rw [← u,← v']
    apply Nat.add_le_add_right
    apply ih _ (by omega)
    intro T ht f hf
    rw [edgeSet_deleteEdges]
    have hm := edge_mem ht hf
    rw [edgeSet_deleteEdges] at hm
    exact ⟨h T (loop_mono (deleteEdges_le _) ht) f hf,hm.2⟩

end
end NewtonI.Cycles
