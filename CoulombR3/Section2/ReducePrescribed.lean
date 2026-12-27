import CoulombR3.Section2.ReduceAll
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
variable {e : Sym2 V}

lemma prescribed (c : G.Connected) (he : e ∈ cyclic G) (L : List (Sym2 V)) :
    (G.deleteEdges {e}).Connected ∧ graphNullity (G.deleteEdges {e}) + 1 = graphNullity G ∧
    restoreBridges G (e :: L) = restoreBridges (G.deleteEdges {e}) L ∧
    e ∉ (restoreBridges G (e :: L)).edgeSet := by
  have b := (Finset.mem_filter.mp he).2
  refine ⟨c.preconnected.connected_deleteEdges_of_not_isBridge b,drop_rank he,?_⟩
  rw [restoreBridges,if_neg (fun h => b h.2)]
  refine ⟨rfl,?_⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    intro h
    have a := (restoreBridges_le _ L) h
    rw [deleteEdges_adj] at a
    exact a.2 rfl

lemma unique_loop (rank : graphNullity G = 1) {S : Finset (Sym2 V)} (loop : loopSet G S) :
    cyclic G = S := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < S.card by have := loop_card loop; omega)
  have hr := drop_rank (cyclic_iff.mpr ⟨S,loop,he⟩)
  refine Finset.Subset.antisymm ?_ (fun f hf => cyclic_iff.mpr ⟨S,loop,hf⟩)
  intro f hf
  rcases Finset.mem_union.mp (cover_step loop he hf) with a|a
  · exact a
  have := drop_rank a
  omega

lemma cyclic_neighbor {u v : V} (h : s(u,v) ∈ cyclic G) :
    ∃ x, G.Adj v x ∧ s(v,x) ≠ s(u,v) ∧ s(v,x) ∈ cyclic G := by
  obtain ⟨m,b⟩ := Finset.mem_filter.mp h
  have uv : G.Adj u v := (Set.Finite.mem_toFinset _).mp m
  rw [isBridge_iff,not_not] at b
  let p := b.symm.some.toPath
  let sub : G.deleteEdges {s(u,v)} ≤ G := deleteEdges_le _
  have miss : s(u,v) ∉ p.val.edges := by
    intro a
    have m' := p.val.edges_subset_edgeSet a
    rw [edgeSet_deleteEdges] at m'
    exact m'.2 rfl
  have nz : p.val.edges ≠ [] := by
    intro a
    exact uv.ne (Walk.eq_of_length_eq_zero (p:=p.val) (by rw [← Walk.length_edges,a]; rfl)).symm
  have head := List.head_mem nz
  rw [Walk.head_edges_eq_mk_start_snd nz] at head
  have cyc := (Walk.cons_isCycle_iff (p.val.mapLe sub) uv).mpr
    ⟨p.property.mapLe sub,by rwa [Walk.edges_mapLe_eq_edges]⟩
  refine ⟨p.val.snd,sub (p.val.edges_subset_edgeSet head),fun eq => miss ((congrArg (fun a => a ∈ p.val.edges) eq).mp head),
    cyclic_iff.mpr ⟨_,⟨_,_,cyc,rfl⟩,?_⟩⟩
  rw [List.mem_toFinset,Walk.edges_cons,Walk.edges_mapLe_eq_edges]
  exact List.mem_cons_of_mem _ head

theorem rank_one (c : G.Connected) (rank : graphNullity G = 1) (w : Sym2 V → ℝ)
    (F : Finset (Sym2 V)) (peak : ∀ u v, s(u,v) ∈ F → G.Adj u v →
      ∀ x, G.Adj v x → s(v,x) ≠ s(u,v) → w s(v,x) < w s(u,v)) :
    ∃ e ∈ cyclic G, e ∉ F ∧ (∀ f ∈ cyclic G, w e ≤ w f) ∧
      (G.deleteEdges {e}).IsTree ∧ restoreBridges G [e] = G.deleteEdges {e} ∧
      (∀ S, loopSet G S → e ∈ S) := by
  have one : Nat.card G.ConnectedComponent = 1 := card_connectedComponent_eq_one_iff.mpr c
  have bad : ¬ G.IsAcyclic := by
    intro h
    have z := h.ncard_edgeSet_add_card_connectedComponent
    unfold graphNullity at rank
    omega
  obtain ⟨x,p,hp⟩ := not_isAcyclic_iff_exists_isCycle.mp bad
  have loop : loopSet G p.edges.toFinset := ⟨x,p,hp,rfl⟩
  have ne : (cyclic G).Nonempty := by
    rw [unique_loop rank loop,← Finset.card_pos]
    have := loop_card loop
    omega
  obtain ⟨e,he,minimal⟩ := Finset.exists_min_image _ w ne
  obtain ⟨cc,hr,eq,_⟩ := prescribed c he []
  refine ⟨e,he,?_,minimal,?_,eq,fun S s => by rwa [← unique_loop rank s]⟩
  · intro fe
    clear eq cc hr
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨y,a,b,h⟩ := cyclic_neighbor he
      exact (minimal _ h).not_gt (peak u v fe ((Set.Finite.mem_toFinset _).mp
        (Finset.mem_filter.mp he).1) y a b)
  · apply isTree_iff_connected_and_card.mpr
    have cv := graph_count (G.deleteEdges {e})
    have ce : Nat.card (G.deleteEdges {e}).ConnectedComponent = 1 :=
      card_connectedComponent_eq_one_iff.mpr cc
    refine ⟨cc,?_⟩
    rw [Nat.card_coe_set_eq]
    unfold graphNullity at hr rank
    omega

end
end CoulombR3.Section2.Reduction



