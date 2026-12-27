import CoulombR3.Section2.WeightedGraph

/-!
# Section 2.7: Deleting a non-bridge edge

This file records the deterministic graph-theoretic facts used in the deletion part of the
selection theorem:
- deleting a non-bridge edge from a connected subgraph preserves connectedness;
- the rank drops by one, or by two when the deleted edge is distinguished.
-/

open scoped BigOperators
open scoped Classical
open Set

namespace SimpleGraph.Subgraph

variable {V : Type*} {G : SimpleGraph V}

/-- The edge in the vertex-set-coerced graph corresponding to an ambient edge belonging to a
subgraph. -/
lemma exists_coeEdge (H : G.Subgraph) (e : Sym2 V) (he : e ∈ H.edgeSet) :
    ∃ e' : Sym2 H.verts, Sym2.map (fun x : H.verts => (x : V)) e' = e := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    have huv : H.Adj u v := by simpa using he
    exact ⟨s(⟨u, H.edge_vert huv⟩, ⟨v, H.edge_vert huv.symm⟩), rfl⟩

noncomputable def coeEdge (H : G.Subgraph) (e : Sym2 V) (he : e ∈ H.edgeSet) :
    Sym2 H.verts :=
  Classical.choose (exists_coeEdge H e he)

lemma coeEdge_map (H : G.Subgraph) (e : Sym2 V) (he : e ∈ H.edgeSet) :
    Sym2.map (fun x : H.verts => (x : V)) (H.coeEdge e he) = e :=
  Classical.choose_spec (exists_coeEdge H e he)

lemma mem_edgeSet_deleteEdges {H : G.Subgraph} {s : Set (Sym2 V)} {e : Sym2 V} :
    e ∈ (H.deleteEdges s).edgeSet ↔ e ∈ H.edgeSet ∧ e ∉ s := by
  induction e using Sym2.ind with
  | _ u v =>
    simp [SimpleGraph.Subgraph.deleteEdges_adj]

lemma le_deleteEdges_of_le_of_not_mem {A H : G.Subgraph} {e : Sym2 V}
    (hAH : A ≤ H) (heA : e ∉ A.edgeSet) : A ≤ H.deleteEdges {e} := by
  constructor
  · intro v hv
    rw [SimpleGraph.Subgraph.deleteEdges_verts]
    exact hAH.1 hv
  · intro v w hvw
    rw [SimpleGraph.Subgraph.deleteEdges_adj]
    refine ⟨hAH.2 hvw, ?_⟩
    intro heq
    have hmemA : s(v, w) ∈ A.edgeSet := by simpa using hvw
    rw [Set.mem_singleton_iff] at heq
    exact heA (heq ▸ hmemA)

end SimpleGraph.Subgraph

namespace CoulombR3
namespace Section2

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

lemma walk_support_subset_verts {H : G.Subgraph} :
    ∀ {u v : V} (p : H.spanningCoe.Walk u v), u ∈ H.verts →
      ∀ x ∈ p.support, x ∈ H.verts := by
  intro u v p
  induction p with
  | nil =>
    intro hu x hx
    simp only [SimpleGraph.Walk.support, List.mem_singleton] at hx
    subst hx
    exact hu
  | @cons u w v hadj p' ih =>
    intro hu x hx
    simp only [SimpleGraph.Walk.support, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hu
    · have hw : w ∈ H.verts := H.edge_vert (by simpa using hadj.symm)
      exact ih hw x hx

/-- Deleting a non-bridge edge from a connected subgraph preserves connectedness. -/
lemma connected_deleteEdges_of_not_isBridge (H : G.Subgraph) (hc : H.Connected) {e : Sym2 V}
    (he : e ∈ H.edgeSet) (hbr : ¬ H.spanningCoe.IsBridge e) :
    (H.deleteEdges {e}).Connected := by
  classical
  have heSpan : e ∈ H.spanningCoe.edgeSet := by simpa using he
  have hnotall : ¬ ∀ ⦃u : V⦄ (p : H.spanningCoe.Walk u u), p.IsCycle → e ∉ p.edges := by
    intro hall
    exact hbr ((SimpleGraph.isBridge_iff_forall_cycle_notMem heSpan).mpr hall)
  push_neg at hnotall
  rcases hnotall with ⟨u, p, hp, hep⟩
  have hu : u ∈ H.verts := by
    cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | cons hadj rest => exact H.edge_vert (by simpa using hadj)
  have hsup : ∀ x ∈ p.support, x ∈ H.verts := walk_support_subset_verts p hu
  let q0 := p.induce H.verts hsup
  have hq0cycle : q0.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_induce]
    exact hp
  let q : H.coe.Walk ⟨u, hsup u p.start_mem_support⟩ ⟨u, hsup u p.end_mem_support⟩ := q0
  have hqcycle : q.IsCycle := hq0cycle
  have hmemq : ∃ e' ∈ q.edges, Sym2.map (fun x : H.verts => (x : V)) e' = e := by
    have hmap := SimpleGraph.Walk.map_induce (s := H.verts) p hsup
    have hmem : e ∈ (q0.map (SimpleGraph.Embedding.induce H.verts).toHom).edges := by
      rw [hmap]
      exact hep
    simp only [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
    rcases hmem with ⟨e', he'edges, he'map⟩
    refine ⟨e', he'edges, ?_⟩
    rw [SimpleGraph.Embedding.coe_toHom] at he'map
    have hfun : (⇑(SimpleGraph.Embedding.induce (G := H.spanningCoe) H.verts) : H.verts → V) =
        (fun x : H.verts => (x : V)) := rfl
    rw [hfun] at he'map
    exact he'map
  rcases hmemq with ⟨e', he'edges, he'map⟩
  have he'eq : e' = H.coeEdge e he := by
    apply Sym2.map.injective (f := (fun x : H.verts => (x : V))) Subtype.val_injective
    rw [he'map, H.coeEdge_map]
  have he'edge : e' ∈ H.coe.edgeSet := q.edges_subset_edgeSet he'edges
  have hnotbridge : ¬ H.coe.IsBridge e' := by
    intro hb
    have hnot : e' ∉ q.edges :=
      (SimpleGraph.isBridge_iff_forall_cycle_notMem he'edge).mp hb q hqcycle
    exact hnot he'edges
  have hconn := hc.coe.preconnected.connected_deleteEdges_of_not_isBridge hnotbridge
  have hpre : Sym2.map (fun x : H.verts => (x : V)) ⁻¹' ({e} : Set (Sym2 V)) = {e'} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hxeq : Sym2.map (fun x : H.verts => (x : V)) x = e := hx
      have : x = e' := by
        apply Sym2.map.injective (f := (fun x : H.verts => (x : V))) Subtype.val_injective
        rw [hxeq, he'map]
      exact this
    · intro hx
      rw [hx]
      exact he'map
  have hcoe : (H.deleteEdges {e}).coe = H.coe.deleteEdges {e'} := by
    rw [SimpleGraph.Subgraph.coe_deleteEdges_eq, hpre]
  refine ⟨?coe⟩
  rw [hcoe]
  exact hconn

/-! ### Deleting an edge from a stamped subgraph -/

/-- Delete the edge `e` from a stamped subgraph. -/
noncomputable def StampedSubgraph.deleteEdge (H : StampedSubgraph G S) (e : Sym2 V) :
    StampedSubgraph G S where
  sub := H.sub.deleteEdges {e}
  stamp := Function.update H.stamp e none
  stamp_support := by
    intro f
    by_cases hf : f = e
    · subst hf
      simp [SimpleGraph.Subgraph.mem_edgeSet_deleteEdges, Function.update]
    · have hupd : Function.update H.stamp e none f = H.stamp f :=
        Function.update_of_ne hf _ _
      rw [hupd, H.stamp_support f, SimpleGraph.Subgraph.mem_edgeSet_deleteEdges]
      constructor
      · intro h
        exact ⟨h, by simpa using hf⟩
      · rintro ⟨h, _⟩
        exact h

lemma edgeFinset_deleteEdge (H : StampedSubgraph G S) (e : Sym2 V) :
    edgeFinset (H.deleteEdge e) = (edgeFinset H).erase e := by
  ext f
  simp [StampedSubgraph.deleteEdge, mem_edgeFinset,
    SimpleGraph.Subgraph.mem_edgeSet_deleteEdges]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩

lemma edgeCount_deleteEdge_of_mem (H : StampedSubgraph G S) {e : Sym2 V}
    (he : e ∈ H.sub.edgeSet) :
    edgeCount (H.deleteEdge e) = edgeCount H - 1 := by
  rw [edgeCount_eq_card_edgeFinset, edgeFinset_deleteEdge]
  have hmem : e ∈ edgeFinset H := by simpa using he
  rw [Finset.card_erase_of_mem hmem, ← edgeCount_eq_card_edgeFinset]

lemma vertexCount_deleteEdge (H : StampedSubgraph G S) (e : Sym2 V) :
    vertexCount (H.deleteEdge e) = vertexCount H := rfl

lemma distinguishedCount_eq_filter_card (F : Finset (Sym2 V)) (H : StampedSubgraph G S) :
    distinguishedCount F H = (F.filter (fun e => e ∈ H.sub.edgeSet)).card := by
  classical
  unfold distinguishedCount
  have hset : H.sub.edgeSet ∩ (F : Set (Sym2 V)) =
      ((F.filter (fun e => e ∈ H.sub.edgeSet) : Finset (Sym2 V)) : Set (Sym2 V)) := by
    ext x
    simp [and_comm]
  rw [hset]
  exact Set.ncard_coe_finset _

lemma distinguishedCount_deleteEdge_of_mem (F : Finset (Sym2 V)) (H : StampedSubgraph G S)
    {e : Sym2 V} (he : e ∈ H.sub.edgeSet) :
    distinguishedCount F (H.deleteEdge e) =
      distinguishedCount F H - (if e ∈ F then 1 else 0) := by
  classical
  rw [distinguishedCount_eq_filter_card, distinguishedCount_eq_filter_card]
  have hfilter : F.filter (fun x => x ∈ (H.deleteEdge e).sub.edgeSet) =
      (F.filter (fun x => x ∈ H.sub.edgeSet)).erase e := by
    ext x
    simp [StampedSubgraph.deleteEdge, SimpleGraph.Subgraph.mem_edgeSet_deleteEdges]
    tauto
  rw [hfilter]
  by_cases heF : e ∈ F
  · have hmem : e ∈ F.filter (fun x => x ∈ H.sub.edgeSet) := by
      simp [heF, he]
    rw [Finset.card_erase_of_mem hmem]
    simp [heF]
  · have hnot : e ∉ F.filter (fun x => x ∈ H.sub.edgeSet) := by
      simp [heF]
    rw [Finset.erase_eq_of_notMem hnot]
    simp [heF]

/-- Deleting an edge from a connected stamped subgraph drops the rank by one, or by two when
the deleted edge is distinguished. -/
lemma stampedRank_deleteEdge (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    {e : Sym2 V} (he : e ∈ H.1.sub.edgeSet) :
    stampedRank F (H.1.deleteEdge e) =
      stampedRank F (H : StampedSubgraph G S) - 1 - (if e ∈ F then 1 else 0) := by
  classical
  have hvle := vertexCount_le_edgeCount_add_one H
  have hk : 1 ≤ edgeCount (H : StampedSubgraph G S) := by
    rw [edgeCount_eq_card_edgeFinset]
    exact Finset.card_pos.mpr ⟨e, by simpa using he⟩
  unfold stampedRank
  rw [edgeCount_deleteEdge_of_mem H.1 he, vertexCount_deleteEdge,
    distinguishedCount_deleteEdge_of_mem F H.1 he]
  split_ifs with heF
  · have hd : 1 ≤ distinguishedCount F (H : StampedSubgraph G S) := by
      rw [distinguishedCount_eq_filter_card]
      apply Finset.card_pos.mpr
      refine ⟨e, ?_⟩
      simp [heF, he]
    omega
  · omega

/-- Delete a non-bridge edge from a connected stamped subgraph. -/
noncomputable def ConnStampedSubgraph.deleteEdge (H : ConnStampedSubgraph G S) {e : Sym2 V}
    (he : e ∈ H.1.sub.edgeSet) (hbr : ¬ H.1.sub.spanningCoe.IsBridge e) :
    ConnStampedSubgraph G S :=
  ⟨H.1.deleteEdge e, by
    have h := connected_deleteEdges_of_not_isBridge H.1.sub H.2 he hbr
    change (H.1.deleteEdge e).sub.Connected
    simpa [StampedSubgraph.deleteEdge] using h⟩

lemma vertexCount_le_edgeCount_of_cyclic (H : ConnStampedSubgraph G S) {e : Sym2 V}
    (he : e ∈ H.1.sub.edgeSet) (hbr : ¬ H.1.sub.spanningCoe.IsBridge e) :
    vertexCount (H : StampedSubgraph G S) ≤ edgeCount (H : StampedSubgraph G S) := by
  let J := ConnStampedSubgraph.deleteEdge H he hbr
  have hvJ := vertexCount_le_edgeCount_add_one J
  have hkJ : edgeCount (J : StampedSubgraph G S) = edgeCount (H : StampedSubgraph G S) - 1 := by
    simpa [J, ConnStampedSubgraph.deleteEdge] using edgeCount_deleteEdge_of_mem H.1 he
  have hvJ' : vertexCount (J : StampedSubgraph G S) = vertexCount (H : StampedSubgraph G S) := by
    simp only [J, ConnStampedSubgraph.deleteEdge]
    exact vertexCount_deleteEdge H.1 e
  have hkpos : 1 ≤ edgeCount (H : StampedSubgraph G S) := by
    rw [edgeCount_eq_card_edgeFinset]
    exact Finset.card_pos.mpr ⟨e, by simpa using he⟩
  have : vertexCount (J : StampedSubgraph G S) ≤ edgeCount (J : StampedSubgraph G S) + 1 := hvJ
  rw [hvJ', hkJ] at this
  omega

lemma one_le_stampedRank_of_cyclic (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    {e : Sym2 V} (he : e ∈ H.1.sub.edgeSet)
    (hbr : ¬ H.1.sub.spanningCoe.IsBridge e) :
    1 ≤ stampedRank F (H : StampedSubgraph G S) := by
  have hvle := vertexCount_le_edgeCount_of_cyclic H he hbr
  unfold stampedRank
  omega

lemma two_le_stampedRank_of_cyclic_of_mem_F (F : Finset (Sym2 V))
    (H : ConnStampedSubgraph G S) {e : Sym2 V} (he : e ∈ H.1.sub.edgeSet)
    (hbr : ¬ H.1.sub.spanningCoe.IsBridge e) (heF : e ∈ F) :
    2 ≤ stampedRank F (H : StampedSubgraph G S) := by
  classical
  have hvle := vertexCount_le_edgeCount_of_cyclic H he hbr
  have hd : 1 ≤ distinguishedCount F (H : StampedSubgraph G S) := by
    rw [distinguishedCount_eq_filter_card]
    apply Finset.card_pos.mpr
    refine ⟨e, ?_⟩
    simp [heF, he]
  unfold stampedRank
  omega

end Section2
end CoulombR3
