import CoulombR3.Section2.Sync
import CoulombR3.Section2.DominantBoundary
import CoulombR3.Section2.PrefixMass
open Filter SimpleGraph Set MeasureTheory
open scoped Classical Topology
namespace CoulombR3.Section2.Sync
variable {V : Type} [Fintype V] {D : SimpleGraph V}

def loopSet (D : SimpleGraph V) (S : Finset (Sym2 V)) : Prop :=
  ∃ (v : V) (p : D.Walk v v), p.IsCycle ∧ S = p.edges.toFinset

noncomputable def cyclic (D : SimpleGraph V) :=
  (Set.toFinite D.edgeSet).toFinset.filter fun e => ¬ D.IsBridge e

lemma cyclic_iff {e : Sym2 V} : e ∈ cyclic D ↔ ∃ S, loopSet D S ∧ e ∈ S := by
  rw [cyclic,Finset.mem_filter,Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨he,h⟩
    rw [isBridge_iff_forall_cycle_notMem he] at h
    push Not at h
    obtain ⟨v,p,hp,hm⟩ := h
    exact ⟨_,⟨v,p,hp,rfl⟩,List.mem_toFinset.mpr hm⟩
  · rintro ⟨_,⟨v,p,hp,rfl⟩,he⟩
    have h := List.mem_toFinset.mp he
    have a := p.edges_subset_edgeSet h
    exact ⟨a,fun hb => (isBridge_iff_forall_cycle_notMem a).mp hb p hp h⟩

lemma loop_mono {K : SimpleGraph V} {S : Finset (Sym2 V)} (h : K ≤ D)
    (a : loopSet K S) : loopSet D S := by
  obtain ⟨v,p,hp,rfl⟩ := a
  exact ⟨v,p.mapLe h,hp.mapLe h,by rw [Walk.edges_mapLe_eq_edges]⟩

lemma graph_count (K : SimpleGraph V) :
    Nat.card V ≤ K.edgeSet.ncard + Nat.card K.ConnectedComponent := by
  letI := Fintype.ofFinite K.ConnectedComponent
  rw [← sum_connectedComponent_ncard_edgeSet, ← K.sum_connectedComponent_ncard_supp,
    ← Fintype.card_eq_nat_card, Fintype.card_eq_sum_ones, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  exact c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one

lemma drop_rank {e : Sym2 V} (he : e ∈ cyclic D) :
    graphNullity (D.deleteEdges {e}) + 1 = graphNullity D := by
  obtain ⟨a,b⟩ := Finset.mem_filter.mp he
  have hc := card_connectedComponent_eq_of_reachable_iff (K₁:=D.deleteEdges {e}) (K₂:=D)
    fun _ _ => ⟨fun h => h.mono (deleteEdges_le _),fun h => h.reachable_deleteEdges_of_not_isBridge b⟩
  have h := graph_count (D.deleteEdges {e})
  have eq : (D.deleteEdges {e}).edgeSet.ncard + 1 = D.edgeSet.ncard := by
    have m : e ∈ D.edgeSet := (Set.Finite.mem_toFinset _).mp a
    have pos : 0 < D.edgeSet.ncard := (Set.ncard_pos (s:=D.edgeSet)).mpr ⟨e,m⟩
    rw [edgeSet_deleteEdges, Set.ncard_sdiff (singleton_subset_iff.mpr m) (Set.toFinite _),
      Set.ncard_singleton]; omega
  unfold graphNullity
  omega

lemma cover_step {e : Sym2 V} {S : Finset (Sym2 V)} (h : loopSet D S) (he : e ∈ S) :
    cyclic D ⊆ S ∪ cyclic (D.deleteEdges {e}) := by
  intro f hf
  rw [Finset.mem_union]
  by_cases hs : f ∈ S
  · exact Or.inl hs
  right
  have ne : f ≠ e := by rintro rfl; contradiction
  obtain ⟨v,p,hp,rfl⟩ := h
  have nmem : f ∉ p.edges := fun a => hs (List.mem_toFinset.mpr a)
  have hne : ¬(D.deleteEdges {f}).IsBridge e := by
    have hc := hp.toDeleteEdges D {f} (by intro x hx; simp; rintro rfl; contradiction)
    exact (Finset.mem_filter.mp (show e ∈ cyclic (D.deleteEdges {f}) from
      cyclic_iff.mpr ⟨_,⟨_,_,hc,rfl⟩,by simpa [Walk.toDeleteEdges,Walk.edges_transfer] using he⟩)).2
  obtain ⟨m,b⟩ := Finset.mem_filter.mp hf
  rw [Set.Finite.mem_toFinset] at m
  rw [cyclic,Finset.mem_filter,Set.Finite.mem_toFinset,edgeSet_deleteEdges]
  refine ⟨⟨m,by simpa using ne⟩,?_⟩
  induction f using Sym2.inductionOn with
  | _ x y =>
    rw [isBridge_iff,not_not,deleteEdges_deleteEdges,union_comm,← deleteEdges_deleteEdges]
    exact (not_not.mp (mt isBridge_iff.mpr b)).reachable_deleteEdges_of_not_isBridge hne

theorem cyclic_bound (k r : ℕ) (hr : graphNullity D ≤ r)
    (small : ∀ S, loopSet D S → S.card ≤ k) : (cyclic D).card ≤ r*k := by
  induction r generalizing D with
  | zero =>
    by_cases h : (cyclic D).Nonempty
    · obtain ⟨e,he⟩ := h
      have := drop_rank he
      omega
    simp [Finset.not_nonempty_iff_eq_empty.mp h]
  | succ r ih =>
    by_cases h : (cyclic D).Nonempty
    · obtain ⟨e,he⟩ := h
      obtain ⟨S,hs,hm⟩ := cyclic_iff.mp he
      have eq := drop_rank he
      have b := ih (D:=D.deleteEdges {e}) (by omega) fun T ht => small T (loop_mono (deleteEdges_le _) ht)
      have a := (Finset.card_le_card (cover_step hs hm)).trans (Finset.card_union_le _ _)
      rw [Nat.succ_mul]
      have := small S hs
      omega
    simp [Finset.not_nonempty_iff_eq_empty.mp h]


noncomputable def above (D : SimpleGraph V) (w : Sym2 V → ℝ) (x : ℝ) :=
  (subgraphAbove w (⊤ : D.Subgraph) x).spanningCoe

lemma mem_above {w : Sym2 V → ℝ} {x : ℝ} {e : Sym2 V} :
    e ∈ (above D w x).edgeSet ↔ e ∈ D.edgeSet ∧ x < w e := by
  rw [above,Subgraph.edgeSet_spanningCoe,mem_edgeSet_subgraphAbove_iff,Subgraph.edgeSet_top]

lemma rank_above (D : SimpleGraph V) (w : Sym2 V → ℝ) (x : ℝ) :
    cycleRankAbove w (⊤ : D.Subgraph) x = graphNullity (above D w x) := by
  let H := subgraphAbove w (⊤ : D.Subgraph) x
  let f : H.coe ≃g above D w x :=
    { toEquiv := Equiv.Set.univ V
      map_rel_iff' := by intros; rfl }
  unfold cycleRankAbove graphNullity
  rw [coe_edgeSet_ncard,Nat.card_congr f.connectedComponentEquiv,Nat.card_congr f.toEquiv]
  rw [show (above D w x).edgeSet = H.edgeSet from H.edgeSet_spanningCoe]

lemma rank_drop_bound (D K : SimpleGraph V) (hK : K.IsAcyclic) :
    graphNullity D ≤ (D.edgeSet \ K.edgeSet).ncard := by
  let L := D ⊓ K
  let H : D.Subgraph :=
    { verts := univ
      Adj := L.Adj
      adj_sub := fun h => h.1
      edge_vert := fun _ => mem_univ _
      symm := ⟨fun _ _ h => h.symm⟩ }
  let f : H.coe ≃g L :=
    { toEquiv := Equiv.Set.univ V
      map_rel_iff' := by intros; rfl }
  have a : H.coe.IsAcyclic := f.isAcyclic_iff.mpr (by
    intro v p hp; exact hK (p.mapLe (show L ≤ K from inf_le_right)) (hp.mapLe _))
  let w := fun _ : Sym2 V => (1:ℝ)
  have eq : above D w 0 = D := by ext u v; change (D.Adj u v ∧ (0:ℝ) < 1) ↔ _; simp
  rw [← show cycleRankAbove w (⊤ : D.Subgraph) 0 = graphNullity D by rw [rank_above,eq]]
  refine (cycleRankAbove_le_forest w (D:=H) (fun _ _ => mem_univ _) a 0).trans_eq ?_
  congr 1
  ext e
  have h : e ∈ H.edgeSet ↔ e ∈ D.edgeSet ∧ e ∈ K.edgeSet := by
    induction e using Sym2.inductionOn with | _ u v => rfl
  simp only [Set.mem_sdiff,h,mem_edgeSet_subgraphAbove_iff,w,Subgraph.edgeSet_top]
  grind

lemma rank_mono {K : SimpleGraph V} (le : K ≤ D) : graphNullity K ≤ graphNullity D := by
  let w := fun _ : Sym2 V => (1:ℝ)
  let H := kruskalForest w (⊤ : D.Subgraph)
  have ac : H.spanningCoe.IsAcyclic := by
    have hv : H.verts = univ := kruskalFold_verts _ _
    let f : H.coe ≃g H.spanningCoe :=
      { toEquiv := ⟨Subtype.val,fun v => ⟨v,by rw [hv]; trivial⟩,fun _ => rfl,fun _ => rfl⟩
        map_rel_iff' := by intros; rfl }
    exact f.isAcyclic_iff.mp (kruskalForest_isAcyclic _ _)
  have eq : above D w 0 = D := by ext u v; change (D.Adj u v ∧ (0:ℝ) < 1) ↔ _; simp
  refine (rank_drop_bound K _ ac).trans ?_
  rw [Subgraph.edgeSet_spanningCoe,← show cycleRankAbove w (⊤ : D.Subgraph) 0 = graphNullity D by
    rw [rank_above,eq],← kruskalForest_chords_above_ncard]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro e he
  exact ⟨(mem_edgeSet_subgraphAbove_iff _ _ _ _).mpr
    ⟨by rw [Subgraph.edgeSet_top]; exact SimpleGraph.edgeSet_mono le he.1,zero_lt_one⟩,he.2⟩


lemma path_tree {u v : V} (p : D.Walk u v) (hp : p.IsPath) :
    p.toSubgraph.coe.IsTree ∧ p.toSubgraph.edgeSet.ncard = p.length := by
  have ee : (Set.toFinite p.toSubgraph.edgeSet).toFinset = p.edges.toFinset := by
    ext; simp [Walk.edgeSet_toSubgraph,Walk.edgeSet]
  have vv : (Set.toFinite p.toSubgraph.verts).toFinset = p.support.toFinset := by
    ext; simp [Walk.mem_verts_toSubgraph]
  have h : p.toSubgraph.edgeSet.ncard = p.length := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _),ee,List.toFinset_card_of_nodup hp.edges_nodup,
      Walk.length_edges]
  refine ⟨SimpleGraph.isTree_iff_connected_and_card.mpr ⟨p.toSubgraph_connected.coe,?_⟩,h⟩
  rw [Nat.card_coe_set_eq,coe_edgeSet_ncard,h,Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card _ (Set.toFinite _),vv,List.toFinset_card_of_nodup hp.support_nodup,
    Walk.length_support]

lemma loop_card {S : Finset (Sym2 V)} (hs : loopSet D S) : 3 ≤ S.card := by
  obtain ⟨v,p,hp,rfl⟩ := hs
  rw [List.toFinset_card_of_nodup hp.edges_nodup,Walk.length_edges]
  exact (Walk.isCycle_iff_isPath_tail_and_le_length.mp hp).2

lemma loop_small {k : ℕ} {N ζ δ : ℝ} (hn : 1 < N) (hz : 0 < ζ) (hd : -1 < δ)
    (hk : 1+δ ≤ ((k-1:ℕ):ℝ)*ζ) (w : Sym2 V → ℝ)
    (tree : ∀ H : D.Subgraph, H.Connected → H.coe.IsAcyclic → H.edgeSet.ncard ≤ k →
      ∏ e ∈ (Set.toFinite H.edgeSet).toFinset, w e ≤ N^(1+δ))
    (S : Finset (Sym2 V)) (hs : loopSet D S) (heavy : ∀ e ∈ S, N^ζ < w e) :
    S.card < k := by
  obtain ⟨v,p,hp,rfl⟩ := hs
  rw [List.toFinset_card_of_nodup hp.edges_nodup,Walk.length_edges]
  by_contra! h
  have hpos : 0 < k := by
    by_contra! b
    have : k-1=0 := by omega
    rw [this,Nat.cast_zero] at hk
    linarith
  let q := p.take (k-1)
  have len : q.length = k-1 := by
    rw [← Walk.length_edges,Walk.edges_take,List.length_take,Walk.length_edges,min_eq_left (by omega)]
  obtain ⟨ht,he⟩ := path_tree q (hp.isPath_take (by omega))
  rw [len] at he
  have z := tree _ q.toSubgraph_connected ht.isAcyclic (by omega)
  have b := heavy_tree_edgeCount_lt hn hz hd hk w _ (by
    intro e hmem
    apply heavy
    rw [List.mem_toFinset]
    rw [Set.Finite.mem_toFinset,Walk.edgeSet_toSubgraph] at hmem
    change e ∈ q.edges at hmem
    rw [Walk.edges_take] at hmem
    exact List.mem_of_mem_take hmem) z
  rw [← Set.ncard_eq_toFinset_card,he] at b
  exact (lt_irrefl _ b)

end CoulombR3.Section2.Sync




