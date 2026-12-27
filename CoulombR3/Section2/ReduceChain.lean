import CoulombR3.Section2.Reduce
import CoulombR3.Section2.DominantCap
import CoulombR3.Section2.SyncComponents
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [fv : Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

lemma boundary (ca : A.Connected) (cj : J.Connected) (sub : J ≤ A) (ne : J.verts ≠ A.verts) :
    ∃ u ∈ J.verts, ∃ v ∉ J.verts, A.Adj u v := by
  obtain ⟨v,hv,hv'⟩ := Set.not_subset.mp (show ¬ A.verts ⊆ J.verts from
    fun h => ne (Set.Subset.antisymm sub.1 h))
  obtain ⟨u,hu⟩ := cj.nonempty
  obtain ⟨p⟩ := ca.coe.preconnected ⟨u,sub.1 hu⟩ ⟨v,hv⟩
  obtain ⟨d,_,h,k⟩ := p.exists_boundary_dart {x | x.val ∈ J.verts} hu hv'
  exact ⟨d.fst.val,h,d.snd.val,k,d.adj⟩

include fv in
lemma extend (finiteV : Finite V) {J : G.Subgraph} (ca : A.Connected) (tj : J.coe.IsTree) (sub : J ≤ A) :
    ∃ T : G.Subgraph, J ≤ T ∧ T ≤ A ∧ T.verts = A.verts ∧ T.coe.IsTree := by
  by_cases eq : J.verts = A.verts
  · exact ⟨J,le_rfl,sub,eq,tj⟩
  have cj := Subgraph.connected_iff'.mpr tj.connected
  obtain ⟨u,hu,v,hv,h⟩ := boundary ca cj sub eq
  let K := J ⊔ G.subgraphOfAdj (A.adj_sub h)
  have ka : K ≤ A := sup_le sub (SimpleGraph.subgraphOfAdj_le_of_adj A h)
  have tk : K.coe.IsTree := ⟨(touch_conn29 J cj hu _).coe,leaf29 J tj hu hv _⟩
  obtain ⟨T,x,y,z,t⟩ := extend finiteV ca tk ka
  exact ⟨T,le_sup_left.trans x,y,z,t⟩
termination_by A.verts.ncard - J.verts.ncard
decreasing_by
  letI := finiteV
  have hle := Set.ncard_le_ncard ka.1 (Set.toFinite _)
  change A.verts.ncard - K.verts.ncard < _
  unfold K at hle ⊢
  rw [Subgraph.verts_sup, SimpleGraph.subgraphOfAdj_verts,show J.verts ∪ {u,v} = insert v J.verts by ext; simp; grind,Set.ncard_insert_of_notMem hv] at hle ⊢
  omega

lemma singleton_tree (x : V) : (G.singletonSubgraph x).coe.IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨Subgraph.singletonSubgraph_connected.coe,?_⟩
  rw [Nat.card_coe_set_eq,coe_edgeSet_ncard,Nat.card_coe_set_eq]
  simp

lemma intermediate {J : G.Subgraph} (F : Finset (Sym2 V)) (ca : A.Connected) (cj : J.Connected)
    (sub : J ≤ A) {g : ℕ} (lo : seedRank29 F J ≤ g+1) (hi : g ≤ seedRank29 F A) :
    ∃ H : G.Subgraph, H ≤ A ∧ H.Connected ∧ g ≤ seedRank29 F H ∧ seedRank29 F H ≤ g+1 := by
  by_cases done : g ≤ seedRank29 F J
  · exact ⟨J,sub,cj,done,lo⟩
  have next : ∃ u ∈ J.verts, ∃ v, A.Adj u v ∧ s(u,v) ∉ J.edgeSet := by
    by_cases eq : J.verts = A.verts
    · by_contra! bad
      have rev : A ≤ J := ⟨eq.ge,fun {u v} h => bad u (eq.ge (A.edge_vert h)) v h⟩
      exact done ((le_antisymm sub rev).symm ▸ hi)
    obtain ⟨u,hu,v,hv,h⟩ := boundary ca cj sub eq
    exact ⟨u,hu,v,h,fun he => hv (J.edge_vert (J.adj_symm he))⟩
  obtain ⟨u,hu,v,h,miss⟩ := next
  let K := J ⊔ G.subgraphOfAdj (A.adj_sub h)
  have ka : K ≤ A := sup_le sub (SimpleGraph.subgraphOfAdj_le_of_adj A h)
  have ke : K.edgeSet.ncard = J.edgeSet.ncard+1 := by
    dsimp [K]; rw [touch_edges29,Set.ncard_insert_of_notMem miss]
  have kv : J.verts.ncard ≤ K.verts.ncard := Set.ncard_le_ncard (show J ≤ K from le_sup_left).1
  have km : mark29 F K ≤ mark29 F J + 1 := by
    unfold mark29
    dsimp [K]
    rw [touch_edges29]
    apply le_trans _ (Set.ncard_insert_le s(u,v) (J.edgeSet ∩ (F : Set _)))
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro e he
    exact he.1.imp_right (fun x => ⟨x,he.2⟩)
  have up : seedRank29 F K ≤ g+1 := by
    unfold seedRank29 at done ⊢
    rw [Nat.card_coe_set_eq] at done ⊢
    omega
  exact intermediate F ca (touch_conn29 J cj hu _) ka up hi
termination_by A.edgeSet.ncard - J.edgeSet.ncard
decreasing_by
  have := Set.ncard_le_ncard (Subgraph.edgeSet_mono ka) (Set.toFinite _)
  change A.edgeSet.ncard - K.edgeSet.ncard < _
  omega

end
end CoulombR3.Section2.Reduction





