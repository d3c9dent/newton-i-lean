import CoulombR3.Section2.ReduceMove
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

lemma d_mono {J : G.Subgraph} (ca : A.Connected) (cj : J.Connected) (sub : J ≤ A) :
    d J ≤ d A := by
  by_cases eq : J.verts = A.verts
  · unfold d
    rw [eq]
    have := Set.ncard_le_ncard (Subgraph.edgeSet_mono sub)
    omega
  obtain ⟨u,hu,v,hv,h⟩ := boundary ca cj sub eq
  let K := J ⊔ G.subgraphOfAdj (A.adj_sub h)
  have ka : K ≤ A := sup_le sub (SimpleGraph.subgraphOfAdj_le_of_adj A h)
  have miss : s(u,v) ∉ J.edgeSet := fun he => hv (J.edge_vert (J.adj_symm he))
  have ke : K.edgeSet.ncard = J.edgeSet.ncard+1 := by
    unfold K; rw [touch_edges29,Set.ncard_insert_of_notMem miss]
  refine le_trans ?_ (d_mono ca (touch_conn29 J cj hu _) ka)
  change d J ≤ d K
  unfold d
  rw [ke,show K.verts = insert v J.verts from touch_verts29 J hu _,Set.ncard_insert_of_notMem hv]
  omega
termination_by A.edgeSet.ncard - J.edgeSet.ncard
decreasing_by
  have := Set.ncard_le_ncard (Subgraph.edgeSet_mono ka) (Set.toFinite _)
  change A.edgeSet.ncard - K.edgeSet.ncard < _
  omega

theorem exterior {N η α b : ℝ} {w : Sym2 V → ℝ} {g k : ℕ} {I : G.Subgraph}
    (endA : Ended N η α b w g k I A) (hk : 8 ≤ k)
    {u v : V} (uv : G.Adj u v) (out : s(u,v) ∉ A.edgeSet)
    (p : G.Walk v u) (cyc : (Walk.cons uv p).IsCycle)
    (present : ∀ e ∈ (Walk.cons uv p).edges, e ∉ A.edgeSet → N^(-(4*α)) ≤ w e)
    (hit : ∃ e ∈ p.edges, e ∈ A.edgeSet) :
    8 ≤ (p.edges.toFinset \ edges A).card := by
  by_contra! small
  have ca := endA.2.2.2.1
  obtain ⟨e,he,ha⟩ := hit
  have hp : e ∈ p.toSubgraph.edgeSet := by rw [Walk.edgeSet_toSubgraph]; exact he
  have common : (A ⊓ p.toSubgraph).verts.Nonempty := by
    clear he
    induction e using Sym2.inductionOn with
    | _ i j => exact ⟨i,A.edge_vert ha,p.toSubgraph.edge_vert hp⟩
  let L := A ⊔ p.toSubgraph
  have cl : L.Connected := Subgraph.connected_sup ca.preconnected p.toSubgraph_connected.preconnected common
  have hu : u ∈ L.verts := Or.inr (by simp)
  have hv : v ∈ L.verts := Or.inr (by simp)
  have miss : s(u,v) ∉ L.edgeSet := by
    unfold L; rw [Subgraph.edgeSet_sup,Walk.edgeSet_toSubgraph]
    exact fun h => h.elim out ((Walk.cons_isCycle_iff p uv).mp cyc).2
  let K := L ⊔ G.subgraphOfAdj uv
  have inc : d A < d K := by
    apply lt_of_le_of_lt (d_mono cl ca le_sup_left)
    have sz := cl.coe.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,coe_edgeSet_ncard] at sz
    unfold d K
    rw [touch_edges29,Set.ncard_insert_of_notMem miss,touch_verts29 _ hu,Set.insert_eq_of_mem hv]
    omega
  have sub : edges K \ edges A ⊆ insert s(u,v) (p.edges.toFinset \ edges A) := by
    intro f
    simp [edges,K,L,Walk.edgeSet]; tauto
  have num : (edges K \ edges A).card ≤ 8 :=
    (Finset.card_le_card sub).trans ((Finset.card_insert_le ..).trans (by omega))
  apply endA.2.1 K
  refine .inr ⟨le_sup_left.trans le_sup_left,touch_conn29 _ cl hu uv,inc,num.trans hk,?_,?_⟩
  · intro f hf
    apply present
    · have := sub hf
      simp at this
      simp; tauto
    · simpa [edges] using (Finset.mem_sdiff.mp hf).2
  · exact (Finset.card_filter_le ..).trans (num.trans (by have : 0 < (g+1)^2 := (by positivity); omega))

theorem no_root_core {N η α b a b' : ℝ} {w : Sym2 V → ℝ} {g k : ℕ} {I : G.Subgraph}
    (hn : 1 < N) (ha : 0 < α) (small : a < α) (hb : b ≤ b')
    (endA : Ended N η α b w g k I A) (sub : A ≤ J) (cj : J.Connected)
    (inc : d A < d J) (sz : (edges J \ edges A).card ≤ k)
    (lo : ∀ e ∈ edges J \ edges A, N^(-a) < w e)
    (X : Finset (Sym2 V)) (bound : X.card ≤ 6*g)
    (hi : ∀ e ∈ edges J \ edges A, e ∉ X → N^b' < w e) : False := by
  apply endA.2.1 J
  refine .inr ⟨sub,cj,inc,sz,fun e he =>
    (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith : -(4*α) ≤ -a)).trans (lo e he).le,?_⟩
  refine (Finset.card_le_card (t:=X) ?_).trans (bound.trans ?_)
  · intro e he
    obtain ⟨inJ,h⟩ := Finset.mem_filter.mp he
    by_contra miss
    exact h.not_ge ((Real.rpow_le_rpow_of_exponent_le hn.le hb).trans (hi e inJ miss).le)
  · nlinarith [Nat.zero_le g]

end
end CoulombR3.Section2.Reduction


