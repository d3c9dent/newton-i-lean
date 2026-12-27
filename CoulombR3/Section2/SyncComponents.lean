import CoulombR3.Section2.SyncLags
open Filter SimpleGraph Set MeasureTheory
open scoped Classical Topology
namespace CoulombR3.Section2.Sync
variable {V : Type} [Fintype V] {D : SimpleGraph V}

lemma grow (C : D.ConnectedComponent) {m : ℕ} (hm : m < C.supp.ncard) :
    ∃ H : D.Subgraph, H.Connected ∧ H.edgeSet.ncard = m ∧ H.verts.ncard = m+1 ∧
      ∃ x ∈ C.supp, x ∈ H.verts := by
  induction m with
  | zero =>
    obtain ⟨x,hx⟩ := C.nonempty_supp
    refine ⟨D.singletonSubgraph x,Subgraph.singletonSubgraph_connected,?_,?_,x,hx,?_⟩ <;> simp
  | succ m ih =>
    obtain ⟨H,con,he,hv,x,hx,hx'⟩ := ih (by omega)
    obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp (show ¬ C.supp ⊆ H.verts from
      fun sub => by have := Set.ncard_le_ncard sub; omega)
    obtain ⟨p⟩ := C.reachable_of_mem_supp hx hy
    obtain ⟨d,_,u,v⟩ := p.exists_boundary_dart H.verts hx' hy'
    let q : D.Walk d.fst d.snd := .cons d.adj .nil
    have qv : q.toSubgraph.verts = {d.fst,d.snd} := by
      ext; simp [q]
    have qe : q.toSubgraph.edgeSet = {s(d.fst,d.snd)} := by
      ext; simp [Walk.edgeSet,q]
    have miss : s(d.fst,d.snd) ∉ H.edgeSet := fun h => v (H.edge_vert (H.adj_symm h))
    refine ⟨H ⊔ q.toSubgraph,Subgraph.connected_sup con.preconnected
      q.toSubgraph_connected.preconnected ⟨d.fst,u,by rw [qv]; simp⟩,?_,?_,x,hx,Or.inl hx'⟩
    · rw [Subgraph.edgeSet_sup,qe,union_comm,singleton_union,Set.ncard_insert_of_notMem miss,he]
    · rw [Subgraph.verts_sup,qv,show H.verts ∪ {d.fst,d.snd} = insert d.snd H.verts by
        ext; simp; grind,Set.ncard_insert_of_notMem v,hv]

lemma component_small {k : ℕ} {N ζ δ : ℝ} (hn : 1 < N) (hz : 0 < ζ) (hd : -1 < δ)
    (hk : 1+δ ≤ ((k-1:ℕ):ℝ)*ζ) (w : Sym2 V → ℝ)
    (tree : ∀ H : D.Subgraph, H.Connected → H.coe.IsAcyclic → H.edgeSet.ncard ≤ k →
      ∏ e ∈ (Set.toFinite H.edgeSet).toFinset, w e ≤ N^(1+δ))
    (C : (above D w (N^ζ)).ConnectedComponent) : C.supp.ncard < k := by
  by_contra! h
  have kp : 0 < k := by
    by_contra! z
    rw [show k-1=0 by omega,Nat.cast_zero,zero_mul] at hk
    linarith
  obtain ⟨H,con,he,hv,_⟩ := grow C (m:=k-1) (by omega)
  let J : D.Subgraph := {
    verts := H.verts, Adj := H.Adj, edge_vert := H.edge_vert,
    symm := H.symm, adj_sub := fun a => (show above D w (N^ζ) ≤ D from
      Subgraph.spanningCoe_le _) (H.adj_sub a) }
  have ac : H.coe.IsTree := by
    refine isTree_iff_connected_and_card.mpr ⟨con.coe,?_⟩
    rw [Nat.card_coe_set_eq,coe_edgeSet_ncard,he,Nat.card_coe_set_eq,hv]
  have ee : J.edgeSet = H.edgeSet := rfl
  have z := tree J (Subgraph.connected_iff'.mpr con.coe) ac.isAcyclic (by rw [ee,he]; omega)
  rw [ee] at z
  have b := heavy_tree_edgeCount_lt hn hz hd hk w _ (by
    intro e hmem
    rw [Set.Finite.mem_toFinset] at hmem
    exact (mem_above.mp (H.edgeSet_subset hmem)).2) z
  rw [← Set.ncard_eq_toFinset_card,he] at b
  exact (lt_irrefl _ b)

lemma height_decay {N W p Q : ℝ} (hn : 1 < N) (hp : 0 < p) (hq : 0 < Q)
    (hw : N^(-1/10:ℝ) ≤ W*Real.log N*pulseAmp N p Q) :
    p*Q ≤ Real.sqrt (W*Real.log N)*N^(-9/20:ℝ) := by
  have np : 0 < N := by linarith
  unfold pulseAmp at hw
  rw [one_div,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at hw
  have b : (p*Q)^2 ≤ W*Real.log N/(N^(-1/10:ℝ)*N) := by
    rw [le_div_iff₀ (by positivity)]
    convert hw using 1; ring
  have u : 0 ≤ W*Real.log N := le_trans (by positivity) hw
  have eq : (Real.sqrt (W*Real.log N)*N^(-9/20:ℝ))^2 = W*Real.log N/(N^(-1/10:ℝ)*N) := by
    rw [mul_pow,Real.sq_sqrt u,← Real.rpow_mul_natCast np.le,
      show N^(-1/10:ℝ)*N = N^((-1/10:ℝ)+1) by rw [Real.rpow_add np,Real.rpow_one],
      div_eq_mul_inv (W * Real.log N),← Real.rpow_neg np.le]
    norm_num
  rw [← eq] at b
  exact le_of_sq_le_sq b (by positivity)

end CoulombR3.Section2.Sync



