import CoulombR3.Section2.ReduceInternal
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

namespace Blocks

theorem inside_path (ca : A.Connected) (L Y : List (Sym2 V))
    (acy : (G.deleteEdges {e | e ∈ L}).IsAcyclic)
    (internal : (A.spanningCoe.deleteEdges {e | e ∈ Y}).IsAcyclic)
    (incl : restoreBridges A.spanningCoe Y ≤ restoreBridges G L)
    {u v} (hu : u ∈ A.verts) (hv : v ∈ A.verts)
    (p : (G.deleteEdges {e | e ∈ L}).Walk u v) (hp : p.IsPath) :
    ∀ e ∈ p.edges, e ∈ A.edgeSet := by
  let f : A.coe →g A.spanningCoe := ⟨Subtype.val,fun h => h⟩
  have r : A.spanningCoe.Reachable u v :=
    (ca.coe.preconnected ⟨u,hu⟩ ⟨v,hv⟩).map f
  have z := ((restoreBridges_isAcyclic_and_reachable A.spanningCoe Y internal).2 u v).mpr r
  let q := z.some.toPath
  have h := (restoreBridges_isAcyclic_and_reachable G L acy).1
  have eq : p.mapLe (survive G L) = q.val.mapLe incl :=
    congrArg Subtype.val (h.path_unique ⟨_,hp.mapLe (survive G L)⟩ ⟨_,q.property.mapLe incl⟩)
  have ee := congrArg Walk.edges eq
  rw [Walk.edges_mapLe_eq_edges,Walk.edges_mapLe_eq_edges] at ee
  intro e he
  rw [ee] at he
  exact edgeSet_mono (restoreBridges_le A.spanningCoe Y) (q.val.edges_subset_edgeSet he)

theorem root_choice (D : SimpleGraph V) (S : Set V) :
    ∃ z : V → V, (∀ x, D.Reachable x (z x)) ∧
      (∀ x y, D.Reachable x y → z x = z y) ∧
      ∀ x y, D.Reachable x y → y ∈ S → z x ∈ S := by
  have sel (c : D.ConnectedComponent) : ∃ x ∈ c.supp, (c.supp ∩ S).Nonempty → x ∈ S := by
    by_cases h : (c.supp ∩ S).Nonempty
    · obtain ⟨x,hx,hs⟩ := h
      exact ⟨x,hx,fun _ => hs⟩
    obtain ⟨x,hx⟩ := c.nonempty_supp
    exact ⟨x,hx,fun b => False.elim (h b)⟩
  choose z mem prop using sel
  exact ⟨fun x => z (D.connectedComponentMk x),
    fun x => (D.connectedComponentMk x).reachable_of_mem_supp rfl (mem _),
    fun _ _ h => congrArg z (ConnectedComponent.sound h),
    fun x y h hy => prop _ ⟨y,ConnectedComponent.sound h.symm,hy⟩⟩

theorem external_path {m : ℕ} (H : ConnStampedSubgraph G (Fin m))
    {N η α b : ℝ} {w : Sym2 V → ℝ} {g k : ℕ} {I : G.Subgraph}
    (endA : Ended N η α b w g k I A) (hk : 8 ≤ k)
    (present : ∀ e ∈ cyclicEdgesOutside A H, N^(-(4*α)) ≤ w e)
    (D : SimpleGraph V) (sub : D ≤ H.1.sub.spanningCoe)
    {u v} (uv : H.1.sub.Adj u v) (missD : ¬ D.Adj u v) (out : s(u,v) ∉ A.edgeSet)
    (p : D.Walk v u) (hp : p.IsPath) (hit : ∃ e ∈ p.edges, e ∈ A.edgeSet) :
    8 ≤ (p.edges.toFinset \ edges A).card := by
  let q := p.mapLe sub
  have miss : s(u,v) ∉ p.edges := fun h => missD (p.edges_subset_edgeSet h)
  have cyc := (Walk.cons_isCycle_iff q (show H.1.sub.spanningCoe.Adj u v from uv)).mpr
    ⟨hp.mapLe sub,by unfold q; rwa [Walk.edges_mapLe_eq_edges]⟩
  have ht := H.1.sub.spanningCoe_le
  have c : (Walk.cons (H.1.sub.adj_sub uv) (q.mapLe ht)).IsCycle :=
    (Walk.cons_isCycle_iff ..).mpr ⟨(hp.mapLe sub).mapLe ht,by
      unfold q; rwa [Walk.edges_mapLe_eq_edges,Walk.edges_mapLe_eq_edges]⟩
  have h := exterior endA hk (H.1.sub.adj_sub uv) out (q.mapLe ht) c (by
    intro e he a
    rw [Walk.edges_cons,Walk.edges_mapLe_eq_edges,← Walk.edges_cons (h:=show H.1.sub.spanningCoe.Adj u v from uv)] at he
    have mem := (Walk.cons (show H.1.sub.spanningCoe.Adj u v from uv) q).edges_subset_edgeSet he
    exact present e ⟨mem,a,fun br => (isBridge_iff_forall_cycle_notMem mem).mp br _ cyc he⟩)
    (by unfold q; rwa [Walk.edges_mapLe_eq_edges,Walk.edges_mapLe_eq_edges])
  unfold q at h
  rwa [Walk.edges_mapLe_eq_edges,Walk.edges_mapLe_eq_edges] at h
end Blocks

end
end CoulombR3.Section2.Reduction


