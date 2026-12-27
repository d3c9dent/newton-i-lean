import CoulombR3.Section2.ReduceSchedule
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) batchEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)


def liftedComponent (sub : M ≤ D) (K : Finset (Live D M)) (x : V) : D.Subgraph :=
  let H := ((liftGraph K).connectedComponentMk x).toSubgraph
  ⟨H.verts,H.Adj,fun h => ((lift_mono (Finset.subset_univ K)).trans
    (original sub).le) (H.adj_sub h),H.edge_vert,H.symm⟩

lemma lifted_walk (sub : M ≤ D) (K : Finset (Live D M)) (x : V) {u v}
    (p : (liftGraph K).Walk u v) (h : (liftGraph K).Reachable x u) :
    ∀ f ∈ p.edges, f ∈ (liftedComponent sub K x).edgeSet := by
  induction p with
  | nil => simp
  | @cons i j k a p ih =>
    intro f m
    have h' := h.trans a.reachable
    rcases List.mem_cons.mp m with rfl|m
    · exact (show (liftedComponent sub K x).Adj i j from
        ⟨ConnectedComponent.sound h.symm,ConnectedComponent.sound h'.symm,a⟩)
    exact ih h' f m

theorem batch_sync (sub : M ≤ D) {w : Sym2 V → ℝ}
    {K T : Finset (Live D M)} {o : Option M.ConnectedComponent} {i k : ℕ}
    {a b : ℕ → ℝ} {ε : ℝ} {q : Sym2 V → ℝ → ℝ}
    (safe : ¬ Test (· < ·) D q w k (a i) (b i) ε)
    (ready : Ready left right o K i (fun e => w e.val) a b)
    (fuse : ∀ f ∈ M.edgeSet, a i < w f)
    (ch : Chords K T w) (x : Live D M) (hx : x ∈ K \ T)
    (sz : (liftedComponent sub K (ends x.val).1).edgeSet.ncard ≤ k)
    (multi : w x.val ≤ b i →
      2 ≤ graphNullity (liftedComponent sub K (ends x.val).1).coe) :
    ∃ C : Finset (Sym2 V), ∃ he : x.val ∈ C, loopSet D C ∧
      (∀ f ∈ C, f ≠ x.val → f ∈ (liftGraph T).edgeSet ∧ w x.val ≤ w f) ∧
      cycleSpan q C ⟨x.val,he⟩ * w x.val ≤ ε := by
  let A := liftedComponent sub K (ends x.val).1
  have con : A.Connected :=
    ⟨((liftGraph K).connectedComponentMk (ends x.val).1).connected_toSubgraph.coe⟩
  have lo : ∀ f ∈ A.edgeSet, a i < w f := by
    intro f
    induction f using Sym2.inductionOn with
    | _ u v =>
      intro h
      have m : (liftGraph K).Adj u v := (show A.Adj u v from h).2.2
      rw [liftGraph,sup_adj,fromEdgeSet_adj] at m
      rcases m with m|⟨⟨e,he,eq⟩,_⟩
      · exact fuse _ m
      rw [← eq]
      exact ready.1 e he
  obtain ⟨uv,p,cyc,path⟩ := ch x hx
  let C := insert x.val p.edges.toFinset
  have he : x.val ∈ C := Finset.mem_insert_self ..
  have loop : loopSet D C := by
    apply loop_mono ((lift_mono (Finset.subset_univ K)).trans (original sub).le)
    exact ⟨_,_,cyc,by simp [C,ends_eq]⟩
  have incl : (↑C : Set _) ⊆ A.edgeSet := by
    intro f hf
    apply lifted_walk sub K _ (Walk.cons uv p) .rfl
    simpa [C,ends_eq] using hf
  have low : ∀ f ∈ C, w x.val ≤ w f := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|hf
    · exact le_rfl
    exact (path f (List.mem_toFinset.mp hf)).2
  refine ⟨C,he,loop,?_,?_⟩
  · intro f hf ne
    exact path f (List.mem_toFinset.mp ((Finset.mem_insert.mp hf).resolve_left ne))
  have eq : cycleMinWeight w C ⟨_,he⟩ = w x.val :=
    le_antisymm (Finset.inf'_le w he) (Finset.le_inf' _ w low)
  by_contra! bad
  apply safe
  refine ⟨C,loop,⟨_,he⟩,by rw [eq]; exact bad,?_⟩
  rcases le_or_gt (w x.val) (b i) with h|h
  · exact .inr ⟨A,con,sz,multi h,incl,lo⟩
  have bound := Set.ncard_le_ncard incl
  rw [Set.ncard_coe_finset] at bound
  exact .inl ⟨bound.trans sz,fun f hf => h.trans_le (low f hf)⟩
end Blocks
end
end CoulombR3.Section2.Reduction

