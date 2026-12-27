import CoulombR3.Section2.ReduceRootLift
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) stopLiveEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}

theorem root_excluded {o : V} (h : Exterior A D M o)
    {N η α b₀ a β δ : ℝ} {w : Sym2 V → ℝ} {g k : ℕ} {I : G.Subgraph}
    (hn : 1 < N) (ha : 0 < α) (small : a < α) (hb : b₀ ≤ β)
    (bp : 0 < β) (bu : β < 1) (hd : 0 < δ) (hs : δ < 1/10)
    (endA : Ended N η α b₀ w g k I A) (cap : size g β ≤ k)
    (rank : graphNullity G < g)
    (tree : ∀ H : G.Subgraph, H.Connected → H.coe.IsAcyclic → H.edgeSet.ncard ≤ ⌈2/β⌉₊+1 →
      ∏ e ∈ edges H, w e ≤ N^(1+δ))
    (fuse : ∀ e ∈ M.edgeSet, e ∉ A.edgeSet → N^β < w e)
    (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f)
    (core : Core left right (some (M.connectedComponentMk o)) K)
    {a' b' : ℕ → ℝ} {i : ℕ} (wa : a' i = N^(-a)) (wb : b' i = N^β) (ab : a' i ≤ b' i)
    (ready : Ready left right (some (M.connectedComponentMk o)) K i
      (fun e => priority M w e.val) a' b') :
    M.connectedComponentMk o ∉ active K := by
  intro root
  obtain ⟨x,hx,_⟩ := id link
  let J := extension h K x
  have ca := endA.2.2.2.1
  obtain ⟨cj,vsz,inc⟩ := root_counts ca h link root x hx
  change J.Connected at cj
  change J.verts.ncard ≤ _ at vsz
  change _ ≤ d J + _ at inc
  have jr : d J < g := by
    have z := (embed_rank cj).trans_lt ((rank_mono J.spanningCoe_le).trans_lt rank)
    unfold graphNullity at z
    rw [coe_edgeSet_ncard,card_connectedComponent_eq_one_iff.mpr cj.coe,Nat.card_coe_set_eq] at z
    exact z
  let r : active K := ⟨_,root⟩
  have pos (v : active K) : 1 ≤ deg (al (K:=K)) ar v := by
    rw [active_deg]
    obtain ⟨e,m,t⟩ := active_iff.mp v.property
    exact deg_pos m t
  have nr (v : active K) (n : some r ≠ some v) : v.val ∉ ({M.connectedComponentMk o} : Set _) :=
    fun eq => n (congrArg some (Subtype.ext (Eq.symm eq)))
  have lower (v : active K) (n : some r ≠ some v) : 2 ≤ deg (al (K:=K)) ar v := by
    rw [active_deg]
    obtain ⟨e,m,t⟩ := active_iff.mp v.property
    exact core e m _ t (fun eq => nr v n (Option.some.inj eq).symm)
  have count : (active K).card ≤ K.card := by
    have t := Finset.sum_le_sum (s:=Finset.univ.erase r)
      (fun v m => lower v (fun eq => (Finset.mem_erase.mp m).1 (Option.some.inj eq).symm))
    have u := Finset.sum_erase_add Finset.univ (deg (al (K:=K)) ar) (Finset.mem_univ r)
    rw [hand,Fintype.card_coe] at u
    simp only [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ,Fintype.card_coe] at t
    have := pos r
    omega
  let d' := K.card + 1 - (active K).card
  have dr : d' < g := by unfold d'; omega
  have eq : Fintype.card K + 1 = Fintype.card (active K) + d' := by
    simp only [Fintype.card_coe,d']; omega
  have outside (u) (n : M.connectedComponentMk u ≠ M.connectedComponentMk o) :
      u ∉ A.verts := fun a => n ((h.2.2.1 u).mpr a)
  have high (e : K) (l : good (al (K:=K)) ar (some r) (al e))
      (p : good (al (K:=K)) ar (some r) (ar e)) : N^β < w e.val.val := by
    have nl : left e.val ≠ M.connectedComponentMk o := fun q => nr _ l.1 q
    have np : right e.val ≠ M.connectedComponentMk o := fun q => nr _ p.1 q
    have ne : left e.val ≠ right e.val := by
      intro q
      rcases h.2.2.2.2.1 _ _ (outside _ nl) (outside _ np)
          (ConnectedComponent.exact q) with z|z
      · have m := e.val.property.1
        have a : D.Adj (ends e.val.val).1 (ends e.val.val).2 := by
          rw [← mem_edgeSet,ends_eq]; exact m
        exact a.ne z
      exact e.val.property.2 (by rw [← ends_eq e.val.val]; exact z)
    have m := ready.2 e.val ⟨e.property,ne,(active_deg (al e)).symm.trans l.2,
      (active_deg (ar e)).symm.trans p.2,fun q => nl (Option.some.inj q).symm,
      fun q => np (Option.some.inj q).symm⟩
    simpa [wb,priority,e.val.property.2] using m
  let j : active K ↪ V := ⟨fun v => pick v.val,by
    intro v u q
    exact Subtype.ext ((show Function.Injective (pick (M:=M)) from
      Function.LeftInverse.injective pick_eq) q)⟩
  have travel (u : V) (n : M.connectedComponentMk u ≠ M.connectedComponentMk o) :
      (above G w (N^β)).Reachable (pick (M.connectedComponentMk u)) u := by
    have a := pick_eq (M.connectedComponentMk u)
    have m := outside _ (a.trans_ne n)
    rcases h.2.2.2.2.1 _ _ m (outside _ n) (ConnectedComponent.exact a) with q|q
    · rw [q]
    apply Adj.reachable
    rw [← mem_edgeSet,mem_above]
    exact ⟨h.1 (h.2.1 q),fuse s(_,u) q (fun t => m (A.edge_vert t))⟩
  have same (e : K) (l : good (al (K:=K)) ar (some r) (al e))
      (p : good (al (K:=K)) ar (some r) (ar e)) :
      (above G w (N^β)).Reachable (j (al e)) (j (ar e)) := by
    have a : (above G w (N^β)).Adj (ends e.val.val).1 (ends e.val.val).2 := by
      rw [← mem_edgeSet,ends_eq,mem_above]
      exact ⟨edgeSet_mono h.1 e.val.property.1,high e l p⟩
    exact (travel _ (fun q => nr _ l.1 q)).trans
      (a.reachable.trans (travel _ (fun q => nr _ p.1 q)).symm)
  have bnd := heavy_blocks (al (K:=K)) ar (some r) eq lower pos (active_link link)
    hn bp hd hs w j same tree
  rw [Fintype.card_coe] at bnd
  have lim := lifted_size bp bu jr (show (active K).card ≤ (6*d J+1)*⌈2/β⌉₊ from
    bnd.trans (by have : d' ≤ d J := by unfold d'; omega
                  gcongr))
  let X := (exceptional (al (K:=K)) ar (some r)).image (fun e => e.val.val)
  have cost : X.card ≤ 6*g := Finset.card_image_le.trans
    ((exceptional_bound _ _ _ eq lower pos).1.trans (Nat.mul_le_mul_left _ dr.le))
  have split (e) (m : e ∈ edges J \ edges A) :
      N^β < w e ∨ ∃ f : K, f.val.val = e := by
    simp only [edges,Finset.mem_sdiff,Set.Finite.mem_toFinset] at m
    induction e using Sym2.inductionOn with
    | _ u v =>
      have a : (liftGraph K).Adj u v :=
        (show (liftedComponent h.2.1 K (ends x.val).1).Adj u v from
          (show J.Adj u v from m.1).resolve_left m.2).2.2
      rw [liftGraph,sup_adj,fromEdgeSet_adj] at a
      rcases a with a|⟨⟨f,m,q⟩,_⟩
      · exact .inl (fuse _ a m.2)
      exact .inr ⟨⟨f,m⟩,q⟩
  apply no_root_core hn ha small hb endA (show A ≤ J from le_sup_left) cj (by omega) _ _ X cost
  · intro e m n
    rcases split e m with a|⟨f,rfl⟩
    · exact a
    have ok : good (al (K:=K)) ar (some r) (al f) ∧ good (al (K:=K)) ar (some r) (ar f) := by
      by_contra bad
      exact n (Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩,rfl⟩)
    exact high f ok.1 ok.2
  · have le : edges A ⊆ edges J := fun e he => (Set.Finite.mem_toFinset _).mpr
      (Subgraph.edgeSet_mono (show A ≤ J from le_sup_left) ((Set.Finite.mem_toFinset _).mp he))
    rw [Finset.card_sdiff_of_subset le,edges,edges,← Set.ncard_eq_toFinset_card,
      ← Set.ncard_eq_toFinset_card]
    have sa := ca.coe.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,coe_edgeSet_ncard] at sa
    unfold d at lim
    omega
  · intro e m
    rcases split e m with u|⟨f,rfl⟩
    · rw [← wa]; exact ab.trans_lt (wb.symm ▸ u)
    simpa [wa,priority,f.val.property.2] using ready.1 f.val f.property
theorem exterior_schedule_stop
    {N η α b₀ a β δ : ℝ} {w : Sym2 V → ℝ} {g k : ℕ} {I : G.Subgraph}
    (hn : 1 < N) (ha : 0 < α) (small : a < α) (hb : b₀ ≤ β)
    (bp : 0 < β) (bu : β < 1) (hd : 0 < δ) (hs : δ < 1/10)
    (endA : Ended N η α b₀ w g k I A) (cap : size g β ≤ k)
    (rank : graphNullity G < g)
    (tree : ∀ H : G.Subgraph, H.Connected → H.coe.IsAcyclic → H.edgeSet.ncard ≤ ⌈2/β⌉₊+1 →
      ∏ e ∈ edges H, w e ≤ N^(1+δ))
    (fuse : ∀ e ∈ M.edgeSet, e ∉ A.edgeSet → N^β < w e)
    (o : A.verts) (ms : M ≤ G) (mt : Matching M)
    (sep : ∀ x y, M.Adj x y → x ∉ A.verts)
    (Z : List (Sym2 V)) (ac : (A.spanningCoe.deleteEdges {e | e ∈ Z}).IsAcyclic) :
    let T := restoreBridges A.spanningCoe Z
    let D := G.deleteEdges (A.spanningCoe.edgeSet \ T.edgeSet)
    let R := T ⊔ M
    ∀ (K : Finset (Live D R)),
    (∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f) →
    Core left right (some (R.connectedComponentMk o.val)) K →
    ∀ (a' b' : ℕ → ℝ) (i : ℕ), a' i = N^(-a) → b' i = N^β → a' i ≤ b' i →
    Ready left right (some (R.connectedComponentMk o.val)) K i
      (fun e => priority R w e.val) a' b' →
    R.connectedComponentMk o.val ∉ active K := by
  intro T
  intro D R K link core a' b' i wa wb ab ready
  have h := restored_exterior endA.2.2.2.1 o ms mt sep Z ac
  apply root_excluded h hn ha small hb bp bu hd hs endA cap rank tree _ link core wa wb ab ready
  intro e he n
  rw [edgeSet_sup] at he
  exact fuse e (he.resolve_left (fun t => n
    (edgeSet_mono (restoreBridges_le A.spanningCoe Z) t))) n
end Blocks
end
end CoulombR3.Section2.Reduction



