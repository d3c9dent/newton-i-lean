import CoulombR3.Section2.ReduceInside
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) endLiveEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}

lemma peak_matching (sub : M ≤ D) {w : Sym2 V → ℝ} (peak : Peak D M w) : Matching M := by
  intro u v x h a
  by_contra ne
  have q := peak v u h.symm x (sub a) (by simp [Sym2.eq_iff]; grind)
  have r := peak x u a.symm v (sub h) (by simp [Sym2.eq_iff]; grind)
  rw [show s(v,u) = s(u,v) from Sym2.eq_swap] at q
  rw [show s(x,u) = s(u,x) from Sym2.eq_swap] at r
  exact q.not_ge r.le

theorem seed_reduction (hc : G.Connected) (o : A.verts)
    (ms : M ≤ G) (sep : ∀ x y, M.Adj x y → x ∉ A.verts)
    (I : SimpleGraph A.verts) (isub : I ≤ A.coe)
    (w : Sym2 V → ℝ) (a b : ℕ → ℝ)
    (peak : Peak A.coe I (w ∘ embedEdge A))
    {N η α b₀ δ : ℝ} {g k : ℕ} {B : G.Subgraph}
    {γ β ε : ℕ → ℝ} {q : Sym2 V → ℝ → ℝ}
    (hn : 1 < N) (hp : 0 < α) (hd : 0 < δ) (hs : δ < 1/10)
    (endA : Ended N η α b₀ w g k B A) (rank : graphNullity G < g)
    (hk : 8 ≤ k) (present : ∀ e ∈ cyclic G, e ∉ A.edgeSet → N^(-(4*α)) ≤ w e)
    (outerPeak : Peak G M w)
    (data : ∀ n, n < 2*g →
      γ n < α ∧ b₀ ≤ β n ∧ 0 < β n ∧ β n < 1 ∧ size g (β n) ≤ k ∧
      a n = N^(-γ n) ∧ b n = N^(β n) ∧ a n ≤ b n ∧
      (∀ e ∈ M.edgeSet, N^(β n) < w e) ∧
      (∀ H : G.Subgraph, H.Connected → H.coe.IsAcyclic → H.edgeSet.ncard ≤ ⌈2/β n⌉₊+1 →
        ∏ e ∈ edges H, w e ≤ N^(1+δ)) ∧
      ¬ Test (· < ·) G q w (size g (β n)) (a n) (b n) (ε n))
    {lam : ℝ} (heavy : ∀ e ∈ I.edgeSet, N^(2*lam) < w (embedEdge A e))
    (scale : ∀ n, n < 2*g → β n ≤ 2*lam)
    (p : Option (Sym2 A.verts))
    (pr : ∀ e, p = some e → e ∈ cyclic A.coe ∧ w (embedEdge A e) ≤ N^(2*lam)) :
    ∃ (X : List (Sym2 V)) (Y : List (Sym2 A.verts)) (P : List (Sym2 V)) (j : ℕ), j ≤ X.length ∧ ScheduledInternal A.coe I (w ∘ embedEdge A) a b j p Y ∧
      let Z := Y.map (embedEdge A)
      let T := restoreBridges A.spanningCoe Z
      let D := trim G A.spanningCoe P
      let R := restoreBridges A.spanningCoe P ⊔ M
      let L := X ++ Z
      (A.spanningCoe.deleteEdges {e | e ∈ P}).IsAcyclic ∧
      (∃ S Q, firstPrune D R o.val S Q ∧
        Schedule D R (some (R.connectedComponentMk o.val)) (priority R w) a b 0 S X j) ∧
      (∀ e ∈ X, e ∉ A.edgeSet) ∧ L.Nodup ∧ L.length ≤ 2*graphNullity G ∧
      M ≤ G.deleteEdges {e | e ∈ L} ∧
      (∀ e ∈ I.edgeSet, embedEdge A e ∈ (G.deleteEdges {e | e ∈ L}).edgeSet) ∧
      (G.deleteEdges {e | e ∈ L}).IsAcyclic ∧ (restoreBridges G L).IsTree ∧
      restoreBridges G L ⊓ A.spanningCoe = T ∧
      let U := G.deleteEdges {e | e ∈ L}
      (∀ e ∈ X, Indexed G U w q a b ε 0 j e) ∧
      (∀ f ∈ Y, p ≠ some f → Indexed G U w q a b ε j (j+Y.length) (embedEdge A f)) ∧
      j + Y.length < 2*g ∧
      (∀ u v, u ∈ A.verts → v ∈ A.verts → ∀ t : U.Walk u v, t.IsPath →
        ∀ e ∈ t.edges, e ∈ A.edgeSet) ∧
      (∀ u v, G.Adj u v → ¬ (restoreBridges G L).Adj u v → s(u,v) ∉ A.edgeSet →
        ∀ path : (restoreBridges G L).Walk v u, path.IsPath →
          (∃ e ∈ path.edges, e ∈ A.edgeSet) → 8 ≤ (path.edges.toFinset \ edges A).card) ∧
      (∀ f, p = some f → embedEdge A f ∈ L ∧ embedEdge A f ∉ (restoreBridges G L).edgeSet) ∧
      (p = none → graphNullity A.coe = 1 →
        ∃ x : Live A.coe I, Y = [x.val] ∧ x.val ∈ cyclic A.coe ∧
          (∀ e ∈ cyclic A.coe, w (embedEdge A x.val) ≤ w (embedEdge A e)) ∧
          ∃ P K, Pruned left right none (Finset.univ : Finset (Live A.coe I)) K P ∧
            Core left right none K ∧ x ∈ K ∧
            ((∃ Q, Run left right none (fun e => w (embedEdge A e.val)) a b j K [x] Q ∅) ∨
            (Ready left right none K j (fun e => w (embedEdge A e.val)) a b ∧
             Chords K (K.erase x) (w ∘ embedEdge A) ∧ (liftGraph (K.erase x)).IsAcyclic))) ∧
      ∃ S Q W H, firstPrune D R o.val S Q ∧
        Journal D R (some (R.connectedComponentMk o.val)) (priority R w) a b 0 S X j W H ∧
        ∀ inner, Assignment (A.spanningCoe.deleteEdges {e | e ∈ Z}) inner →
        ∃ z, Assignment U z ∧ (∀ x ∈ A.verts, z x = inner x) ∧
          (∀ x y, U.Reachable x y → y ∈ A.verts → z x ∈ A.verts) ∧
          (∀ v e, (v,e) ∈ Q++W → e.val ∈ U.edgeSet ∧
            ∃ x y, s(x,y) = e.val ∧ R.connectedComponentMk y = v ∧
              (U.deleteEdges {e.val}).Reachable (z y) x) ∧
          ∀ e, ∀ x ∈ A.verts,
            ((A.spanningCoe.deleteEdges {f | f ∈ Z}).deleteEdges {e}).Reachable (inner x) x →
            (U.deleteEdges {e}).Reachable (z x) x  := by
  have ca := endA.2.2.2.1
  have free (e) (m : p = some e) : e ∈ cyclic A.coe ∧ e ∉ I.edgeSet :=
    ⟨(pr e m).1,fun t => (pr e m).2.not_gt (heavy e t)⟩
  obtain ⟨X,Y,P,j,bj,pat,pac,sc,out,nd,sz,keep,ki,ac,tree,id,ix,ori⟩ :=
    reduce_seed_indexed hc ca o ms (peak_matching ms outerPeak) sep I isub w a b peak
      hn hp hd hs endA rank outerPeak data p free
  let Z := Y.map (embedEdge A)
  let U := G.deleteEdges {e | e ∈ X++Z}
  have cap : j+Y.length < 2*g := by
    rw [List.length_append,List.length_map] at sz
    omega
  have ar := (embed_rank ca).trans_lt ((rank_mono A.spanningCoe_le).trans_lt rank)
  have inner := internal_indexed (β:=β) (q:=q ∘ embedEdge A) (ε:=ε)
    isub (peak_matching isub peak) hn hd hs ar (fun e m => (free e m).2) pat (by
      intro n _ hi
      have h := hi.trans cap
      obtain ⟨_,_,bp,bu,_,_,wb,ab,_,tr,safe⟩ := data n h
      refine ⟨bp,bu,wb,ab,?_,pull_scale ⟨tr,safe⟩ A⟩
      intro f m
      rw [wb]
      exact (Real.rpow_le_rpow_of_exponent_le hn.le (scale n h)).trans_lt (heavy f m))
  have sub : A.spanningCoe.deleteEdges {e | e ∈ Z} ≤ U := by
    intro u v h
    rw [deleteEdges_adj] at h ⊢
    exact ⟨A.adj_sub h.1,fun m => (List.mem_append.mp m).elim (fun t => out _ t h.1) h.2⟩
  refine ⟨X,Y,P,j,bj,pat,pac,sc,out,nd,sz,keep,ki,ac,tree,id,ix,?_,cap,?_,?_,?_,?_,ori⟩
  · intro f m n
    apply embed_indexed _ (inner f m n)
    intro e h
    rw [edgeSet_deleteEdges,Subgraph.edgeSet_coe] at h
    apply edgeSet_mono sub
    rw [edgeSet_deleteEdges,Subgraph.edgeSet_spanningCoe]
    exact ⟨h.1,fun mem => h.2 ((List.mem_map_of_injective (embed_inj A)).mp mem)⟩
  · intro u v hu hv t ht
    exact inside_path ca (X++Z) Z ac (ac.anti sub) (by rw [← id]; exact inf_le_left) hu hv t ht
  · intro u v uv miss ext path simple hit
    have le := restoreBridges_le G (X++Z)
    have cycle := (Walk.cons_isCycle_iff (path.mapLe le) uv).mpr
      ⟨simple.mapLe le,by rw [Walk.edges_mapLe_eq_edges]; exact fun h => miss (path.edges_subset_edgeSet h)⟩
    have n := exterior endA hk uv ext (path.mapLe le) cycle (fun e he =>
      present e (cyclic_iff.mpr ⟨_,⟨_,_,cycle,rfl⟩,List.mem_toFinset.mpr he⟩))
      (by rwa [Walk.edges_mapLe_eq_edges])
    rwa [Walk.edges_mapLe_eq_edges] at n
  · intro f h
    have cyc := (pr f h).1
    subst p
    obtain ⟨L,rfl,_⟩ := pat
    obtain ⟨C,loop,m⟩ := cyclic_iff.mp cyc
    have c : embedEdge A f ∈ cyclic A.spanningCoe := by
      apply cyclic_iff.mpr
      refine ⟨C.image (embedEdge A),?_,Finset.mem_image_of_mem _ m⟩
      obtain ⟨v,p,t,rfl⟩ := loop
      let emb : A.coe →g A.spanningCoe := ⟨Subtype.val,fun h => h⟩
      refine ⟨_,p.map emb,t.map (show Function.Injective emb from Subtype.val_injective),?_⟩
      rw [Walk.edges_map]
      ext e
      simp [embedEdge,emb]
      rfl
    refine ⟨by simp,?_⟩
    intro h
    have a : embedEdge A f ∈ A.spanningCoe.edgeSet :=
      (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp c).1
    have mem : embedEdge A f ∈ (restoreBridges A.spanningCoe
        ((f::L).map (embedEdge A))).edgeSet := by
      rw [← id,edgeSet_inf]
      exact ⟨h,a⟩
    rw [List.map_cons,restoreBridges,if_neg (fun z => (Finset.mem_filter.mp c).2 z.2)] at mem
    have b := edgeSet_mono (restoreBridges_le _ _) mem
    rw [edgeSet_deleteEdges] at b
    exact b.2 rfl
  · intro h r
    subst p
    simp only [ScheduledInternal,r,ite_true] at pat
    obtain ⟨e,cyc,rfl,least⟩ := pat
    have n : e ∉ I.edgeSet := by
      intro m
      have h := ki e m
      rw [edgeSet_deleteEdges] at h
      exact h.2 (by simp)
    let x : Live A.coe I := ⟨e,(Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp cyc).1,n⟩
    have t : (A.coe.deleteEdges {e}).IsTree := by
      obtain ⟨c,d,_⟩ := prescribed ca.coe cyc []
      apply isTree_iff_connected_and_card.mpr
      refine ⟨c,?_⟩
      have l := c.card_vert_le_card_edgeSet_add_one
      rw [r] at d
      unfold graphNullity at d
      rw [card_connectedComponent_eq_one_iff.mpr c] at d
      simp only [Nat.card_coe_set_eq] at d l ⊢
      omega
    exact ⟨x,rfl,cyc,least,rank_one_rule isub (peak_matching isub peak) r
      (x:=x) cyc t (w:=w ∘ embedEdge A) least a b j⟩
end Blocks
end
end CoulombR3.Section2.Reduction





