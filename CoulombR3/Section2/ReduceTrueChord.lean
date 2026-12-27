import CoulombR3.Section2.ReduceDetached
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) trueChordEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}

lemma true_chords (sub : M ≤ D)
    (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f) (pairs : LocalPairs K)
    {w : Sym2 V → ℝ}
    (peak : ∀ u v, M.connectedComponentMk u ∈ active K → M.Adj u v →
      ∀ t, D.Adj v t → s(v,t) ≠ s(u,v) → w s(v,t) < w s(u,v))
    {T : Finset (Live D M)} (ch : Chords K T (priority M w)) : Chords K T w := by
  intro e he
  obtain ⟨a,p,cc,path⟩ := ch e he
  refine ⟨a,p,cc,?_⟩
  let q := Walk.cons a p
  let F := q.toSubgraph.spanningCoe
  have edge : F.edgeSet = q.edgeSet := by
    rw [show F = _ from rfl,Subgraph.edgeSet_spanningCoe,Walk.edgeSet_toSubgraph]
  have keep : ∀ f ∈ q.edges, f ∈ F.edgeSet := by rw [edge]; exact fun _ m => m
  have loop : loopSet F q.edges.toFinset :=
    ⟨_,q.transfer F keep,cc.transfer _,by rw [Walk.edges_transfer]⟩
  have low (f) (hf : f ∈ q.edges) (n : f ∉ M.edgeSet) : w e.val ≤ w f := by
    unfold q at hf
    rw [Walk.edges_cons,ends_eq] at hf
    rcases List.mem_cons.mp hf with rfl|h
    · exact le_rfl
    simpa [priority,n,e.property.2] using (path f h).2
  have act (u v) (m : s(u,v) ∈ q.edges) : M.connectedComponentMk u ∈ active K :=
    (active_lift sub link (Finset.mem_sdiff.mp he).1 u).mp
      (show (liftedComponent sub K (ends e.val).1).Adj u v from
        lifted_walk sub K _ q .rfl _ m).1
  have le := (lift_mono (Finset.subset_univ K)).trans (original sub).le
  intro f m
  refine ⟨(path f m).1,?_⟩
  have mem : f ∈ q.edges := List.mem_cons_of_mem _ m
  by_cases n : f ∈ M.edgeSet
  · clear m
    induction f using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨t,h,ne,_⟩ := cyclic_neighbor (cyclic_iff.mpr
        (show ∃ S, loopSet F S ∧ s(u,v) ∈ S from ⟨_,loop,List.mem_toFinset.mpr mem⟩))
      have b : s(v,t) ∈ q.edges := (Set.ext_iff.mp edge _).mp h
      have no : s(v,t) ∉ M.edgeSet := by
        intro mt
        have eq : u = t := pairs.2 v u t (act _ _ b) (show M.Adj u v from n).symm mt
        exact ne (by rw [← eq,Sym2.eq_swap])
      exact (low _ b no).trans (peak u v (act _ _ mem) n t
        (le (q.edges_subset_edgeSet b)) ne).le
  exact low _ mem n

theorem exterior_sync {o : V} (h : Exterior A D M o)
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
      (fun e => priority M w e.val) a' b') 
    (peak : ∀ u v, u ∉ A.verts → M.Adj u v →
      ∀ t, D.Adj v t → s(v,t) ≠ s(u,v) → w s(v,t) < w s(u,v))
    {T : Finset (Live D M)} (tk : T ⊆ K) (ch : Chords K T (priority M w))
    {q : Sym2 V → ℝ → ℝ} {ε : ℝ}
    (safe : ¬ Test (· < ·) G q w (size g β) (a' i) (b' i) ε)
    (x : Live D M) (hx : x ∈ K \ T) :
    ∃ C : Finset (Sym2 V), ∃ he : x.val ∈ C, loopSet G C ∧
      (∀ f ∈ C, f ≠ x.val → f ∈ (liftGraph T).edgeSet ∧ f ∉ A.edgeSet ∧ w x.val ≤ w f) ∧
      cycleSpan q C ⟨x.val,he⟩ * w x.val ≤ ε := by
  have no := root_excluded h hn ha small hb bp bu hd hs endA cap rank tree fuse link core wa wb ab ready
  have away (u) (m : M.connectedComponentMk u ∈ active K) : u ∉ A.verts :=
    fun z => no (((h.2.2.1 u).mpr z) ▸ m)
  have pairs : LocalPairs K := by
    refine ⟨?_,fun u v t m => h.2.2.2.2.2.1 _ _ _ (away u m)⟩
    intro u v m r
    exact h.2.2.2.2.1 u v (away u m) (away v (ConnectedComponent.sound r ▸ m)) r
  have use : Core left right none K := by
    intro e m v t _
    exact core e m v t (fun eq => no ((Option.some.inj eq).symm ▸
      (show v ∈ active K from active_iff.mpr ⟨e,m,t⟩)))
  have rd : Ready left right none K i (fun e => w e.val) a' b' := by
    refine ⟨fun e m => by simpa [priority,e.property.2] using ready.1 e m,?_⟩
    rintro e ⟨m,n,l,r,_⟩
    have ne (v) (t : touches left right e v) : some (M.connectedComponentMk o) ≠ some v :=
      fun eq => no ((Option.some.inj eq).symm ▸ (show v ∈ active K from active_iff.mpr ⟨e,m,t⟩))
    simpa [priority,e.property.2] using ready.2 e ⟨m,n,l,r,ne _ (.inl rfl),ne _ (.inr rfl)⟩
  have fu (u v) (m : M.connectedComponentMk u ∈ active K) (a : M.Adj u v) :
      b' i < w s(u,v) := by rw [wb]; exact fuse _ a (fun z => away u m (A.edge_vert z))
  have safe' : ¬ Test (· < ·) D q w (size g β) (a' i) (b' i) ε := by
    rintro ⟨C,l,n,z,t⟩
    apply safe
    refine ⟨C,loop_mono h.1 l,n,z,?_⟩
    rcases t with u|⟨B,c,m,r,s,f⟩
    · exact .inl u
    exact .inr ⟨asSub h.1 B,⟨c.coe⟩,m,r,s,f⟩
  have tree' : ∀ H : D.Subgraph, H.Connected → H.coe.IsAcyclic → H.edgeSet.ncard ≤ ⌈2/β⌉₊+1 →
      ∏ e ∈ edges H, w e ≤ N^(1+δ) :=
    fun H c => tree (asSub h.1 H) ⟨c.coe⟩
  have ch' := true_chords h.2.1 link pairs (fun u v m => peak u v (away u m)) ch
  obtain ⟨sz,multi⟩ := local_bounds h.2.1 pairs link use rd hn bp bu hd hs wb fu tree'
    ((rank_mono h.1).trans_lt rank) x (Finset.mem_sdiff.mp hx).1
  obtain ⟨C,he,l,path,span⟩ := local_sync h.2.1 link safe' rd
    (fun u v m t => ab.trans_lt (fu u v m t)) ch' x hx sz.le multi
  refine ⟨C,he,loop_mono h.1 l,?_,span⟩
  intro f m n
  obtain ⟨a,z⟩ := path f m n
  refine ⟨a,?_,z⟩
  intro inside
  obtain ⟨v,p,cp,eq⟩ := l
  subst C
  have inc (e) (b : e ∈ p.edges) : e ∈ (liftGraph K).edgeSet := by
    by_cases r : e = x.val
    · rw [r]; exact (lift_mem K x).mpr (Finset.mem_sdiff.mp hx).1
    exact edgeSet_mono (lift_mono tk) (path _ (List.mem_toFinset.mpr b) r).1
  let t := p.transfer (liftGraph K) inc
  have both (e) (u : e ∈ p.edges.toFinset) : e ∈ t.toSubgraph.edgeSet := by
    rw [Walk.edgeSet_toSubgraph]; change e ∈ t.edges
    simpa [t,Walk.edges_transfer] using u
  have start : (ends x.val).1 ∈ t.toSubgraph.verts := by
    have b := both _ he
    rw [← ends_eq x.val] at b
    exact t.toSubgraph.edge_vert b
  have go (u) (z : u ∈ t.toSubgraph.verts) : u ∉ A.verts := by
    have reach : (liftGraph K).Reachable u (ends x.val).1 :=
      (t.toSubgraph_connected.coe.preconnected ⟨u,z⟩ ⟨_,start⟩).map t.toSubgraph.hom
    exact away u ((active_lift h.2.1 link (Finset.mem_sdiff.mp hx).1 u).mp
      (ConnectedComponent.sound reach))
  have b := both f m
  clear a z n
  induction f using Sym2.inductionOn with
  | _ u v => exact go u (t.toSubgraph.edge_vert b) (A.edge_vert inside)
end Blocks
end
end CoulombR3.Section2.Reduction


