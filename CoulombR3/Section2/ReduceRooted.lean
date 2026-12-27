import CoulombR3.Section2.ReduceInsideRoots
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) rootedEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}
theorem proposition_2_11_reduce_seed_rooted (hc : G.Connected) (o : A.verts)
    (F : SimpleGraph V) (sub : F ≤ G)
    (w : Sym2 V → ℝ) (a b : ℕ → ℝ)
    {N η α b₀ δ : ℝ} {g k : ℕ} {B : G.Subgraph}
    {γ β : ℕ → ℝ} {q : Sym2 V → ℝ → ℝ}
    (hn : 1 < N) (hp : 0 < α) (hd : 0 < δ) (hs : δ < 1/10)
    (endA : Ended N η α b₀ w g k B A) (rank : graphNullity G < g)
    (hk : 8 ≤ k) (present : ∀ e ∈ cyclic G, e ∉ A.edgeSet → N^(-(4*α)) ≤ w e)
    (peak : Peak G F w)
    (data : ∀ n, n < 2*g →
      γ n < α ∧ b₀ ≤ β n ∧ 0 < β n ∧ β n < 1 ∧ size g (β n) ≤ k ∧
      a n = N^(-γ n) ∧ b n = N^(β n) ∧ a n ≤ b n ∧
      (∀ H : G.Subgraph, H.Connected → H.coe.IsAcyclic → H.edgeSet.ncard ≤ ⌈2/β n⌉₊+1 →
        ∏ e ∈ edges H, w e ≤ N^(1+δ)) ∧
      ¬ Test (· < ·) G q w (size g (β n)) (a n) (b n) (N^(-(2*γ n))))
    {lam : ℝ} (heavy : ∀ e ∈ F.edgeSet, N^(2*lam) < w e ∧ N^η < w e)
    (scale : ∀ n, n < 2*g → β n ≤ 2*lam)
    (p : Option (Sym2 A.verts))
    (pr : ∀ e, p = some e → e ∈ cyclic A.coe ∧ w (embedEdge A e) ≤ N^(2*lam)) :
    let ε := fun n => N^(-(2*γ n))
    let M := F.deleteEdges A.edgeSet
    let I := F.comap (Subtype.val : A.verts → V)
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
      F ≤ G.deleteEdges {e | e ∈ L} ∧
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
        ∃ (inner : A.verts → A.verts) (z : V → V),
          DirectedInside A.coe I (w ∘ embedEdge A) a b j p Y inner ∧
          Assignment (A.coe.deleteEdges {e | e ∈ Y}) inner ∧
          Assignment U z ∧ (∀ x : A.verts, z x.val = (inner x).val) ∧
          (∀ x y, U.Reachable x y → y ∈ A.verts → z x ∈ A.verts) ∧
          (∀ v e, (v,e) ∈ Q++W → e.val ∈ U.edgeSet ∧
            ∃ x y, s(x,y) = e.val ∧ R.connectedComponentMk y = v ∧
              (U.deleteEdges {e.val}).Reachable (z y) x) ∧
          ∀ f x y, ((A.coe.deleteEdges {e | e ∈ Y}).deleteEdges {f}).Reachable (inner y) x →
            (U.deleteEdges {embedEdge A f}).Reachable (z y.val) x.val := by
  intro ε M I
  obtain ⟨X,Y,P,j,bj,pat,pac,sc,out,nd,len,kF,kI,ac,tree,id,ix,iy,cap,
    inside,external,miss,minimal,S,Q,W,H,pq,log,orient⟩ :=
    proposition_2_11_reduce_seed (γ:=γ) (β:=β) (ε:=ε) (q:=q) hc o F sub w a b
      hn hp hd hs endA rank hk present peak data heavy scale p pr
  have isub : I ≤ A.coe := by
    intro x y h
    by_contra n
    have u := sub (show F.Adj x.val y.val from h)
    exact endA.2.1 (A ⊔ G.subgraphOfAdj u)
      (.inl ⟨x.val,x.property,y.val,u,n,(heavy s(x.val,y.val) h).2,rfl⟩)
  have ip : Peak A.coe I (w ∘ embedEdge A) := by
    intro x y m t u ne
    exact peak x.val y.val m t.val (A.adj_sub u) (fun eq => ne (embed_inj A eq))
  have free (e) (h : p = some e) : e ∉ I.edgeSet := by
    intro m
    apply (pr e h).2.not_gt
    apply (heavy _ _).1
    induction e using Sym2.inductionOn with
    | _ x y => exact m
  have kept (e) (m : e ∈ I.edgeSet) : e ∉ Y := by
    have u := kI e m
    rw [edgeSet_deleteEdges] at u
    exact fun t => u.2 (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨e,t,rfl⟩)))
  obtain ⟨inner,assign,direction⟩ := direct_inside endA.2.2.2.1.coe isub ip free kept pat
  obtain ⟨Z,hz,eq,trans⟩ := expand_assignment A Y inner assign
  obtain ⟨z,rooted,fixed,seed,enter,preserve⟩ := orient Z hz
  refine ⟨X,Y,P,j,bj,pat,pac,sc,out,nd,len,kF,kI,ac,tree,id,ix,iy,cap,inside,external,
    miss,minimal,S,Q,W,H,pq,log,inner,z,direction,assign,rooted,?_,seed,enter,?_⟩
  · exact fun x => (fixed x.val x.property).trans (eq x)
  intro f x y r
  have h := trans f x y r
  have a := hz.2 y.val x.val ((hz.1 _).trans (h.mono (deleteEdges_le _)))
  rw [a] at h
  rw [show z y.val = z x.val from by rw [fixed y.val y.property,fixed x.val x.property,a]]
  exact preserve _ x.val x.property h
end Blocks
end
end CoulombR3.Section2.Reduction

