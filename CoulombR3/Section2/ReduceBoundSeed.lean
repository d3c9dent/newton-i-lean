import CoulombR3.Section2.ReduceFixed
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) seedBoundEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}
theorem seed_bound (hc : G.Connected) (o : A.verts)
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
          InsideTrace A.coe I (w ∘ embedEdge A) (q ∘ embedEdge A) N a b γ j p Y inner ∧
          BoundTrace D R (some (R.connectedComponentMk o.val)) (priority R w) a b
            (fun v => z (pick v)) (BatchSync G U q w N γ) 0 S X j W H ∧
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
  have ca := endA.2.2.2.1
  have prof : Profile A.coe I (w ∘ embedEdge A) (q ∘ embedEdge A) g N δ a b γ β := by
    intro n m
    obtain ⟨_,_,bp,bu,_,_,wb,ab,tr,safe⟩ := data n m
    refine ⟨bp,bu,wb,ab,?_,pull_scale ⟨tr,safe⟩ A⟩
    intro e he
    rw [wb]
    apply (Real.rpow_le_rpow_of_exponent_le hn.le (scale n m)).trans_lt
    apply (heavy _ _).1
    induction e using Sym2.inductionOn with
    | _ x y => exact he
  obtain ⟨inner,assign,direction⟩ := seal_inside ca.coe isub ip hn hd hs
    ((embed_rank ca).trans_lt ((rank_mono A.spanningCoe_le).trans_lt rank)) prof cap.le free kept pat
  obtain ⟨Z,hz,eq,trans⟩ := expand_assignment A Y inner assign
  let Y' := Y.map (embedEdge A)
  let D := trim G A.spanningCoe P
  let R := restoreBridges A.spanningCoe P ⊔ M
  let U := G.deleteEdges {e | e ∈ X++Y'}
  have ins (e) (he : e ∈ Y') : e ∈ A.edgeSet := by
    obtain ⟨f,m,rfl⟩ := List.mem_map.mp he
    have k : f ∈ A.coe.edgeSet := by
      have h := pat
      cases p with
      | some u =>
        obtain ⟨L,ey,t,_⟩ := h
        rw [ey] at m
        rcases List.mem_cons.mp m with rfl|m
        · exact (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp (pr _ rfl).1).1
        exact edgeSet_mono (deleteEdges_le _) (scheduled_mem t _ m).1
      | none =>
        by_cases r : graphNullity A.coe = 1
        · simp only [ScheduledInternal,r,ite_true] at h
          obtain ⟨u,t,ey,_⟩ := h
          rw [ey,List.mem_singleton] at m
          subst f
          exact (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp t).1
        simp only [ScheduledInternal,r,ite_false] at h
        exact (scheduled_mem h _ m).1
    rw [Subgraph.edgeSet_coe] at k
    exact k
  have internal : (A.spanningCoe.deleteEdges {e | e ∈ Y'}).IsAcyclic := by
    apply ac.anti
    intro x y m
    rw [deleteEdges_adj] at m ⊢
    exact ⟨A.adj_sub m.1,fun t => (List.mem_append.mp t).elim (fun u => out _ u m.1) m.2⟩
  have ms : M ≤ G := (deleteEdges_le _).trans sub
  have sep (x y) (u : M.Adj x y) (m : x ∈ A.verts) : False := by
    rw [deleteEdges_adj] at u
    exact endA.2.1 _ (.inl ⟨x,m,y,sub u.1,u.2,(heavy s(x,y) u.1).2,rfl⟩)
  have ext := restored_exterior ca o ms (peak_matching ms
    (show Peak G M w from fun u v h => peak u v ((deleteEdges_adj ..).mp h).1)) sep P pac
  obtain ⟨le,outer,ho,fix,mark,en⟩ := root_log ext.2.1 (some o.val) pq log
  obtain ⟨z,rooted,roots,fixed,seed,off,preserve⟩ := reorient_fixed ca o X Y' P out ins pac
    internal ac (by rw [← id]; exact inf_le_left) _ Z ho (fix _ rfl) hz
  have bound : BoundTrace D R (some (R.connectedComponentMk o.val)) (priority R w) a b
      (fun v => z (pick v)) (BatchSync G U q w N γ) 0 S X j W H := by
    apply bind_trace log
    · intro n _ hi K T link core ready tk th ch x hx
      have h : n < 2*g := by omega
      obtain ⟨ha,hb,bp,bu,c,wa,wb,ab,tr,safe⟩ := data n h
      have fu (e) (m : e ∈ R.edgeSet) (nA : e ∉ A.edgeSet) : N^(β n) < w e := by
        rw [show R = _ from rfl,edgeSet_sup] at m
        have mm := m.resolve_left (fun t => nA (edgeSet_mono (restoreBridges_le _ _) t))
        exact (Real.rpow_le_rpow_of_exponent_le hn.le (scale n h)).trans_lt
          (heavy _ (edgeSet_mono (show M ≤ F from deleteEdges_le _) mm)).1
      have ep : ∀ u v, u ∉ A.verts → R.Adj u v →
          ∀ t, D.Adj v t → s(v,t) ≠ s(u,v) → w s(v,t) < w s(u,v) := by
        intro u v m b t d
        have f := b.resolve_left (fun y => m (A.edge_vert (restoreBridges_le _ _ y)))
        exact peak u v ((deleteEdges_adj ..).mp f).1 t (ext.1 d)
      obtain ⟨C,m,l,path,span⟩ := exterior_sync ext hn hp ha hb bp bu hd hs endA c rank
        tr fu link core wa wb ab ready ep tk ch safe x hx
      refine ⟨C,m,l,?_,span⟩
      intro f t n
      obtain ⟨u,v,r⟩ := path f t n
      have g := edgeSet_mono ((lift_mono th).trans le) u
      rw [edgeSet_deleteEdges] at g
      refine ⟨u,?_,r⟩
      unfold U
      rw [edgeSet_deleteEdges]
      exact ⟨edgeSet_mono ext.1 g.1,fun h => (List.mem_append.mp h).elim g.2 (fun y => v (ins _ y))⟩
    · intro v m t
      have k := mark v m t
      have y := roots (pick v)
      change z (pick v) = outer (R.connectedComponentMk (pick v)) ∨
        (outer (R.connectedComponentMk (pick v)) ∈ A.verts ∧ z (pick v) ∈ A.verts) at y
      rw [pick_eq] at y
      rcases y with u|⟨u,r⟩
      · exact (congrArg R.connectedComponentMk u).trans k
      exact ((ext.2.2.1 _).mpr r).trans (((ext.2.2.1 _).mpr u).symm.trans k)
  refine ⟨X,Y,P,j,bj,pat,pac,sc,out,nd,len,kF,kI,ac,tree,id,ix,iy,cap,inside,external,
    miss,minimal,S,Q,W,H,pq,log,inner,z,direction,bound,assign,rooted,?_,seed,?_,?_⟩
  · exact fun x => (fixed x.val x.property).trans (eq x)
  · intro v e m
    obtain ⟨a,x,y,d,t,r⟩ := en v e m
    have n := ext.2.2.2.1 e
    rw [edgeSet_deleteEdges] at a
    have b : e.val ∈ U.edgeSet := by
      unfold U
      rw [edgeSet_deleteEdges]
      exact ⟨edgeSet_mono ext.1 a.1,fun h => (List.mem_append.mp h).elim a.2 (fun z => n (ins _ z))⟩
    have adj : (D.deleteEdges {e | e ∈ X}).Adj x y := by
      rw [← mem_edgeSet,d,edgeSet_deleteEdges]; exact a
    have adj' : U.Adj x y := by rw [← mem_edgeSet,d]; exact b
    refine ⟨b,x,y,d,t,?_⟩
    rw [rooted.2 y x adj'.symm.reachable]
    apply off _ n x
    have same := ho.2 x y adj.reachable
    change outer (R.connectedComponentMk x) = outer (R.connectedComponentMk y) at same
    rw [t] at same
    rw [← same] at r
    exact r
  intro f x y r
  have h := trans f x y r
  have a := hz.2 y.val x.val ((hz.1 _).trans (h.mono (deleteEdges_le _)))
  rw [a] at h
  rw [show z y.val = z x.val from by rw [fixed y.val y.property,fixed x.val x.property,a]]
  exact preserve _ x.val x.property h
end Blocks
end
end CoulombR3.Section2.Reduction


