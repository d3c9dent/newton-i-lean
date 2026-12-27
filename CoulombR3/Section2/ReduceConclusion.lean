import CoulombR3.Section2.ReduceEndpoint
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) conclusionEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}

theorem proposition_2_11_reduce_seed (hc : G.Connected) (o : A.verts)
    (F : SimpleGraph V) (sub : F ≤ G)
    (w : Sym2 V → ℝ) (a b : ℕ → ℝ)
    {N η α b₀ δ : ℝ} {g k : ℕ} {B : G.Subgraph}
    {γ β ε : ℕ → ℝ} {q : Sym2 V → ℝ → ℝ}
    (hn : 1 < N) (hp : 0 < α) (hd : 0 < δ) (hs : δ < 1/10)
    (endA : Ended N η α b₀ w g k B A) (rank : graphNullity G < g)
    (hk : 8 ≤ k) (present : ∀ e ∈ cyclic G, e ∉ A.edgeSet → N^(-(4*α)) ≤ w e)
    (peak : Peak G F w)
    (data : ∀ n, n < 2*g →
      γ n < α ∧ b₀ ≤ β n ∧ 0 < β n ∧ β n < 1 ∧ size g (β n) ≤ k ∧
      a n = N^(-γ n) ∧ b n = N^(β n) ∧ a n ≤ b n ∧
      (∀ H : G.Subgraph, H.Connected → H.coe.IsAcyclic → H.edgeSet.ncard ≤ ⌈2/β n⌉₊+1 →
        ∏ e ∈ edges H, w e ≤ N^(1+δ)) ∧
      ¬ Test (· < ·) G q w (size g (β n)) (a n) (b n) (ε n))
    {lam : ℝ} (heavy : ∀ e ∈ F.edgeSet, N^(2*lam) < w e ∧ N^η < w e)
    (scale : ∀ n, n < 2*g → β n ≤ 2*lam)
    (p : Option (Sym2 A.verts))
    (pr : ∀ e, p = some e → e ∈ cyclic A.coe ∧ w (embedEdge A e) ≤ N^(2*lam)) :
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
        ∀ inner, Assignment (A.spanningCoe.deleteEdges {e | e ∈ Z}) inner →
        ∃ z, Assignment U z ∧ (∀ x ∈ A.verts, z x = inner x) ∧
          (∀ x y, U.Reachable x y → y ∈ A.verts → z x ∈ A.verts) ∧
          (∀ v e, (v,e) ∈ Q++W → e.val ∈ U.edgeSet ∧
            ∃ x y, s(x,y) = e.val ∧ R.connectedComponentMk y = v ∧
              (U.deleteEdges {e.val}).Reachable (z y) x) ∧
          ∀ e, ∀ x ∈ A.verts,
            ((A.spanningCoe.deleteEdges {f | f ∈ Z}).deleteEdges {e}).Reachable (inner x) x →
            (U.deleteEdges {e}).Reachable (z x) x  := by
  intro M I
  have inside (x y) (h : F.Adj x y) (m : x ∈ A.verts) : A.Adj x y := by
    by_contra n
    exact endA.2.1 (A ⊔ G.subgraphOfAdj (sub h))
      (.inl ⟨x,m,y,sub h,n,(heavy s(x,y) h).2,rfl⟩)
  have ms : M ≤ G := (deleteEdges_le _).trans sub
  have sep (x y) (h : M.Adj x y) (m : x ∈ A.verts) : False := by
    rw [deleteEdges_adj] at h
    exact h.2 (inside _ _ h.1 m)
  have isub : I ≤ A.coe := by
    intro x y h
    exact inside _ _ h x.property
  have op : Peak G M w := fun u v m => peak u v ((deleteEdges_adj ..).mp m).1
  have ip : Peak A.coe I (w ∘ embedEdge A) := by
    intro u v h t m ne
    exact peak u.val v.val h t.val (A.adj_sub m) (fun eq => ne (embed_inj A eq))
  have ih (e) (h : e ∈ I.edgeSet) : N^(2*lam) < w (embedEdge A e) := by
    apply (heavy _ _).1
    induction e using Sym2.inductionOn with
    | _ x y => exact h
  obtain ⟨X,Y,P,j,bj,pat,ac,s,out,nd,len,kM,kI,rest⟩ :=
    seed_reduction (γ:=γ) (β:=β) (ε:=ε) (q:=q) hc o ms sep I isub w a b ip
      hn hp hd hs endA rank hk present op (by
        intro n m
        obtain ⟨x,y,u,v,c,l,r,d,t,z⟩ := data n m
        refine ⟨x,y,u,v,c,l,r,d,?_,t,z⟩
        intro e h
        exact (Real.rpow_le_rpow_of_exponent_le hn.le (scale n m)).trans_lt
          (heavy e (edgeSet_mono (show M ≤ F from deleteEdges_le _) h)).1)
      ih scale p pr
  refine ⟨X,Y,P,j,bj,pat,ac,s,out,nd,len,?_,kI,rest⟩
  intro x y h
  by_cases m : A.Adj x y
  · let u : A.verts := ⟨x,A.edge_vert m⟩
    let v : A.verts := ⟨y,A.edge_vert (A.adj_symm m)⟩
    exact kI s(u,v) h
  exact kM ((deleteEdges_adj ..).mpr ⟨h,m⟩)
theorem proposition_2_11_reduce_plain (c : D.Connected) (sub : M ≤ D)
    {w : Sym2 V → ℝ} (peak : Peak D M w) {a b β ε : ℕ → ℝ} {g : ℕ}
    {N δ : ℝ} (hn : 1 < N) (hd : 0 < δ) (hs : δ < 1/10)
    (rank : graphNullity D < g) {q : Sym2 V → ℝ → ℝ}
    (data : ∀ n, n < 2*g →
      0 < β n ∧ β n < 1 ∧ b n = N^(β n) ∧ a n ≤ b n ∧
      (∀ f ∈ M.edgeSet, b n < w f) ∧
      (∀ H : D.Subgraph, H.Connected → H.coe.IsAcyclic → H.edgeSet.ncard ≤ ⌈2/β n⌉₊+1 →
        ∏ e ∈ edges H, w e ≤ N^(1+δ)) ∧
      ¬ Test (· < ·) D q w (size g (β n)) (a n) (b n) (ε n)) :
    ∃ L : List (Sym2 V), L.Nodup ∧ L.length < 2*g ∧
      M ≤ D.deleteEdges {e | e ∈ L} ∧ (D.deleteEdges {e | e ∈ L}).IsAcyclic ∧
      (restoreBridges D L).IsTree ∧
      ∃ j ≤ L.length, (∀ e ∈ L, Indexed D (D.deleteEdges {e | e ∈ L}) w q a b ε 0 j e) ∧
        ∃ S P W H, Pruned left right none (Finset.univ : Finset (Live D M)) S P ∧
          Journal D M none w a b 0 S L j W H ∧
          ∃ z : M.ConnectedComponent → V,
            Assignment (D.deleteEdges {e | e ∈ L}) (fun x => z (M.connectedComponentMk x)) ∧
            (∀ v e, (v,e) ∈ P++W → e.val ∉ L ∧
              ∃ x y, s(x,y) = e.val ∧ M.connectedComponentMk y = v ∧
                ((D.deleteEdges {e | e ∈ L}).deleteEdges {e.val}).Reachable (z v) x) ∧
            ∀ v, Anchor v (P++W) H → M.connectedComponentMk (z v) = v := by
  have mt := peak_matching sub peak
  obtain ⟨L,h,n,len,m,ac,t⟩ := scheduled_forest c sub w (protected_peak peak) none a b 0
  refine ⟨L,n,by omega,m,ac,t,?_⟩
  obtain ⟨S,P,j,p,s,_⟩ := h
  change Schedule D M none w a b 0 S L j at s
  obtain ⟨R,eq,rs,W,H,log,pr⟩ := journal s
  let U := Finset.univ \ R.toFinset
  have stay (e : Live D M) (_ : e ∈ S) (ne : e.val ∉ L) : e ∈ U := by
    rw [eq,List.mem_map_of_injective Subtype.val_injective] at ne
    simp [U,ne]
  obtain ⟨_,bound,all⟩ := indexed_trace sub mt hn hd hs rank s U stay
    (fun n _ u => data n (by omega))
  refine ⟨j,by omega,?_,S,P,W,H,p,log,?_⟩
  · have id : liftGraph U = D.deleteEdges {e | e ∈ L} := by rw [eq]; exact lift_delete sub R
    rwa [id] at all
  have id : liftGraph U = D.deleteEdges {e | e ∈ L} := by rw [eq]; exact lift_delete sub R
  have cuts := prune_append p rs pr
  obtain ⟨z,hz,_,en,fix⟩ := orient_fixed none cuts
  refine ⟨z,⟨fun x => (hz.1 x).mono id.le,fun x y r => propagate hz (r.mono id.ge)⟩,
    ?_,fun v m => fix v m.1 m.2⟩
  intro v e m
  obtain ⟨x,y,u,t,r⟩ := en v e m
  refine ⟨?_,x,y,u,t,?_⟩
  · rw [eq,List.mem_map_of_injective Subtype.val_injective]
    exact fun n => (Finset.mem_sdiff.mp ((prune_order cuts).2.2.2.2 v e m).1).2
      (List.mem_toFinset.mpr n)
  rw [← id]
  exact r

theorem heavy_outside {w : Sym2 V → ℝ} {q : Sym2 V → ℝ → ℝ}
    {a b ε : ℕ → ℝ} {i j : ℕ} {e : Sym2 V}
    (h : Indexed G D w q a b ε i j e)
    (heavy : ∀ n, i ≤ n → n < j → a n ≤ b n ∧ b n < w e) :
    ∃ n, i ≤ n ∧ n < j ∧ ∃ C : Finset (Sym2 V), ∃ he : e ∈ C, loopSet G C ∧
      (∀ f ∈ C, f ≠ e → f ∈ D.edgeSet ∧ w e ≤ w f) ∧ cycleSpan q C ⟨e,he⟩ * w e ≤ ε n := by
  obtain ⟨n,l,u,t⟩ := h
  obtain ⟨ab,bw⟩ := heavy n l u
  exact ⟨n,l,u,(t.resolve_left (ab.trans_lt bw).not_ge).resolve_left bw.not_ge⟩
end Blocks
end
end CoulombR3.Section2.Reduction


