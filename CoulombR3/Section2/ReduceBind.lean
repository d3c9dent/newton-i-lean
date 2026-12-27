import CoulombR3.Section2.ReduceReplay
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) bindEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}
inductive BoundTrace (D M : SimpleGraph V) (o : Option M.ConnectedComponent)
    (w : Sym2 V → ℝ) (a b : ℕ → ℝ)
    (z : M.ConnectedComponent → V) (pay : ℕ → Finset (Live D M) → Finset (Live D M) → Prop) :
    ℕ → Finset (Live D M) → List (Sym2 V) → ℕ →
      List (M.ConnectedComponent × Live D M) → Finset (Live D M) → Prop
  | stop {i S C Q} : RootRun D M o w a b z i S C Q ∅ →
      BoundTrace D M o w a b z pay i S (C.map Subtype.val) (i+C.length) Q ∅
  | batch {i S C Q K B T L j W H} :
      RootRun D M o w a b z i S C Q K →
      ClosedPart left right K B → (∃ e ∈ B, ∀ f ∈ B, EdgeChain left right B e f) →
      Core left right o B →
      Ready left right o B (i+C.length) (fun e => w e.val) a b →
      T ⊆ B → (liftGraph T).IsAcyclic → Chords B T w → pay (i+C.length) B T →
      BoundTrace D M o w a b z pay (i+C.length+1) (K \ B) L j W H →
      BoundTrace D M o w a b z pay i S ((C ++ (B \ T).toList).map Subtype.val ++ L) j (Q++W) (T ∪ H)


variable {o : Option M.ConnectedComponent} {w : Sym2 V → ℝ} {a b : ℕ → ℝ}
    {i j : ℕ} {S : Finset (Live D M)} {L : List (Sym2 V)} {P H}

lemma journal_indices (h : Journal D M o w a b i S L j P H) :
    i ≤ j ∧ j ≤ i + L.length := by
  apply advance (o:=o) (K:=S) (w:=w) (a:=a) (b:=b)
  induction h with
  | stop r => exact .stop r
  | batch r c l u d t h q _ ih => exact .batch r c l u d t h q ih

def Charges (D M : SimpleGraph V) (o : Option M.ConnectedComponent) (w : Sym2 V → ℝ)
    (a b : ℕ → ℝ) (i j : ℕ) (H : Finset (Live D M))
    (pay : ℕ → Finset (Live D M) → Finset (Live D M) → Prop) :=
  ∀ n, i ≤ n → n < j → ∀ B T : Finset (Live D M),
    (∃ e ∈ B, ∀ f ∈ B, EdgeChain left right B e f) → Core left right o B →
    Ready left right o B n (fun e => w e.val) a b →
    T ⊆ B → T ⊆ H → Chords B T w → pay n B T

theorem bind_trace (h : Journal D M o w a b i S L j P H)
    {pay : ℕ → Finset (Live D M) → Finset (Live D M) → Prop}
    (charge : Charges D M o w a b i j H pay)
    {z : M.ConnectedComponent → V} (marked : Marked z S P H) :
    BoundTrace D M o w a b z pay i S L j P H := by
  induction h with
  | stop r => exact .stop (run_fixed r marked)
  | @batch i S C Q K B T L j W H run cl link core ready tk ac ch tail ih =>
    have lo := (journal_indices tail).1
    obtain ⟨R,_,rs,p⟩ := replay tail
    have hk : H ⊆ K \ B := (prune_order p).1.trans Finset.sdiff_subset
    have ks := (prune_order (run_spec run).2.2.2.2.2).1
    refine .batch (run_fixed run ?_) cl link core ready tk ac ch
      (charge _ (by omega) lo B T link core ready tk Finset.subset_union_left ch)
      (ih (fun n l u X Y e c d f t q => charge n (by omega) u X Y e c d f
        (t.trans Finset.subset_union_right) q) ?_)
    · intro v m hv
      have nw : v ∉ W.map Prod.fst := by
        intro n
        obtain ⟨⟨x,e⟩,b,r⟩ := List.mem_map.mp n
        change x = v at r
        subst x
        have t := (prune_order p).2.2.2.2 v e b
        exact hv.2 (active_iff.mpr ⟨e,(Finset.mem_sdiff.mp
          (Finset.mem_sdiff.mp t.1).1).1,t.2.2.2.1⟩)
      apply marked v m
      refine ⟨by simp [hv.1,nw],?_⟩
      intro n
      obtain ⟨e,u,t⟩ := active_iff.mp n
      have k := (Finset.mem_union.mp u).elim (fun a => cl.1 (tk a))
        (fun a => (Finset.mem_sdiff.mp (hk a)).1)
      exact hv.2 (active_iff.mpr ⟨e,k,t⟩)
    · intro v m hv
      obtain ⟨e,u,t⟩ := active_iff.mp m
      obtain ⟨k,n⟩ := Finset.mem_sdiff.mp u
      have off := anchor_prefix (run_spec run).2.2.2.2.2 (active_iff.mpr ⟨e,k,t⟩)
      apply marked v (active_iff.mpr ⟨e,(Finset.mem_sdiff.mp (ks k)).1,t⟩)
      refine ⟨by simp [off,hv.1],?_⟩
      intro r
      obtain ⟨f,b,c⟩ := active_iff.mp r
      rcases Finset.mem_union.mp b with d|d
      · exact n (cl.2 f (tk d) v c e k t)
      exact hv.2 (active_iff.mpr ⟨f,d,c⟩)

def BatchSync (G U : SimpleGraph V) (q : Sym2 V → ℝ → ℝ) (w : Sym2 V → ℝ)
    (N : ℝ) (γ : ℕ → ℝ) (n : ℕ) (B T : Finset (Live D M)) :=
  ∀ e ∈ B \ T, ∃ C : Finset (Sym2 V), ∃ he : e.val ∈ C, loopSet G C ∧
    (∀ f ∈ C, f ≠ e.val → f ∈ (liftGraph T).edgeSet ∧ f ∈ U.edgeSet ∧ w e.val ≤ w f) ∧
    cycleSpan q C ⟨e.val,he⟩ * w e.val ≤ N^(-(2*γ n))

theorem root_log (sub : M ≤ D) (v : Option V) {Q}
    (pre : Pruned left right (v.map M.connectedComponentMk) Finset.univ S Q)
    (h : Journal D M (v.map M.connectedComponentMk) w a b i S L j P H) :
    let U := D.deleteEdges {e | e ∈ L}
    liftGraph H ≤ U ∧ ∃ z : M.ConnectedComponent → V,
      Assignment U (fun x => z (M.connectedComponentMk x)) ∧
      (∀ x, v = some x → z (M.connectedComponentMk x) = x) ∧ Marked z S P H ∧
      ∀ u e, (u,e) ∈ Q++P → e.val ∈ U.edgeSet ∧
        ∃ x y, s(x,y) = e.val ∧ M.connectedComponentMk y = u ∧
          (U.deleteEdges {e.val}).Reachable (z u) x := by
  obtain ⟨R,rfl,rs,r⟩ := replay h
  intro U
  have p := prune_append pre rs r
  have eq := lift_delete sub R
  obtain ⟨z,hz,f,en,fix⟩ := orient_fixed v p
  refine ⟨(lift_mono (prune_order p).1).trans eq.le,z,
    ⟨fun x => (hz.1 x).mono eq.le,fun _ _ a => propagate hz (a.mono eq.ge)⟩,f,
    fun u m t => fix u (by simp [anchor_prefix pre m,t.1]) t.2,?_⟩
  intro u e m
  obtain ⟨x,y,d,b,a⟩ := en u e m
  exact ⟨edgeSet_mono eq.le ((lift_mem _ _).mpr ((prune_order p).2.2.2.2 u e m).1),
    x,y,d,b,a.mono (deleteEdges_mono eq.le)⟩
def Profile (D M : SimpleGraph V) (w : Sym2 V → ℝ) (q : Sym2 V → ℝ → ℝ)
    (g : ℕ) (N δ : ℝ) (a b γ β : ℕ → ℝ) :=
  ∀ n, n < 2*g → 0 < β n ∧ β n < 1 ∧ b n = N^(β n) ∧ a n ≤ b n ∧
    (∀ f ∈ M.edgeSet, b n < w f) ∧
    ScaleData D w q g N δ (β n) (a n) (b n) (N^(-(2*γ n)))

def Sealed (D M : SimpleGraph V) (w : Sym2 V → ℝ) (q : Sym2 V → ℝ → ℝ)
    (N : ℝ) (a b γ : ℕ → ℝ) (i : ℕ) (L : List (Sym2 V)) (z : V → V) :=
  let U := D.deleteEdges {e | e ∈ L}
  ∃ S Q W H j, j ≤ i + L.length ∧ Pruned left right none (Finset.univ : Finset (Live D M)) S Q ∧
    BoundTrace D M none w a b (fun v => z (pick v)) (BatchSync D U q w N γ) i S L j W H ∧
    ∀ v e, (v,e) ∈ Q++W → e.val ∈ U.edgeSet ∧
      ∃ x y, s(x,y) = e.val ∧ M.connectedComponentMk y = v ∧
        (U.deleteEdges {e.val}).Reachable (z y) x

theorem seal_plain (sub : M ≤ D) (mt : Matching M)
    {N δ : ℝ} {g : ℕ} {γ β : ℕ → ℝ} {q : Sym2 V → ℝ → ℝ}
    (hn : 1 < N) (hd : 0 < δ) (hs : δ < 1/10) (rank : graphNullity D < g)
    (data : Profile D M w q g N δ a b γ β)
    (limit : i+L.length ≤ 2*g) (s : Scheduled D M w none a b i L) :
    ∃ z, Assignment (D.deleteEdges {e | e ∈ L}) z ∧ Sealed D M w q N a b γ i L z := by
  obtain ⟨S,Q,j,p,t,_⟩ := s
  change Schedule D M none w a b i S L j at t
  obtain ⟨_,_,_,W,H,h,_⟩ := journal t
  have bound := (journal_indices h).2
  obtain ⟨le,z,assign,_,mark,en⟩ := root_log sub none p h
  refine ⟨_,assign,S,Q,W,H,j,bound,p,?_,?_⟩
  · simp only [pick_eq]
    apply bind_trace h _ mark
    intro n _ hi B T link c r tk th ch e he
    obtain ⟨bp,bu,sc,ab,fu,tree,safe⟩ := data n (by omega)
    obtain ⟨C,hc,l,path,m⟩ := unrooted_sync sub mt link c r hn bp bu hd hs sc ab fu
      tree rank safe ch e he
    refine ⟨C,hc,l,?_,m⟩
    intro f u n
    exact ⟨(path f u n).1,edgeSet_mono ((lift_mono th).trans le) (path f u n).1,(path f u n).2⟩
  · intro v e m
    obtain ⟨u,x,y,r,t,h⟩ := en v e m
    exact ⟨u,x,y,r,t,by simpa only [t] using h⟩
end Blocks
end
end CoulombR3.Section2.Reduction


