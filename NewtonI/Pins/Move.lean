import NewtonI.Reduce.Proposition
import CoulombR3.Section2.ReduceBind
import CoulombR3.Section2.ReduceBound
import NewtonI.Pins.Restrict

open SimpleGraph Set Filter
open scoped Classical Sym2
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

open Trial Cover Timing CoulombR3.Section2 CoulombR3.Section2.Reduction
open CoulombR3.Section2.Reduction.Blocks CoulombR3.Section2.Sync
open scoped Classical

variable {V : Type} [Fintype V]
variable {D M : SimpleGraph V}
local instance (priority := high) moveEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

/-! ### Forest paths of unsynchronized chords

The reduction records a chord set `B \ T` and, through `Chords B T w`,
only the existence of a walk in the retained forest for each chord.  The
canonical witness below gives a concrete cycle.  Because the retained
forest is acyclic, every witnessing walk has the same edge set; this is
what makes the cover independent of the `Classical.choose` performed
inside `Chords`.
-/

/-- Canonical forest walk of a chord, taken from its `Chords` witness. -/
noncomputable def chordAdj {K T : Finset (Live D M)} {w : Sym2 V → ℝ}
    (ch : Chords K T w) (e : Live D M) (he : e ∈ K \ T) :
    (liftGraph K).Adj (ends e.val).1 (ends e.val).2 :=
  (ch e he).choose

/-- The companion walk in the retained forest. -/
noncomputable def chordWalk {K T : Finset (Live D M)} {w : Sym2 V → ℝ}
    (ch : Chords K T w) (e : Live D M) (he : e ∈ K \ T) :
    (liftGraph K).Walk (ends e.val).2 (ends e.val).1 :=
  ((ch e he).choose_spec).choose

lemma chordWalk_spec {K T : Finset (Live D M)} {w : Sym2 V → ℝ}
    (ch : Chords K T w) (e : Live D M) (he : e ∈ K \ T) :
    (Walk.cons (chordAdj ch e he) (chordWalk ch e he)).IsCycle ∧
      ∀ f ∈ (chordWalk ch e he).edges,
        f ∈ (liftGraph T).edgeSet ∧ w e.val ≤ w f :=
  ((ch e he).choose_spec).choose_spec

/-- The cycle associated to a chord: the chord together with its forest
path. -/
noncomputable def chordCycle {K T : Finset (Live D M)} {w : Sym2 V → ℝ}
    (ch : Chords K T w) (e : Live D M) (he : e ∈ K \ T) : Finset (Sym2 V) :=
  insert e.val (chordWalk ch e he).edges.toFinset

lemma mem_chordCycle {K T : Finset (Live D M)} {w : Sym2 V → ℝ}
    (ch : Chords K T w) (e : Live D M) (he : e ∈ K \ T) :
    e.val ∈ chordCycle ch e he :=
  Finset.mem_insert_self _ _

lemma chord_not_mem_walk {K T : Finset (Live D M)} {w : Sym2 V → ℝ}
    (ch : Chords K T w) (e : Live D M) (he : e ∈ K \ T) :
    e.val ∉ (chordWalk ch e he).edges := by
  have hcyc := (chordWalk_spec ch e he).1
  have hnot := hcyc.isTrail.edges_nodup
  rw [Walk.edges_cons, List.nodup_cons] at hnot
  have heq : s((ends e.val).1, (ends e.val).2) = e.val := ends_eq _
  have hnot' := hnot.1
  rwa [heq] at hnot'

/-- Every `Chords` witnessing walk traverses exactly the canonical forest
path.  This uses only acyclicity of the retained forest. -/
lemma chordWalk_eq_of_witness {K T : Finset (Live D M)} {w : Sym2 V → ℝ}
    (ch : Chords K T w) (ac : (liftGraph T).IsAcyclic) {e : Live D M}
    (he : e ∈ K \ T)
    {p : (liftGraph K).Walk (ends e.val).2 (ends e.val).1}
    (hp : ∃ h : (liftGraph K).Adj (ends e.val).1 (ends e.val).2,
      (Walk.cons h p).IsCycle ∧
        ∀ f ∈ p.edges, f ∈ (liftGraph T).edgeSet ∧ w e.val ≤ w f) :
    p.edges = (chordWalk ch e he).edges := by
  obtain ⟨h, hcyc, hpath⟩ := hp
  let pT : (liftGraph T).Walk (ends e.val).2 (ends e.val).1 :=
    p.transfer (liftGraph T) (fun f hf => (hpath f hf).1)
  let qT : (liftGraph T).Walk (ends e.val).2 (ends e.val).1 :=
    (chordWalk ch e he).transfer (liftGraph T)
      (fun f hf => ((chordWalk_spec ch e he).2 f hf).1)
  have hpPath : p.IsPath := by
    have ht := hcyc.isPath_tail
    rw [Walk.tail_cons] at ht
    simpa using ht
  have hqPath : (chordWalk ch e he).IsPath := by
    have ht := (chordWalk_spec ch e he).1.isPath_tail
    rw [Walk.tail_cons] at ht
    simpa using ht
  have hpT : pT.IsPath := by
    rw [Walk.isPath_def, Walk.support_transfer]
    exact hpPath.support_nodup
  have hqT : qT.IsPath := by
    rw [Walk.isPath_def, Walk.support_transfer]
    exact hqPath.support_nodup
  have heq : pT = qT := by
    haveI : Subsingleton ((liftGraph T).Path (ends e.val).2 (ends e.val).1) :=
      ac.subsingleton_path (ends e.val).2 (ends e.val).1
    exact congrArg Subtype.val (Subsingleton.elim
      (⟨pT, hpT⟩ : (liftGraph T).Path (ends e.val).2 (ends e.val).1)
      (⟨qT, hqT⟩ : (liftGraph T).Path (ends e.val).2 (ends e.val).1))
  have heq' := congrArg (fun q : (liftGraph T).Walk (ends e.val).2
    (ends e.val).1 => q.edges) heq
  simpa [pT, qT] using heq'

/-- A batch payment that also records the cycle-length bound.  The cycle is
the concrete forest cycle `chordCycle` of the `Chords` witness, so no
`Classical.choose` can replace it by an unrelated loop. -/
def BoundedBatchSync (D M U : SimpleGraph V) (q : Sym2 V → ℝ → ℝ) (w : Sym2 V → ℝ)
    (N : ℝ) (γ : ℕ → ℝ) (k n : ℕ) (B T : Finset (Live D M))
    (ch : Chords B T w) : Prop :=
  ∀ e (he : e ∈ B \ T),
    e.val ∈ chordCycle ch e he ∧
    loopSet D (chordCycle ch e he) ∧
    (∀ f ∈ chordCycle ch e he, f ≠ e.val →
      f ∈ (liftGraph T).edgeSet ∧ f ∈ U.edgeSet ∧ w e.val ≤ w f) ∧
    cycleSpan q (chordCycle ch e he) ⟨e.val, mem_chordCycle ch e he⟩ * w e.val ≤
      N ^ (-(2 * γ n)) ∧
    (chordCycle ch e he).card ≤ k

/-- The cycle produced by the unrooted sync step has length at most the
component bound supplied by `unrooted_bounds`. -/
lemma bounded_unrooted_sync {D M : SimpleGraph V}
    (sub : M ≤ D) (mt : Matching M)
    {K T : Finset (Live D M)}
    (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f)
    (core : Core left right none K)
    {w : Sym2 V → ℝ} {a b : ℕ → ℝ} {i g k : ℕ}
    (ready : Ready left right none K i (fun e => w e.val) a b)
    {N β δ ε : ℝ} (hn : 1 < N) (hb : 0 < β) (hu : β < 1) (hd : 0 < δ) (hs : δ < 1 / 10)
    (scale : b i = N ^ β) (ab : a i ≤ b i) (fuse : ∀ f ∈ M.edgeSet, b i < w f)
    (tree : ∀ H : D.Subgraph, H.Connected → H.coe.IsAcyclic →
      H.edgeSet.ncard ≤ ⌈2 / β⌉₊ + 1 →
      ∏ e ∈ edges H, w e ≤ N ^ (1 + δ))
    (rank : graphNullity D < g) {q : Sym2 V → ℝ → ℝ}
    (safe : ¬ Test (· < ·) D q w (Sync.size g β) (a i) (b i) ε)
    (hk : Sync.size g β ≤ k)
    (ch : Chords K T w) (x : Live D M) (hx : x ∈ K \ T) :
    x.val ∈ chordCycle ch x hx ∧ loopSet D (chordCycle ch x hx) ∧
      (∀ f ∈ chordCycle ch x hx, f ≠ x.val →
        f ∈ (liftGraph T).edgeSet ∧ w x.val ≤ w f) ∧
      cycleSpan q (chordCycle ch x hx)
          ⟨x.val, mem_chordCycle ch x hx⟩ * w x.val ≤ ε ∧
      (chordCycle ch x hx).card ≤ k := by
  obtain ⟨sz, multi⟩ := unrooted_bounds sub mt link core ready hn hb hu hd hs scale fuse tree
    rank x (Finset.mem_sdiff.mp hx).1
  let A := liftedComponent sub K (ends x.val).1
  have con : A.Connected :=
    ⟨((liftGraph K).connectedComponentMk (ends x.val).1).connected_toSubgraph.coe⟩
  have lo : ∀ f ∈ A.edgeSet, a i < w f := by
    intro f
    induction f using Sym2.inductionOn with
    | _ u v =>
      intro h
      have m : (liftGraph K).Adj u v := (show A.Adj u v from h).2.2
      rw [liftGraph, sup_adj, fromEdgeSet_adj] at m
      rcases m with m | ⟨⟨e, he, eq⟩, _⟩
      · exact (ab.trans_lt (fuse _ m))
      · rw [← eq]
        exact ready.1 e he
  let uv := chordAdj ch x hx
  let p := chordWalk ch x hx
  have spec := chordWalk_spec ch x hx
  have cyc : (Walk.cons uv p).IsCycle := spec.1
  have path : ∀ f ∈ p.edges, f ∈ (liftGraph T).edgeSet ∧ w x.val ≤ w f := spec.2
  let C := chordCycle ch x hx
  have he : x.val ∈ C := mem_chordCycle ch x hx
  have loop : loopSet D C := by
    apply loop_mono ((lift_mono (Finset.subset_univ K)).trans (original sub).le)
    exact ⟨_, _, cyc, by simp [C, chordCycle, p, ends_eq]⟩
  have incl : (↑C : Set _) ⊆ A.edgeSet := by
    intro f hf
    apply lifted_walk sub K _ (Walk.cons uv p) .rfl
    simpa [C, chordCycle, p, ends_eq] using hf
  have low : ∀ f ∈ C, w x.val ≤ w f := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact le_rfl
    · exact (path f (List.mem_toFinset.mp hf)).2
  have path' : ∀ f ∈ C, f ≠ x.val → f ∈ (liftGraph T).edgeSet ∧ w x.val ≤ w f := by
    intro f hf ne
    exact path f (List.mem_toFinset.mp ((Finset.mem_insert.mp hf).resolve_left ne))
  have eq : cycleMinWeight w C ⟨_, he⟩ = w x.val :=
    le_antisymm (Finset.inf'_le w he) (Finset.le_inf' _ w low)
  have span : cycleSpan q C ⟨x.val, he⟩ * w x.val ≤ ε := by
    by_contra! bad
    apply safe
    refine ⟨C, loop, ⟨_, he⟩, by rw [eq]; exact bad, ?_⟩
    rcases le_or_gt (w x.val) (b i) with h | h
    · exact .inr ⟨A, con, sz.le, multi h, incl, lo⟩
    · have bound := Set.ncard_le_ncard incl
      rw [Set.ncard_coe_finset] at bound
      exact .inl ⟨bound.trans sz.le, fun f hf => h.trans_le (low f hf)⟩
  have card : C.card ≤ k := by
    have bound := Set.ncard_le_ncard incl
    rw [Set.ncard_coe_finset] at bound
    exact (bound.trans sz.le).trans hk
  exact ⟨mem_chordCycle ch x hx, loop, path', span, card⟩

/-- Every batch of a sealed reduction admits cycles of length at most `k`. -/
lemma bounded_batch_of_profile {D M : SimpleGraph V}
    (sub : M ≤ D) (mt : Matching M)
    {w : Sym2 V → ℝ} {q : Sym2 V → ℝ → ℝ} {g k : ℕ} {N δ : ℝ}
    {a b γ β : ℕ → ℝ}
    (hn : 1 < N) (hd : 0 < δ) (hs : δ < 1 / 10)
    (rank : graphNullity D < g)
    (data : ∀ n, n < 2 * g →
      0 < β n ∧ β n < 1 ∧ b n = N ^ (β n) ∧ a n ≤ b n ∧
      (∀ f ∈ M.edgeSet, b n < w f) ∧
      (∀ H : D.Subgraph, H.Connected → H.coe.IsAcyclic →
        H.edgeSet.ncard ≤ ⌈2 / β n⌉₊ + 1 →
        ∏ e ∈ edges H, w e ≤ N ^ (1 + δ)) ∧
      ¬ Test (· < ·) D q w (Sync.size g (β n)) (a n) (b n) (N ^ (-(2 * γ n))))
    (hk : ∀ n, n < 2 * g → Sync.size g (β n) ≤ k)
    {U : SimpleGraph V}
    {n : ℕ} (hn2 : n < 2 * g)
    {B T : Finset (Live D M)}
    (link : ∃ e ∈ B, ∀ f ∈ B, EdgeChain left right B e f)
    (core : Core left right none B)
    (ready : Ready left right none B n (fun e => w e.val) a b)
    (ch : Chords B T w) (hU : liftGraph T ≤ U) :
    BoundedBatchSync D M U q w N γ k n B T ch := by
  intro e he
  obtain ⟨bp, bu, sc, ab, fu, tree, safe⟩ := data n hn2
  obtain ⟨hc, loop, path, span, card⟩ :=
    bounded_unrooted_sync sub mt link core ready hn bp bu hd hs sc ab fu tree rank safe
      (hk n hn2) ch e he
  refine ⟨hc, loop, ?_, span, card⟩
  intro f hf hne
  exact ⟨(path f hf hne).1, edgeSet_mono hU (path f hf hne).1, (path f hf hne).2⟩

lemma boundTrace_start {D M : SimpleGraph V}
    {w : Sym2 V → ℝ} {a b : ℕ → ℝ}
    {z : M.ConnectedComponent → V}
    {pay : ℕ → Finset (Live D M) → Finset (Live D M) → Prop}
    {i j : ℕ} {S : Finset (Live D M)} {L : List (Sym2 V)}
    {P : List (M.ConnectedComponent × Live D M)} {Hset : Finset (Live D M)}
    (trace : BoundTrace D M none w a b z pay i S L j P Hset) : i ≤ j := by
  induction trace with
  | stop r => omega
  | batch run cl link core ready tk ac ch pay tail ih => omega

/-- A certificate that every edge on an unsynchronized forest path of a
sealed reduction belongs to a given ambient set.  The certificate is a type
rather than a proposition so that it can be passed through `choose` as an
explicit witness for the actual trace; its `batch` constructor records the
universal statement about all `Chords` witnesses, not merely a chosen one. -/
inductive TraceCovers {V X : Type} [Fintype V]
    (emb : Sym2 V → Sym2 X)
    {D M : SimpleGraph V} {o : Option M.ConnectedComponent}
    {w : Sym2 V → ℝ} {a b : ℕ → ℝ} {z : M.ConnectedComponent → V}
    {pay : ℕ → Finset (Live D M) → Finset (Live D M) → Prop} :
    {i : ℕ} → {S : Finset (Live D M)} → {L : List (Sym2 V)} → {j : ℕ} →
    {P : List (M.ConnectedComponent × Live D M)} → {H : Finset (Live D M)} →
    (trace : BoundTrace D M o w a b z pay i S L j P H) → Finset (Sym2 X) → Type
  | stop {i S C Q} (r : RootRun D M o w a b z i S C Q ∅)
      (Pset : Finset (Sym2 X)) :
      TraceCovers emb (BoundTrace.stop r) Pset
  | batch {i S C Q K B T L j W H}
      {run : RootRun D M o w a b z i S C Q K}
      {cl : ClosedPart left right K B}
      {link : ∃ e ∈ B, ∀ f ∈ B, EdgeChain left right B e f}
      {core : Core left right o B}
      {ready : Ready left right o B (i + C.length) (fun e => w e.val) a b}
      {tk : T ⊆ B} {ac : (liftGraph T).IsAcyclic} {ch : Chords B T w}
      {payn : pay (i + C.length) B T}
      {tail : BoundTrace D M o w a b z pay (i + C.length + 1) (K \ B) L j W H}
      (Pset : Finset (Sym2 X))
      (h : ∀ e (he : e ∈ B \ T)
        (hh : (liftGraph B).Adj (ends e.val).1 (ends e.val).2)
        (p : (liftGraph B).Walk (ends e.val).2 (ends e.val).1),
        (Walk.cons hh p).IsCycle →
        (∀ f ∈ p.edges, f ∈ (liftGraph T).edgeSet ∧ w e.val ≤ w f) →
        ∀ f ∈ p.edges, emb f ∈ Pset)
      (ht : TraceCovers emb tail Pset) :
      TraceCovers emb (BoundTrace.batch run cl link core ready tk ac ch payn tail) Pset

/-- Computational record of the synchronized chords, forest-path edges, and
their union. Coverage is recorded separately so that `choose` exposes a
single witness for both the cardinality bound and the cycle covering. -/
structure SyncData (V : Type) where
  edges : Finset (Sym2 V)
  chords : Finset (Sym2 V)
  paths : Finset (Sym2 V)

/-- Geometric covering extracted from a bound trace: every unsync chord has a
witnessing cycle of length at most `k` inside `edges`, every forest-path edge
of those cycles lies in `paths`, and `edges` is contained in the original
graph. -/
def SyncCoverSpec (D : SimpleGraph V) (L : List (Sym2 V)) (k : ℕ)
    (S : SyncData V) : Prop :=
  S.edges.card ≤ L.length * k ∧
    (∀ f ∈ S.edges, f ∈ D.edgeSet) ∧
    S.chords ⊆ S.edges ∧
    S.paths ⊆ S.edges ∧
    (∀ e ∈ S.chords, ∃ C : Finset (Sym2 V), e ∈ C ∧ loopSet D C ∧
      C.card ≤ k ∧ C ⊆ S.edges ∧ C \ {e} ⊆ S.paths) ∧
    (∀ f ∈ S.paths, ∃ C : Finset (Sym2 V), loopSet D C ∧ C.card ≤ k ∧
      C ⊆ S.edges ∧ f ∈ C)

lemma loopSet_subset_edgeSet {D : SimpleGraph V} {C : Finset (Sym2 V)}
    (h : loopSet D C) : ∀ f ∈ C, f ∈ D.edgeSet := by
  obtain ⟨_, p, _, rfl⟩ := h
  intro f hf
  exact p.edges_subset_edgeSet (List.mem_toFinset.mp hf)

/-- Existence of a synchronized covering extracted from a bound trace.
The empty record is used on the stop branch. The batch branch keeps the
full `(hbound e he).choose_spec` of each selected cycle and merges that
covering with the recursive record. -/
lemma exists_sync_edges {D M : SimpleGraph V}
    (sub : M ≤ D) (mt : Matching M)
    {w : Sym2 V → ℝ} {q : Sym2 V → ℝ → ℝ} {g k : ℕ} {N δ : ℝ}
    {a b γ β : ℕ → ℝ}
    (hn : 1 < N) (hd : 0 < δ) (hs : δ < 1 / 10)
    (rank : graphNullity D < g)
    (data : ∀ n, n < 2 * g →
      0 < β n ∧ β n < 1 ∧ b n = N ^ (β n) ∧ a n ≤ b n ∧
      (∀ f ∈ M.edgeSet, b n < w f) ∧
      (∀ H : D.Subgraph, H.Connected → H.coe.IsAcyclic →
        H.edgeSet.ncard ≤ ⌈2 / β n⌉₊ + 1 →
        ∏ e ∈ edges H, w e ≤ N ^ (1 + δ)) ∧
      ¬ Test (· < ·) D q w (Sync.size g (β n)) (a n) (b n) (N ^ (-(2 * γ n))))
    (hk : ∀ n, n < 2 * g → Sync.size g (β n) ≤ k)
    {U : SimpleGraph V}
    {z : M.ConnectedComponent → V}
    {i j : ℕ} {S : Finset (Live D M)} {L : List (Sym2 V)}
    {P : List (M.ConnectedComponent × Live D M)} {Hset : Finset (Live D M)}
    (hj : j < 2 * g)
    (trace : BoundTrace D M none w a b z (BatchSync D U q w N γ) i S L j P Hset) :
    ∃ Ssync : SyncData V, SyncCoverSpec D L k Ssync ∧
      ∀ (W : Type) (emb : Sym2 V → Sym2 W) (P : Finset (Sym2 W)),
        (∀ f ∈ Ssync.paths, emb f ∈ P) → Nonempty (TraceCovers emb trace P) := by
  induction trace with
  | stop r =>
    refine ⟨⟨∅, ∅, ∅⟩, ?_, ?_⟩
    · simp [SyncCoverSpec]
    · intro W emb P hP
      exact ⟨TraceCovers.stop (emb := emb) (Pset := P) r⟩
  | @batch i S C Q K B T L j W Hset run cl link core ready tk ac ch pay tail ih =>
    have htailj : j < 2 * g := hj
    obtain ⟨Stail, htail⟩ := ih htailj
    obtain ⟨hcardT, hsubT, hchT, hpaT, hcycT, hpathT⟩ := htail.1
    have hstart : i + C.length + 1 ≤ j := boundTrace_start tail
    have hnB : i + C.length < 2 * g := by omega
    have hbound := bounded_batch_of_profile (U := liftGraph T) sub mt hn hd hs rank data hk
      hnB link core ready ch le_rfl
    let pick : Live D M → Finset (Sym2 V) := fun e =>
      if he : e ∈ B \ T then chordCycle ch e he else ∅
    let pickPaths : Live D M → Finset (Sym2 V) := fun e =>
      if he : e ∈ B \ T then chordCycle ch e he \ {e.val} else ∅
    let now := (B \ T).biUnion pick
    let chordsNow := (B \ T).image Subtype.val
    let pathsNow := (B \ T).biUnion pickPaths
    let Ssync : SyncData V := ⟨now ∪ Stail.edges, chordsNow ∪ Stail.chords,
      pathsNow ∪ Stail.paths⟩
    have hpick (e : Live D M) (he : e ∈ B \ T) : pick e = chordCycle ch e he := by
      unfold pick
      rw [dite_eq_left he]
    have hpickPaths (e : Live D M) (he : e ∈ B \ T) :
        pickPaths e = chordCycle ch e he \ {e.val} := by
      unfold pickPaths
      rw [dite_eq_left he]
    have hnow : now.card ≤ (B \ T).card * k := by
      refine (Finset.card_biUnion_le).trans ?_
      have hsum : ∑ e ∈ B \ T, (pick e).card ≤ ∑ e ∈ B \ T, k := by
        apply Finset.sum_le_sum
        intro e he
        rw [hpick e he]
        exact (hbound e he).2.2.2.2
      exact hsum.trans (by simp [Finset.sum_const, Nat.mul_comm])
    have hlen : (B \ T).card ≤
        ((C ++ (B \ T).toList).map Subtype.val ++ L).length := by
      simp [List.length_append, Finset.length_toList]
      omega
    have hcard : Ssync.edges.card ≤
        ((C ++ (B \ T).toList).map Subtype.val ++ L).length * k := by
      have htail' : Stail.edges.card ≤ L.length * k := hcardT
      change (now ∪ Stail.edges).card ≤
        ((C ++ (B \ T).toList).map Subtype.val ++ L).length * k
      calc (now ∪ Stail.edges).card
          ≤ now.card + Stail.edges.card := Finset.card_union_le _ _
        _ ≤ (B \ T).card * k + L.length * k := Nat.add_le_add hnow htail'
        _ ≤ ((C ++ (B \ T).toList).map Subtype.val ++ L).length * k := by
          have hfull : ((C ++ (B \ T).toList).map Subtype.val ++ L).length =
              C.length + (B \ T).card + L.length := by
            simp [List.length_append, Finset.length_toList, Nat.add_assoc]
          rw [hfull]
          nlinarith
    have hsub : ∀ f ∈ Ssync.edges, f ∈ D.edgeSet := by
      intro f hf
      change f ∈ now ∪ Stail.edges at hf
      rcases Finset.mem_union.mp hf with hf | hf
      · obtain ⟨e, he, hfC⟩ := Finset.mem_biUnion.mp hf
        rw [hpick e he] at hfC
        exact loopSet_subset_edgeSet (hbound e he).2.1 f hfC
      · exact hsubT f hf
    have hch : Ssync.chords ⊆ Ssync.edges := by
      intro e he
      change e ∈ chordsNow ∪ Stail.chords at he
      rcases Finset.mem_union.mp he with he | he
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
        change x.val ∈ now ∪ Stail.edges
        refine Finset.mem_union_left _ ?_
        refine Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩
        rw [hpick x hx]
        exact mem_chordCycle ch x hx
      · exact Finset.mem_union_right _ (hchT he)
    have hpa : Ssync.paths ⊆ Ssync.edges := by
      intro f hf
      change f ∈ pathsNow ∪ Stail.paths at hf
      rcases Finset.mem_union.mp hf with hf | hf
      · obtain ⟨e, he, hfC⟩ := Finset.mem_biUnion.mp hf
        rw [hpickPaths e he] at hfC
        have hf' : f ∈ chordCycle ch e he := (Finset.mem_sdiff.mp hfC).1
        change f ∈ now ∪ Stail.edges
        refine Finset.mem_union_left _ ?_
        refine Finset.mem_biUnion.mpr ⟨e, he, ?_⟩
        rw [hpick e he]
        exact hf'
      · exact Finset.mem_union_right _ (hpaT hf)
    have hcyc : ∀ e ∈ Ssync.chords, ∃ Cyc : Finset (Sym2 V), e ∈ Cyc ∧
        loopSet D Cyc ∧ Cyc.card ≤ k ∧ Cyc ⊆ Ssync.edges ∧
        Cyc \ {e} ⊆ Ssync.paths := by
      intro e he
      change e ∈ chordsNow ∪ Stail.chords at he
      rcases Finset.mem_union.mp he with he | he
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
        have hC := hbound x hx
        refine ⟨chordCycle ch x hx, hC.1, hC.2.1, hC.2.2.2.2, ?_, ?_⟩
        · intro f hf
          change f ∈ now ∪ Stail.edges
          refine Finset.mem_union_left _ ?_
          refine Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩
          rw [hpick x hx]
          exact hf
        · intro f hf
          change f ∈ pathsNow ∪ Stail.paths
          refine Finset.mem_union_left _ ?_
          refine Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩
          rw [hpickPaths x hx]
          exact hf
      · obtain ⟨Cyc, hmem, hloop, hcardC, hCD, hpath⟩ := hcycT e he
        refine ⟨Cyc, hmem, hloop, hcardC, ?_, ?_⟩
        · exact hCD.trans Finset.subset_union_right
        · exact hpath.trans Finset.subset_union_right
    have hpaths : ∀ f ∈ Ssync.paths, ∃ Cyc : Finset (Sym2 V),
        loopSet D Cyc ∧ Cyc.card ≤ k ∧ Cyc ⊆ Ssync.edges ∧ f ∈ Cyc := by
      intro f hf
      change f ∈ pathsNow ∪ Stail.paths at hf
      rcases Finset.mem_union.mp hf with hf | hf
      · obtain ⟨e, he, hfC⟩ := Finset.mem_biUnion.mp hf
        have hC := hbound e he
        rw [hpickPaths e he] at hfC
        have hf' : f ∈ chordCycle ch e he := (Finset.mem_sdiff.mp hfC).1
        refine ⟨chordCycle ch e he, hC.2.1, hC.2.2.2.2, ?_, hf'⟩
        intro g hg
        change g ∈ now ∪ Stail.edges
        refine Finset.mem_union_left _ ?_
        refine Finset.mem_biUnion.mpr ⟨e, he, ?_⟩
        rw [hpick e he]
        exact hg
      · obtain ⟨Cyc, hloop, hcardC, hCD, hmem⟩ := hpathT f hf
        exact ⟨Cyc, hloop, hcardC, hCD.trans Finset.subset_union_right, hmem⟩
    have hbatch : ∀ (W : Type) (emb : Sym2 V → Sym2 W) (P : Finset (Sym2 W)),
        (∀ f ∈ Ssync.paths, emb f ∈ P) →
        ∀ e (he : e ∈ B \ T)
          (hh : (liftGraph B).Adj (ends e.val).1 (ends e.val).2)
          (p : (liftGraph B).Walk (ends e.val).2 (ends e.val).1),
          (Walk.cons hh p).IsCycle →
          (∀ f ∈ p.edges, f ∈ (liftGraph T).edgeSet ∧ w e.val ≤ w f) →
          ∀ f ∈ p.edges, emb f ∈ P := by
      intro W emb P hP e he hh p hcyc hpath f hf
      have heq := chordWalk_eq_of_witness ch ac he ⟨hh, hcyc, hpath⟩
      have hmem : f ∈ (chordWalk ch e he).edges := by
        rw [← heq]
        exact hf
      have hcycMem : f ∈ chordCycle ch e he := by
        apply Finset.mem_insert_of_mem
        exact List.mem_toFinset.mpr hmem
      have hne : f ≠ e.val := by
        intro hfe
        subst hfe
        exact chord_not_mem_walk ch e he hmem
      have hmemPaths : f ∈ pathsNow := by
        refine Finset.mem_biUnion.mpr ⟨e, he, ?_⟩
        rw [hpickPaths e he]
        exact Finset.mem_sdiff.mpr ⟨hcycMem, by simp [hne]⟩
      exact hP f (Finset.mem_union_left _ hmemPaths)
    have hfun : ∀ (W : Type) (emb : Sym2 V → Sym2 W) (P : Finset (Sym2 W)),
        (∀ f ∈ Ssync.paths, emb f ∈ P) →
          Nonempty (TraceCovers emb
            (BoundTrace.batch run cl link core ready tk ac ch pay tail) P) := by
      intro W emb P hP
      have hPtail : ∀ f ∈ Stail.paths, emb f ∈ P :=
      fun f hf => hP f (Finset.mem_union_right _ hf)
      obtain ⟨ctail⟩ := htail.2 W emb P hPtail
      exact ⟨TraceCovers.batch (run := run) (cl := cl) (link := link) (core := core)
        (ready := ready) (tk := tk) (ac := ac) (ch := ch) (payn := pay) (tail := tail)
        P (hbatch W emb P hP) ctail⟩
    exact ⟨Ssync, ⟨hcard, hsub, hch, hpa, hcyc, hpaths⟩, hfun⟩

/-- The synchronized covering selected from a sealed reduction. -/
noncomputable def syncCover {D M : SimpleGraph V}
    (sub : M ≤ D) (mt : Matching M)
    {w : Sym2 V → ℝ} {q : Sym2 V → ℝ → ℝ} {g k : ℕ} {N δ : ℝ}
    {a b γ β : ℕ → ℝ}
    (hn : 1 < N) (hd : 0 < δ) (hs : δ < 1 / 10)
    (rank : graphNullity D < g)
    (data : ∀ n, n < 2 * g →
      0 < β n ∧ β n < 1 ∧ b n = N ^ (β n) ∧ a n ≤ b n ∧
      (∀ f ∈ M.edgeSet, b n < w f) ∧
      (∀ H : D.Subgraph, H.Connected → H.coe.IsAcyclic →
        H.edgeSet.ncard ≤ ⌈2 / β n⌉₊ + 1 →
        ∏ e ∈ edges H, w e ≤ N ^ (1 + δ)) ∧
      ¬ Test (· < ·) D q w (Sync.size g (β n)) (a n) (b n) (N ^ (-(2 * γ n))))
    (hk : ∀ n, n < 2 * g → Sync.size g (β n) ≤ k)
    {U : SimpleGraph V}
    {z : M.ConnectedComponent → V}
    {i j : ℕ} {S : Finset (Live D M)} {L : List (Sym2 V)}
    {P : List (M.ConnectedComponent × Live D M)} {Hset : Finset (Live D M)}
    (hj : j < 2 * g)
    (trace : BoundTrace D M none w a b z (BatchSync D U q w N γ) i S L j P Hset) :
    SyncData V :=
  (exists_sync_edges sub mt hn hd hs rank data hk hj trace).choose

/-- The synchronized edge set selected from a sealed reduction. -/
noncomputable def syncSet {D M : SimpleGraph V}
    (sub : M ≤ D) (mt : Matching M)
    {w : Sym2 V → ℝ} {q : Sym2 V → ℝ → ℝ} {g k : ℕ} {N δ : ℝ}
    {a b γ β : ℕ → ℝ}
    (hn : 1 < N) (hd : 0 < δ) (hs : δ < 1 / 10)
    (rank : graphNullity D < g)
    (data : ∀ n, n < 2 * g →
      0 < β n ∧ β n < 1 ∧ b n = N ^ (β n) ∧ a n ≤ b n ∧
      (∀ f ∈ M.edgeSet, b n < w f) ∧
      (∀ H : D.Subgraph, H.Connected → H.coe.IsAcyclic →
        H.edgeSet.ncard ≤ ⌈2 / β n⌉₊ + 1 →
        ∏ e ∈ edges H, w e ≤ N ^ (1 + δ)) ∧
      ¬ Test (· < ·) D q w (Sync.size g (β n)) (a n) (b n) (N ^ (-(2 * γ n))))
    (hk : ∀ n, n < 2 * g → Sync.size g (β n) ≤ k)
    {U : SimpleGraph V}
    {z : M.ConnectedComponent → V}
    {i j : ℕ} {S : Finset (Live D M)} {L : List (Sym2 V)}
    {P : List (M.ConnectedComponent × Live D M)} {Hset : Finset (Live D M)}
    (hj : j < 2 * g)
    (trace : BoundTrace D M none w a b z (BatchSync D U q w N γ) i S L j P Hset) :
    Finset (Sym2 V) :=
  (syncCover sub mt hn hd hs rank data hk hj trace).edges

lemma syncCover_spec {D M : SimpleGraph V}
    (sub : M ≤ D) (mt : Matching M)
    {w : Sym2 V → ℝ} {q : Sym2 V → ℝ → ℝ} {g k : ℕ} {N δ : ℝ}
    {a b γ β : ℕ → ℝ}
    (hn : 1 < N) (hd : 0 < δ) (hs : δ < 1 / 10)
    (rank : graphNullity D < g)
    (data : ∀ n, n < 2 * g →
      0 < β n ∧ β n < 1 ∧ b n = N ^ (β n) ∧ a n ≤ b n ∧
      (∀ f ∈ M.edgeSet, b n < w f) ∧
      (∀ H : D.Subgraph, H.Connected → H.coe.IsAcyclic →
        H.edgeSet.ncard ≤ ⌈2 / β n⌉₊ + 1 →
        ∏ e ∈ edges H, w e ≤ N ^ (1 + δ)) ∧
      ¬ Test (· < ·) D q w (Sync.size g (β n)) (a n) (b n) (N ^ (-(2 * γ n))))
    (hk : ∀ n, n < 2 * g → Sync.size g (β n) ≤ k)
    {U : SimpleGraph V}
    {z : M.ConnectedComponent → V}
    {i j : ℕ} {S : Finset (Live D M)} {L : List (Sym2 V)}
    {P : List (M.ConnectedComponent × Live D M)} {Hset : Finset (Live D M)}
    (hj : j < 2 * g)
    (trace : BoundTrace D M none w a b z (BatchSync D U q w N γ) i S L j P Hset) :
    SyncCoverSpec D L k (syncCover sub mt hn hd hs rank data hk hj trace) :=
  (exists_sync_edges sub mt hn hd hs rank data hk hj trace).choose_spec.1

lemma syncCover_covers {D M : SimpleGraph V}
    (sub : M ≤ D) (mt : Matching M)
    {w : Sym2 V → ℝ} {q : Sym2 V → ℝ → ℝ} {g k : ℕ} {N δ : ℝ}
    {a b γ β : ℕ → ℝ}
    (hn : 1 < N) (hd : 0 < δ) (hs : δ < 1 / 10)
    (rank : graphNullity D < g)
    (data : ∀ n, n < 2 * g →
      0 < β n ∧ β n < 1 ∧ b n = N ^ (β n) ∧ a n ≤ b n ∧
      (∀ f ∈ M.edgeSet, b n < w f) ∧
      (∀ H : D.Subgraph, H.Connected → H.coe.IsAcyclic →
        H.edgeSet.ncard ≤ ⌈2 / β n⌉₊ + 1 →
        ∏ e ∈ edges H, w e ≤ N ^ (1 + δ)) ∧
      ¬ Test (· < ·) D q w (Sync.size g (β n)) (a n) (b n) (N ^ (-(2 * γ n))))
    (hk : ∀ n, n < 2 * g → Sync.size g (β n) ≤ k)
    {U : SimpleGraph V}
    {z : M.ConnectedComponent → V}
    {i j : ℕ} {S : Finset (Live D M)} {L : List (Sym2 V)}
    {P : List (M.ConnectedComponent × Live D M)} {Hset : Finset (Live D M)}
    (hj : j < 2 * g)
    (trace : BoundTrace D M none w a b z (BatchSync D U q w N γ) i S L j P Hset) :
    ∀ (W : Type) (emb : Sym2 V → Sym2 W) (Pset : Finset (Sym2 W)),
      (∀ f ∈ (syncCover sub mt hn hd hs rank data hk hj trace).paths,
        emb f ∈ Pset) →
        Nonempty (TraceCovers emb trace Pset) :=
  (exists_sync_edges sub mt hn hd hs rank data hk hj trace).choose_spec.2

lemma syncSet_card {D M : SimpleGraph V}
    (sub : M ≤ D) (mt : Matching M)
    {w : Sym2 V → ℝ} {q : Sym2 V → ℝ → ℝ} {g k : ℕ} {N δ : ℝ}
    {a b γ β : ℕ → ℝ}
    (hn : 1 < N) (hd : 0 < δ) (hs : δ < 1 / 10)
    (rank : graphNullity D < g)
    (data : ∀ n, n < 2 * g →
      0 < β n ∧ β n < 1 ∧ b n = N ^ (β n) ∧ a n ≤ b n ∧
      (∀ f ∈ M.edgeSet, b n < w f) ∧
      (∀ H : D.Subgraph, H.Connected → H.coe.IsAcyclic →
        H.edgeSet.ncard ≤ ⌈2 / β n⌉₊ + 1 →
        ∏ e ∈ edges H, w e ≤ N ^ (1 + δ)) ∧
      ¬ Test (· < ·) D q w (Sync.size g (β n)) (a n) (b n) (N ^ (-(2 * γ n))))
    (hk : ∀ n, n < 2 * g → Sync.size g (β n) ≤ k)
    {U : SimpleGraph V}
    {z : M.ConnectedComponent → V}
    {i j : ℕ} {S : Finset (Live D M)} {L : List (Sym2 V)}
    {P : List (M.ConnectedComponent × Live D M)} {Hset : Finset (Live D M)}
    (hj : j < 2 * g)
    (trace : BoundTrace D M none w a b z (BatchSync D U q w N γ) i S L j P Hset) :
    (syncSet sub mt hn hd hs rank data hk hj trace).card ≤ L.length * k :=
  (syncCover_spec sub mt hn hd hs rank data hk hj trace).1

/-- Cycle covering of the same `choose` witness that supplies `syncSet_card`. -/
lemma syncSet_cover {D M : SimpleGraph V}
    (sub : M ≤ D) (mt : Matching M)
    {w : Sym2 V → ℝ} {q : Sym2 V → ℝ → ℝ} {g k : ℕ} {N δ : ℝ}
    {a b γ β : ℕ → ℝ}
    (hn : 1 < N) (hd : 0 < δ) (hs : δ < 1 / 10)
    (rank : graphNullity D < g)
    (data : ∀ n, n < 2 * g →
      0 < β n ∧ β n < 1 ∧ b n = N ^ (β n) ∧ a n ≤ b n ∧
      (∀ f ∈ M.edgeSet, b n < w f) ∧
      (∀ H : D.Subgraph, H.Connected → H.coe.IsAcyclic →
        H.edgeSet.ncard ≤ ⌈2 / β n⌉₊ + 1 →
        ∏ e ∈ edges H, w e ≤ N ^ (1 + δ)) ∧
      ¬ Test (· < ·) D q w (Sync.size g (β n)) (a n) (b n) (N ^ (-(2 * γ n))))
    (hk : ∀ n, n < 2 * g → Sync.size g (β n) ≤ k)
    {U : SimpleGraph V}
    {z : M.ConnectedComponent → V}
    {i j : ℕ} {S : Finset (Live D M)} {L : List (Sym2 V)}
    {P : List (M.ConnectedComponent × Live D M)} {Hset : Finset (Live D M)}
    (hj : j < 2 * g)
    (trace : BoundTrace D M none w a b z (BatchSync D U q w N γ) i S L j P Hset) :
    SyncCoverSpec D L k (syncCover sub mt hn hd hs rank data hk hj trace) :=
  syncCover_spec sub mt hn hd hs rank data hk hj trace

lemma syncSet_subset {D M : SimpleGraph V}
    (sub : M ≤ D) (mt : Matching M)
    {w : Sym2 V → ℝ} {q : Sym2 V → ℝ → ℝ} {g k : ℕ} {N δ : ℝ}
    {a b γ β : ℕ → ℝ}
    (hn : 1 < N) (hd : 0 < δ) (hs : δ < 1 / 10)
    (rank : graphNullity D < g)
    (data : ∀ n, n < 2 * g →
      0 < β n ∧ β n < 1 ∧ b n = N ^ (β n) ∧ a n ≤ b n ∧
      (∀ f ∈ M.edgeSet, b n < w f) ∧
      (∀ H : D.Subgraph, H.Connected → H.coe.IsAcyclic →
        H.edgeSet.ncard ≤ ⌈2 / β n⌉₊ + 1 →
        ∏ e ∈ edges H, w e ≤ N ^ (1 + δ)) ∧
      ¬ Test (· < ·) D q w (Sync.size g (β n)) (a n) (b n) (N ^ (-(2 * γ n))))
    (hk : ∀ n, n < 2 * g → Sync.size g (β n) ≤ k)
    {U : SimpleGraph V}
    {z : M.ConnectedComponent → V}
    {i j : ℕ} {S : Finset (Live D M)} {L : List (Sym2 V)}
    {P : List (M.ConnectedComponent × Live D M)} {Hset : Finset (Live D M)}
    (hj : j < 2 * g)
    (trace : BoundTrace D M none w a b z (BatchSync D U q w N γ) i S L j P Hset) :
    ∀ f ∈ syncSet sub mt hn hd hs rank data hk hj trace, f ∈ D.edgeSet :=
  (syncSet_cover sub mt hn hd hs rank data hk hj trace).2.1

/-- A bounded batch cycle is contained in the union of the chosen cycles. -/
lemma batch_cycle_subset {D M : SimpleGraph V}
    {w : Sym2 V → ℝ} {B T : Finset (Live D M)} (ch : Chords B T w)
    {e : Live D M} (he : e ∈ B \ T) :
    chordCycle ch e he ⊆ (B \ T).biUnion (fun f =>
      if hf : f ∈ B \ T then chordCycle ch f hf else ∅) := by
  intro f hf
  refine Finset.mem_biUnion.mpr ⟨e, he, ?_⟩
  have hpick :
      (if hf : e ∈ B \ T then chordCycle ch e hf else ∅) =
        chordCycle ch e he := by
    rw [dite_eq_left he]
  rw [hpick]
  exact hf

/-- The batch-local cycle union is contained in any later union that includes
the recursive covering. -/
lemma batch_cycle_subset_union {D M : SimpleGraph V}
    {w : Sym2 V → ℝ} {B T : Finset (Live D M)} (ch : Chords B T w)
    {e : Live D M} (he : e ∈ B \ T) (Dtail : Finset (Sym2 V)) :
    chordCycle ch e he ⊆
      ((B \ T).biUnion (fun f =>
        if hf : f ∈ B \ T then chordCycle ch f hf else ∅)) ∪ Dtail :=
  (batch_cycle_subset ch he).trans Finset.subset_union_left

/-- On a connected stamped graph, the number of distinguished edges is at
most the stamped rank. -/
lemma distinguishedCount_le_stampedRank {S : Type} [Fintype S]
    {G : SimpleGraph V} (F : Finset (Sym2 V))
    (X : ConnStampedSubgraph G S) :
    distinguishedCount F X.1 ≤ stampedRank F X.1 := by
  have hv := vertexCount_le_edgeCount_add_one X
  unfold stampedRank
  omega

/-- Distinguished edges of a witnessing graph are strictly fewer than the
rank cutoff. -/
lemma distinguishedCount_lt_of_rank {S : Type} [Fintype S]
    {G : SimpleGraph V} {F : Finset (Sym2 V)} {g : ℕ}
    (X : ConnStampedSubgraph G S) (rank : stampedRank F X.1 < g) :
    distinguishedCount F X.1 < g :=
  (distinguishedCount_le_stampedRank F X).trans_lt rank

/-- Marked edges that lie inside an unstamped graph. -/
def markedInside {G : SimpleGraph V} (H : G.Subgraph)
    (F : Finset (Sym2 V)) : Finset (Sym2 V) :=
  (Set.toFinite H.edgeSet).toFinset ∩ F

lemma markedInside_card_eq {G : SimpleGraph V} {S : Type} [Fintype S]
    (F : Finset (Sym2 V)) (X : StampedSubgraph G S) :
    (markedInside X.sub F).card = distinguishedCount F X := by
  have hset : ((markedInside X.sub F : Finset (Sym2 V)) : Set (Sym2 V)) =
      X.sub.edgeSet ∩ (F : Set (Sym2 V)) := by
    ext e
    simp [markedInside]
  rw [distinguishedCount, ← hset, Set.ncard_coe_finset]

/-- A witnessing stamp of rank `< g` has fewer than `g` marked edges. -/
lemma markedInside_card {S : Type} [Fintype S]
    {G : SimpleGraph V} {F : Finset (Sym2 V)} {g : ℕ}
    (X : ConnStampedSubgraph G S) (rank : stampedRank F X.1 < g) :
    (markedInside X.1.sub F).card < g := by
  rw [markedInside_card_eq]
  exact distinguishedCount_lt_of_rank X rank

/-- Paired edges at a smaller scale `ν'` sit inside the marked set of scale
`ν`, by monotonicity of `N ↦ N^{-1/3+·}` for `N ≥ 1`. -/
lemma paired_subset_marked {Aedge : Type} (Q : Aedge → ℝ) (N ν ν' : ℝ)
    (hN : 1 ≤ N) (hν : ν' ≤ ν) {e : Aedge}
    (hpair : Q e ≤ N ^ (-(1 / 3 : ℝ) + ν')) :
    Q e ≤ N ^ (-(1 / 3 : ℝ) + ν) :=
  hpair.trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))

end
end NewtonI.Physical
