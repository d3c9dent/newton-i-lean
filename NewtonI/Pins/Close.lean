import NewtonI.Pins.Assemble
import NewtonI.Pins.Retained

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

open Trial Cover Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open CoulombR3.Section3 CoulombR3.Section3.Pins
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section2.Sync
open NewtonI.Forest
open SimpleGraph
open scoped Classical Sym2

lemma smallTrees_le {A : Cover.Family} (R : Trial A) {k k' : ℕ} {d : ℝ}
    (hk : k' ≤ k) (h : R.smallTrees k d) : R.smallTrees k' d :=
  fun J hc ha hn => h J hc ha (hn.trans hk)

lemma aCyc_lt_alpha (bg : Background) : aCyc bg < alpha bg := by
  have hα := alpha_pos bg
  have hmax : (1 : ℝ) ≤ max (kCyc bg : ℝ) 1 := le_max_right _ _
  have : aCyc bg ≤ alpha bg / (2 * max (kCyc bg : ℝ) 1) := min_le_right _ _
  have hden : (1 : ℝ) < 2 * max (kCyc bg : ℝ) 1 := by nlinarith
  exact this.trans_lt (div_lt_self hα hden)

lemma kCyc_eq_size (bg : Background) (err : ℝ) (herr : 0 < err) :
    Sync.size (ranks bg err herr).g (bCyc bg) = kCyc bg := by
  simp [kCyc, ranks_g bg err herr]

/-- Fused matching of a witnessing graph, using the current local scale. -/
def fuseMatching {A : Cover.Family} (R : Trial A)
    (H : (Complete A.n).Subgraph) : SimpleGraph H.verts where
  Adj u v := u ≠ v ∧ s(u.val, v.val) ∈ H.edgeSet ∧
    R.G.fuse R.L (R.label s(u.val, v.val))
  symm := ⟨fun u v h =>
    ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2.1,
      by simpa [Sym2.eq_swap] using h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma fuseMatching_le {A : Cover.Family} (R : Trial A)
    (H : (Complete A.n).Subgraph) : fuseMatching R H ≤ H.coe := by
  intro u v h
  exact h.2.1

lemma fuseMatching_fuse {A : Cover.Family} (R : Trial A)
    (H : (Complete A.n).Subgraph) {u v : H.verts}
    (h : (fuseMatching R H).Adj u v) :
    R.G.fuse R.L (R.label s(u.val, v.val)) :=
  h.2.2

lemma edge_nondiag {n : ℕ} {e : PairId n}
    (he : e ∈ (Complete n).edgeSet) : ¬ e.IsDiag := by
  change e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet at he
  rwa [SimpleGraph.edgeSet_top] at he

lemma fuse_mem_marked {A : Cover.Family} (R : Trial A) {ν : ℝ}
    (hL : R.L.nu = ν) {e : PairId A.n}
    (he : e ∈ (Complete A.n).edgeSet)
    (hf : R.G.fuse R.L (R.label e)) :
    e ∈ R.marked ν := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, edge_nondiag he, ?_⟩
  have hf' : R.G.Q (R.label e) ≤ R.N ^ (-(1 / 3 : ℝ) + R.L.nu) := hf
  rwa [hL] at hf'

lemma fuse_mem_markedInside {A : Cover.Family} (R : Trial A) {ν : ℝ}
    (hL : R.L.nu = ν) (H : (Complete A.n).Subgraph) {e : PairId A.n}
    (he : e ∈ H.edgeSet) (hf : R.G.fuse R.L (R.label e)) :
    e ∈ markedInside H (R.marked ν) := by
  simp only [markedInside, Finset.mem_inter, Set.Finite.mem_toFinset]
  exact ⟨he, fuse_mem_marked R hL (H.edgeSet_subset he) hf⟩

lemma paired_edge_marked {A : Cover.Family} (R : Trial A) {ν ν' : ℝ}
    (hN : 1 ≤ R.N) (hν : ν' ≤ ν) {e : PairId A.n}
    (he : e ∈ (Complete A.n).edgeSet)
    (hp : R.G.Q (R.label e) ≤ R.N ^ (-(1 / 3 : ℝ) + ν')) :
    e ∈ R.marked ν := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, edge_nondiag he, ?_⟩
  exact paired_subset_marked (fun f : PairId A.n => R.G.Q (R.label f))
    R.N ν ν' hN hν hp

/-- If no value `Q_e` of the graph lies in the half-open gap
`(N^{-1/3+ν'}, N^{-1/3+ν}]`, then fusing the fixed local scale `ν` is the
same as pairing at the lower scale `ν'`.  This is the set-theoretic part
of the adjacent-scale choice in the paper; the choice of the pair itself
and of the intervening cycle list is separate. -/
lemma fuse_iff_paired_of_gap {A : Cover.Family} (R : Trial A) {ν ν' : ℝ}
    (hν : R.L.nu = ν) (hν' : ν' ≤ ν)
    (hgap : ∀ e : PairId A.n,
      ¬ (R.N ^ (-(1 / 3 : ℝ) + ν') < R.G.Q (R.label e) ∧
        R.G.Q (R.label e) ≤ R.N ^ (-(1 / 3 : ℝ) + ν)))
    (e : PairId A.n) :
    R.G.fuse R.L (R.label e) ↔
      R.G.Q (R.label e) ≤ R.N ^ (-(1 / 3 : ℝ) + ν') := by
  constructor
  · intro hf
    have hle : R.G.Q (R.label e) ≤ R.N ^ (-(1 / 3 : ℝ) + ν) := by
      simpa [Local.Edges.fuse, hν] using hf
    by_contra hnot
    exact hgap e ⟨lt_of_not_ge hnot, hle⟩
  · intro hp
    have hle : R.G.Q (R.label e) ≤ R.N ^ (-(1 / 3 : ℝ) + ν) :=
      hp.trans (Real.rpow_le_rpow_of_exponent_le R.one (by linarith))
    simpa [Local.Edges.fuse, hν] using hle

lemma exists_witness_stamp {A : Cover.Family} {P : Chart A → Prop}
    {H : (Complete A.n).Subgraph} (hH : H ∈ underlying P) :
    ∃ X : Chart A, P X ∧ X.1.sub = H :=
  (underlying_iff P H).mp hH

/-- A chart witnessing membership of `H` in the underlying set of a
predicate.  This is the chart used by every later reduction of `H`. -/
noncomputable def chartOf {A : Cover.Family} {P : Chart A → Prop}
    {H : (Complete A.n).Subgraph} (hH : H ∈ underlying P) : Chart A :=
  (exists_witness_stamp hH).choose

lemma chartOf_spec {A : Cover.Family} {P : Chart A → Prop}
    {H : (Complete A.n).Subgraph} (hH : H ∈ underlying P) :
    P (chartOf hH) ∧ (chartOf hH).1.sub = H :=
  (exists_witness_stamp hH).choose_spec

lemma witness_rank {A : Cover.Family} (R : Trial A) (P : Ranks)
    {c B α ε : ℝ} {D : (Complete A.n).Subgraph} {s : ℕ → ℝ}
    {X : Chart A}
    (hX : Witness P.K P.g P.r R.N P.δ α ε c B (R.marked P.ν) R.eventW
      (R.paperWeight P c B) D s X) :
    stampedRank (R.marked P.ν) X.1 < P.g :=
  hX.2.1

lemma witness_seed_le {A : Cover.Family} (R : Trial A) (P : Ranks)
    {c B α ε : ℝ} {D : (Complete A.n).Subgraph} {s : ℕ → ℝ}
    {X : Chart A}
    (hX : Witness P.K P.g P.r R.N P.δ α ε c B (R.marked P.ν) R.eventW
      (R.paperWeight P c B) D s X) :
    D ≤ X.1.sub :=
  hX.1

lemma seed_mem_witness {A : Cover.Family} (R : Trial A) (P : Ranks)
    {c B α ε : ℝ} {Dseed : (Complete A.n).Subgraph} {s : ℕ → ℝ}
    {H : (Complete A.n).Subgraph} {h : PairId A.n}
    (hH : H ∈ underlying
      (Witness P.K P.g P.r R.N P.δ α ε c B (R.marked P.ν) R.eventW
        (R.paperWeight P c B) Dseed s))
    (hh : h ∈ Dseed.edgeSet) : h ∈ H.edgeSet := by
  obtain ⟨X, hX, rfl⟩ := exists_witness_stamp hH
  exact SimpleGraph.Subgraph.edgeSet_mono (witness_seed_le R P hX) hh

lemma reduce_scale_inputs (bg : Background) {err : ℝ} (herr : 0 < err)
    {A : Cover.Family} (R : Trial A) (hq : R.q = qChoice bg err herr)
    (hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg))
    (htree : R.smallTrees (kCyc bg) (dTree bg err)) :
    (∀ i, i < 2 * (ranks bg err herr).g →
      0 < aCyc bg ∧ aCyc bg < alpha bg ∧ bCyc bg ≤ bCyc bg ∧
        0 < bCyc bg ∧ bCyc bg < R.L.lam / 10 ∧
        Sync.size (ranks bg err herr).g (bCyc bg) ≤ kCyc bg) ∧
    (∀ J : (Complete A.n).Subgraph, J.Connected → J.coe.IsAcyclic →
      J.edgeSet.ncard ≤ kCyc bg →
      ∏ e ∈ edges J, R.eventW e ≤ R.N ^ (1 + dTree bg err)) ∧
    (∀ i, i < 2 * (ranks bg err herr).g →
      ¬ Test (· < ·) ⊤ R.eventQ R.eventW
        (Sync.size (ranks bg err herr).g (bCyc bg))
        (R.N ^ (-aCyc bg)) (R.N ^ bCyc bg) (R.N ^ (-(2 * aCyc bg)))) := by
  have hL : R.L.lam = lam bg := by
    simp [Trial.L, hq, qChoice, settings, testParams]
  have hsize := kCyc_eq_size bg err herr
  refine ⟨?_, ?_, ?_⟩
  · intro i _
    refine ⟨aCyc_pos bg, aCyc_lt_alpha bg, le_rfl, bCyc_pos bg, ?_, ?_⟩
    · rw [hL]; exact bCyc_lt bg
    · simp [hsize]
  · intro J hc ha hn
    exact htree J hc ha hn
  · intro i _
    simpa [Trial.cycleSafe, hsize] using hsafe

lemma witness_reduce (bg : Background) {err : ℝ} (herr : 0 < err)
    {A : Cover.Family} (R : Trial A) (s : R.Stopped)
    (hq : R.q = qChoice bg err herr)
    (hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg))
    (htree : R.smallTrees (kCyc bg) (dTree bg err))
    {c B : ℝ} {Dseed : (Complete A.n).Subgraph} {st : ℕ → ℝ}
    (X : Chart A)
    (hX : Witness (ranks bg err herr).K (ranks bg err herr).g
      (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
      (eps bg err) c B (R.marked (ranks bg err herr).ν) R.eventW
      (R.paperWeight (ranks bg err herr) c B) Dseed st X) :
    let M := fuseMatching R X.1.sub
    Matching M ∧
      ∃ L : List (Sym2 X.1.sub.verts), L.Nodup ∧
        L.length < 2 * (ranks bg err herr).g ∧
        M ≤ X.1.sub.coe.deleteEdges {e | e ∈ L} ∧
        (X.1.sub.coe.deleteEdges {e | e ∈ L}).IsAcyclic ∧
        (restoreBridges X.1.sub.coe L).IsTree ∧
        ∃ z, Assignment (X.1.sub.coe.deleteEdges {e | e ∈ L}) z ∧
          Sealed X.1.sub.coe M (R.eventW ∘ embedEdge X.1.sub)
            (R.eventQ ∘ embedEdge X.1.sub) R.N
            (fun _ => R.N ^ (-aCyc bg)) (fun _ => R.N ^ bCyc bg)
            (fun _ => aCyc bg) 0 L z := by
  obtain ⟨sc, tree, safe⟩ := reduce_scale_inputs bg herr R hq hsafe htree
  have hred := proposition_reduce R s X (R.marked (ranks bg err herr).ν)
    (witness_rank R (ranks bg err herr) hX) (fuseMatching R X.1.sub)
    (fuseMatching_le R X.1.sub) (fun u v h => fuseMatching_fuse R X.1.sub h)
    (dTree_pos bg herr) (dTree_lt_tenth bg herr) (alpha_pos bg)
    (fun _ => aCyc bg) (fun _ => bCyc bg) sc tree safe
  exact ⟨hred.1, hred.2.1⟩

/-- Full reduction data of a witnessing chart, including the bound trace.
Keeping the trace as an explicit field prevents a later `choose` from
forgetting which forest paths the reduction actually produced. -/
structure Reduction {A : Cover.Family} (R : Trial A) (bg : Background) {err : ℝ}
    (herr : 0 < err) (c B : ℝ) (Dseed : (Complete A.n).Subgraph) (st : ℕ → ℝ)
    (X : Chart A) where
  hX : Witness (ranks bg err herr).K (ranks bg err herr).g
    (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
    (eps bg err) c B (R.marked (ranks bg err herr).ν) R.eventW
    (R.paperWeight (ranks bg err herr) c B) Dseed st X
  mt : Matching (fuseMatching R X.1.sub)
  L : List (Sym2 X.1.sub.verts)
  hnodup : L.Nodup
  hlen : L.length < 2 * (ranks bg err herr).g
  z : X.1.sub.verts → X.1.sub.verts
  S0 : Finset (Live X.1.sub.coe (fuseMatching R X.1.sub))
  Q0 : List ((fuseMatching R X.1.sub).ConnectedComponent ×
    Live X.1.sub.coe (fuseMatching R X.1.sub))
  W0 : List ((fuseMatching R X.1.sub).ConnectedComponent ×
    Live X.1.sub.coe (fuseMatching R X.1.sub))
  Hset : Finset (Live X.1.sub.coe (fuseMatching R X.1.sub))
  j : ℕ
  hj : j ≤ L.length
  trace : BoundTrace X.1.sub.coe (fuseMatching R X.1.sub) none
    (R.eventW ∘ embedEdge X.1.sub)
    (fun _ => R.N ^ (-aCyc bg)) (fun _ => R.N ^ bCyc bg)
    (fun v => z (pick v))
    (BatchSync X.1.sub.coe (X.1.sub.coe.deleteEdges {e | e ∈ L})
      (R.eventQ ∘ embedEdge X.1.sub) (R.eventW ∘ embedEdge X.1.sub)
      R.N (fun _ => aCyc bg))
    0 S0 L j W0 Hset

lemma exists_reduction {A : Cover.Family} (R : Trial A) (bg : Background)
    {err : ℝ} (herr : 0 < err) (c B : ℝ)
    (Dseed : (Complete A.n).Subgraph) (st : ℕ → ℝ)
    {H : (Complete A.n).Subgraph}
    (hs : R.Stopped) (hq : R.q = qChoice bg err herr)
    (hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg))
    (htree : R.smallTrees (kCyc bg) (dTree bg err))
    (hH : H ∈ underlying
      (Witness (ranks bg err herr).K (ranks bg err herr).g
        (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
        (eps bg err) c B (R.marked (ranks bg err herr).ν) R.eventW
        (R.paperWeight (ranks bg err herr) c B) Dseed st)) :
    Nonempty (Reduction R bg herr c B Dseed st (chartOf hH)) := by
  let X := chartOf hH
  have hX : Witness (ranks bg err herr).K (ranks bg err herr).g
      (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
      (eps bg err) c B (R.marked (ranks bg err herr).ν) R.eventW
      (R.paperWeight (ranks bg err herr) c B) Dseed st X :=
    (chartOf_spec hH).1
  obtain ⟨mt, L, hnodup, hlen, _, _, _, z, _, hsealed⟩ :=
    witness_reduce bg herr R hs hq hsafe htree X hX
  obtain ⟨S0, Q0, W0, Hset, j, hj, _, htrace, _⟩ := hsealed
  have hj' : j ≤ L.length := by simpa using hj
  let r : Reduction R bg herr c B Dseed st (chartOf hH) :=
    { hX := hX, mt := mt, L := L, hnodup := hnodup, hlen := hlen,
      z := z, S0 := S0, Q0 := Q0, W0 := W0, Hset := Hset, j := j,
      hj := hj', trace := htrace }
  exact ⟨r⟩

noncomputable def reductionOf {A : Cover.Family} (R : Trial A) (bg : Background)
    {err : ℝ} (herr : 0 < err) (c B : ℝ)
    (Dseed : (Complete A.n).Subgraph) (st : ℕ → ℝ)
    {H : (Complete A.n).Subgraph}
    (hs : R.Stopped) (hq : R.q = qChoice bg err herr)
    (hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg))
    (htree : R.smallTrees (kCyc bg) (dTree bg err))
    (hH : H ∈ underlying
      (Witness (ranks bg err herr).K (ranks bg err herr).g
        (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
        (eps bg err) c B (R.marked (ranks bg err herr).ν) R.eventW
        (R.paperWeight (ranks bg err herr) c B) Dseed st)) :
    Reduction R bg herr c B Dseed st (chartOf hH) :=
  Classical.choice (exists_reduction R bg herr c B Dseed st hs hq hsafe htree hH)

/-- A synchronized covering of a witnessing graph together with the
reduction trace that produced it.  The `hcovers` field is the formal
statement that every edge on an unsynchronized forest path of that trace
lies in `S.paths`. -/
structure SyncCertificate {A : Cover.Family} (R : Trial A) (bg : Background)
    {err : ℝ} (herr : 0 < err) (c B : ℝ)
    (Dseed : (Complete A.n).Subgraph) (st : ℕ → ℝ)
    (H : (Complete A.n).Subgraph) where
  X : Chart A
  red : Reduction R bg herr c B Dseed st X
  hsub : X.1.sub = H
  S : SyncData (Fin A.n)
  hcard : S.edges.card ≤ (2 * (Gcut bg)) * kCyc bg
  hsub_edges : ∀ e ∈ S.edges, e ∈ H.edgeSet
  hpaths_sub : S.paths ⊆ S.edges
  hpath_loops : ∀ f ∈ S.paths, ∃ C : Finset (PairId A.n),
    loopSet (Complete A.n) C ∧ C.card ≤ kCyc bg ∧ f ∈ C
  hcovers : Nonempty (TraceCovers (embedEdge X.1.sub) red.trace S.paths)

lemma local_sync_data (bg : Background) {err : ℝ} (herr : 0 < err)
    {A : Cover.Family} (R : Trial A) (hs : R.Stopped)
    (hq : R.q = qChoice bg err herr)
    (hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg))
    (htree : R.smallTrees (kCyc bg) (dTree bg err))
    (X : Chart A)
    (rank : stampedRank (R.marked (ranks bg err herr).ν) X.1 <
      (ranks bg err herr).g) :
    let M := fuseMatching R X.1.sub
    let G := X.1.sub.coe
    let W := R.eventW ∘ embedEdge X.1.sub
    let Q := R.eventQ ∘ embedEdge X.1.sub
    graphNullity G < (ranks bg err herr).g ∧
      (∀ n, n < 2 * (ranks bg err herr).g →
        0 < bCyc bg ∧ bCyc bg < 1 ∧
          (fun _ : ℕ => R.N ^ bCyc bg) n = R.N ^ bCyc bg ∧
          R.N ^ (-aCyc bg) ≤ R.N ^ bCyc bg ∧
          (∀ f ∈ M.edgeSet, R.N ^ bCyc bg < W f) ∧
          (∀ H : G.Subgraph, H.Connected → H.coe.IsAcyclic →
            H.edgeSet.ncard ≤ ⌈2 / bCyc bg⌉₊ + 1 →
            ∏ e ∈ edges H, W e ≤ R.N ^ (1 + dTree bg err)) ∧
          ¬ Test (· < ·) G Q W
            (Sync.size (ranks bg err herr).g (bCyc bg))
            (R.N ^ (-aCyc bg)) (R.N ^ bCyc bg)
            (R.N ^ (-(2 * aCyc bg)))) := by
  intro M G W Q
  have c : G.Connected := (show X.1.sub.Connected from X.2).coe
  have rk : graphNullity G < (ranks bg err herr).g := by
    apply lt_of_le_of_lt _ rank
    unfold graphNullity
    rw [card_connectedComponent_eq_one_iff.mpr c]
    unfold G stampedRank edgeCount vertexCount
    rw [coe_edgeSet_ncard, Nat.card_coe_set_eq]
    omega
  obtain ⟨_, tree, safe⟩ := reduce_scale_inputs bg herr R hq hsafe htree
  have hL : R.L.lam = lam bg := by
    simp [Trial.L, hq, qChoice, settings, testParams]
  have l := R.L.hlam_lt
  norm_num at l
  have upper : bCyc bg < 1 ∧ bCyc bg ≤ 2 * R.L.lam := by
    have t := bCyc_lt bg
    rw [← hL] at t
    constructor <;> linarith [R.L.hlam_pos]
  have hkceil : ⌈2 / bCyc bg⌉₊ + 1 ≤ kCyc bg := by
    have bp := bCyc_pos bg
    have t : (1 : ℝ) ≤ (((ranks bg err herr).g : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (ranks bg err herr).g]
    have z : 2 / bCyc bg + 8 ≤
        10 ^ 4 * (((ranks bg err herr).g : ℝ) + 1) ^ 2 / bCyc bg := by
      apply (le_div_iff₀ bp).mpr
      rw [add_mul, div_mul_cancel₀ _ bp.ne']
      linarith
    have r := z.trans (Nat.le_ceil _)
    have v : (⌈2 / bCyc bg⌉₊ : ℝ) + 1 ≤
        (Sync.size (ranks bg err herr).g (bCyc bg) : ℝ) :=
      le_trans (by
        linarith [Nat.ceil_lt_add_one
          (show (0 : ℝ) ≤ 2 / bCyc bg by positivity)]) r
    have : ⌈2 / bCyc bg⌉₊ + 1 ≤
        Sync.size (ranks bg err herr).g (bCyc bg) := by
      exact_mod_cast v
    simpa [kCyc_eq_size bg err herr] using this
  have heavy : ∀ f ∈ M.edgeSet, R.N ^ (2 * R.L.lam) < W f := by
    intro f hf
    induction f using Sym2.inductionOn with
    | _ u v =>
      have hadj : M.Adj u v := hf
      have hfu := fuseMatching_fuse R X.1.sub hadj
      have hw : R.N ^ (1 / 3 - 5 * R.L.nu) ≤ W s(u, v) :=
        ((R.proposition_local hs).fusion _ hfu).2.1
      have hlam := R.L.hlam_lt
      norm_num at hlam
      exact (Real.rpow_lt_rpow_of_exponent_lt R.G.N_one
        (by linarith [R.L.hnu_lt] : 2 * R.L.lam < 1 / 3 - 5 * R.L.nu)).trans_le hw
  refine ⟨rk, ?_⟩
  intro n _
  have hab : R.N ^ (-aCyc bg) ≤ R.N ^ bCyc bg :=
    Real.rpow_le_rpow_of_exponent_le R.one (by
      have := aCyc_pos bg
      have := bCyc_pos bg
      linarith)
  have hheavy : ∀ f ∈ M.edgeSet, R.N ^ bCyc bg < W f := by
    intro f hf
    exact lt_of_le_of_lt
      (Real.rpow_le_rpow_of_exponent_le R.one upper.2) (heavy f hf)
  have hscale : ScaleData G W Q (ranks bg err herr).g R.N (dTree bg err)
      (bCyc bg) (R.N ^ (-aCyc bg)) (R.N ^ bCyc bg)
      (R.N ^ (-(2 * aCyc bg))) := by
    apply pull_scale (G := Complete A.n) (w := R.eventW) (q := R.eventQ) _ X.1.sub
    refine ⟨fun J co ac sz => tree J co ac (sz.trans hkceil), ?_⟩
    rintro ⟨C, hl, nC, z, t⟩
    apply safe n (by omega)
    refine ⟨C, loop_mono le_top hl, nC, z, ?_⟩
    rcases t with u | ⟨J, hcJ, mJ, rJ, jJ, fJ⟩
    · exact .inl u
    · exact .inr ⟨asSub le_top J, ⟨hcJ.coe⟩, mJ, rJ, jJ, fJ⟩
  refine ⟨bCyc_pos bg, upper.1, rfl, hab, hheavy, hscale.1, ?_⟩
  simpa [kCyc_eq_size bg err herr] using hscale.2

/-- Unsynced forest-path edges that the paper measures in the interquartile
window: nonisolated edges of weak type on an unsync path. -/
def unsyncIQ {A : Cover.Family} (R : Trial A) (paths : Finset (PairId A.n))
    (e : PairId A.n) : Prop :=
  e ∈ paths ∧ ¬ R.G.isolated R.L (R.label e) ∧
    R.G.star (R.label e) ≤ R.N ^ (-R.L.a / 2)

def mapLocal {A : Cover.Family} (H : (Complete A.n).Subgraph)
    (S : Finset (Sym2 H.verts)) : Finset (PairId A.n) :=
  S.image (embedEdge H)

lemma mapLocal_card {A : Cover.Family} (H : (Complete A.n).Subgraph)
    (S : Finset (Sym2 H.verts)) : (mapLocal H S).card ≤ S.card :=
  Finset.card_image_le

lemma embed_mem_edgeSet {A : Cover.Family} {H : (Complete A.n).Subgraph}
    {e : Sym2 H.verts} (he : e ∈ H.coe.edgeSet) :
    embedEdge H e ∈ H.edgeSet := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    exact he

lemma mapLocal_subset {A : Cover.Family} {H : (Complete A.n).Subgraph}
    {S : Finset (Sym2 H.verts)}
    (hS : ∀ f ∈ S, f ∈ H.coe.edgeSet) :
    ∀ e ∈ mapLocal H S, e ∈ H.edgeSet := by
  intro e he
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
  exact embed_mem_edgeSet (hS f hf)

lemma exists_sync_of_witness (bg : Background) {err : ℝ} (herr : 0 < err)
    {A : Cover.Family} (R : Trial A) (hs : R.Stopped)
    (hq : R.q = qChoice bg err herr)
    (hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg))
    (htree : R.smallTrees (kCyc bg) (dTree bg err))
    {c B : ℝ} {Dseed : (Complete A.n).Subgraph} {st : ℕ → ℝ}
    {H : (Complete A.n).Subgraph}
    (hH : H ∈ underlying
      (Witness (ranks bg err herr).K (ranks bg err herr).g
        (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
        (eps bg err) c B (R.marked (ranks bg err herr).ν) R.eventW
        (R.paperWeight (ranks bg err herr) c B) Dseed st)) :
    Nonempty (SyncCertificate R bg herr c B Dseed st H) := by
  let X := chartOf hH
  let red : Reduction R bg herr c B Dseed st X :=
    reductionOf R bg herr c B Dseed st hs hq hsafe htree hH
  have hX : Witness (ranks bg err herr).K (ranks bg err herr).g
      (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
      (eps bg err) c B (R.marked (ranks bg err herr).ν) R.eventW
      (R.paperWeight (ranks bg err herr) c B) Dseed st X := red.hX
  have hXH : X.1.sub = H := (chartOf_spec hH).2
  have hlen : red.L.length < 2 * (ranks bg err herr).g := red.hlen
  have hj' : red.j < 2 * (ranks bg err herr).g :=
    lt_of_le_of_lt red.hj (by omega)
  obtain ⟨rk, data⟩ :=
    local_sync_data bg herr R hs hq hsafe htree X
      (witness_rank R (ranks bg err herr) hX)
  let cov := syncCover (fuseMatching_le R X.1.sub) red.mt R.G.N_one
    (dTree_pos bg herr) (dTree_lt_tenth bg herr) rk data
    (fun n _ => le_of_eq (kCyc_eq_size bg err herr)) hj' red.trace
  have hspec := syncCover_spec (fuseMatching_le R X.1.sub) red.mt R.G.N_one
    (dTree_pos bg herr) (dTree_lt_tenth bg herr) rk data
    (fun n _ => le_of_eq (kCyc_eq_size bg err herr)) hj' red.trace
  have hcovers := syncCover_covers (fuseMatching_le R X.1.sub) red.mt R.G.N_one
    (dTree_pos bg herr) (dTree_lt_tenth bg herr) rk data
    (fun n _ => le_of_eq (kCyc_eq_size bg err herr)) hj' red.trace
  let S : SyncData (Fin A.n) :=
    ⟨mapLocal X.1.sub cov.edges, mapLocal X.1.sub cov.chords,
      mapLocal X.1.sub cov.paths⟩
  have hcard : S.edges.card ≤ (2 * (Gcut bg)) * kCyc bg := by
    have hcard' : cov.edges.card ≤ red.L.length * kCyc bg := hspec.1
    have hlen' : red.L.length ≤ 2 * (Gcut bg) := by
      have hg : (ranks bg err herr).g = (Gcut bg) := ranks_g bg err herr
      omega
    exact (mapLocal_card _ _).trans (hcard'.trans (Nat.mul_le_mul_right _ hlen'))
  have hsubEdges : ∀ e ∈ S.edges, e ∈ H.edgeSet := by
    intro e he
    have h := mapLocal_subset hspec.2.1 e he
    rwa [hXH] at h
  have hpathsSub : S.paths ⊆ S.edges := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image.mpr ⟨f, hspec.2.2.2.1 hf, rfl⟩
  have hpathLoops : ∀ f ∈ S.paths, ∃ C : Finset (PairId A.n),
      loopSet (Complete A.n) C ∧ C.card ≤ kCyc bg ∧ f ∈ C := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨C, hloop, hcardC, _, hmem⟩ := hspec.2.2.2.2.2 g hg
    refine ⟨C.image (embedEdge X.1.sub), ?_, ?_, ?_⟩
    · convert loop_embed hloop
    · exact (Finset.card_image_le).trans hcardC
    · exact Finset.mem_image.mpr ⟨g, hmem, rfl⟩
  have hmem : ∀ f ∈ cov.paths, embedEdge X.1.sub f ∈ S.paths := by
    intro f hf
    exact Finset.mem_image.mpr ⟨f, hf, rfl⟩
  have hcert : Nonempty (TraceCovers (embedEdge X.1.sub) red.trace S.paths) :=
    hcovers (Fin A.n) (embedEdge X.1.sub) S.paths hmem
  let cert : SyncCertificate R bg herr c B Dseed st H :=
    { X := X, red := red, hsub := hXH, S := S, hcard := hcard,
      hsub_edges := hsubEdges, hpaths_sub := hpathsSub,
      hpath_loops := hpathLoops, hcovers := hcert }
  exact ⟨cert⟩

/-- The chosen synchronization package of a witnessing graph.  Its `red`
field is the actual reduction trace and its `hcovers` field records the
forest-path coverage of that trace. -/
noncomputable def syncPackageOf {A : Cover.Family} (R : Trial A)
    (bg : Background) {err : ℝ} (herr : 0 < err)
    (hs : R.Stopped) (hq : R.q = qChoice bg err herr)
    (hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg))
    (htree : R.smallTrees (kCyc bg) (dTree bg err))
    (c B : ℝ) (Dseed : (Complete A.n).Subgraph) (st : ℕ → ℝ)
    {H : (Complete A.n).Subgraph}
    (hH : H ∈ underlying
      (Witness (ranks bg err herr).K (ranks bg err herr).g
        (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
        (eps bg err) c B (R.marked (ranks bg err herr).ν) R.eventW
        (R.paperWeight (ranks bg err herr) c B) Dseed st)) :
    SyncCertificate R bg herr c B Dseed st H :=
  Classical.choice (exists_sync_of_witness bg herr R hs hq hsafe htree hH)

/-- Synchronized covering of a witnessing graph, mapped to ambient pairs.
Non-witnessing graphs receive the empty record. -/
noncomputable def syncOf {A : Cover.Family} (R : Trial A)
    (bg : Background) {err : ℝ} (herr : 0 < err)
    (hs : R.Stopped) (hq : R.q = qChoice bg err herr)
    (hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg))
    (htree : R.smallTrees (kCyc bg) (dTree bg err))
    (c B : ℝ) (Dseed : (Complete A.n).Subgraph) (st : ℕ → ℝ)
    (H : (Complete A.n).Subgraph) : SyncData (Fin A.n) :=
  if hH : H ∈ underlying
      (Witness (ranks bg err herr).K (ranks bg err herr).g
        (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
        (eps bg err) c B (R.marked (ranks bg err herr).ν) R.eventW
        (R.paperWeight (ranks bg err herr) c B) Dseed st) then
    (syncPackageOf R bg herr hs hq hsafe htree c B Dseed st hH).S
  else ⟨∅, ∅, ∅⟩

lemma syncOf_spec {A : Cover.Family} (R : Trial A)
    (bg : Background) {err : ℝ} (herr : 0 < err)
    (hs : R.Stopped) (hq : R.q = qChoice bg err herr)
    (hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg))
    (htree : R.smallTrees (kCyc bg) (dTree bg err))
    (c B : ℝ) {Dseed : (Complete A.n).Subgraph} {st : ℕ → ℝ}
    {H : (Complete A.n).Subgraph}
    (hH : H ∈ underlying
      (Witness (ranks bg err herr).K (ranks bg err herr).g
        (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
        (eps bg err) c B (R.marked (ranks bg err herr).ν) R.eventW
        (R.paperWeight (ranks bg err herr) c B) Dseed st)) :
    let S := syncOf R bg herr hs hq hsafe htree c B Dseed st H
    S.edges.card ≤ (2 * (Gcut bg)) * kCyc bg ∧
      (∀ e ∈ S.edges, e ∈ H.edgeSet) ∧
      S.paths ⊆ S.edges ∧
      (∀ f ∈ S.paths, ∃ C : Finset (PairId A.n),
        loopSet (Complete A.n) C ∧ C.card ≤ kCyc bg ∧ f ∈ C) ∧
      Nonempty (TraceCovers
        (embedEdge (syncPackageOf R bg herr hs hq hsafe htree c B Dseed st hH).X.1.sub)
        (syncPackageOf R bg herr hs hq hsafe htree c B Dseed st hH).red.trace
        S.paths) := by
  let p := syncPackageOf R bg herr hs hq hsafe htree c B Dseed st hH
  have hS : syncOf R bg herr hs hq hsafe htree c B Dseed st H = p.S := by
    simp [syncOf, p, dite_eq_left hH]
  simp only [hS, p]
  exact ⟨p.hcard, p.hsub_edges, p.hpaths_sub, p.hpath_loops, p.hcovers⟩

/-- The forest-path coverage certificate carried by the chosen package.
This is the named form of the last conjunct of `syncOf_spec`: every edge on
an unsynchronized forest path of the actual reduction trace lies in
`(syncOf ...).paths`. -/
theorem syncOf_covers {A : Cover.Family} (R : Trial A)
    (bg : Background) {err : ℝ} (herr : 0 < err)
    (hs : R.Stopped) (hq : R.q = qChoice bg err herr)
    (hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg))
    (htree : R.smallTrees (kCyc bg) (dTree bg err))
    (c B : ℝ) {Dseed : (Complete A.n).Subgraph} {st : ℕ → ℝ}
    {H : (Complete A.n).Subgraph}
    (hH : H ∈ underlying
      (Witness (ranks bg err herr).K (ranks bg err herr).g
        (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
        (eps bg err) c B (R.marked (ranks bg err herr).ν) R.eventW
        (R.paperWeight (ranks bg err herr) c B) Dseed st)) :
    Nonempty (TraceCovers
      (embedEdge (syncPackageOf R bg herr hs hq hsafe htree c B Dseed st hH).X.1.sub)
      (syncPackageOf R bg herr hs hq hsafe htree c B Dseed st hH).red.trace
      (syncOf R bg herr hs hq hsafe htree c B Dseed st H).paths) :=
  (syncOf_spec R bg herr hs hq hsafe htree c B (Dseed := Dseed) (st := st) hH).2.2.2.2

lemma markedInside_card_witness {A : Cover.Family} (R : Trial A)
    (bg : Background) {err : ℝ} (herr : 0 < err)
    {c B : ℝ} {Dseed : (Complete A.n).Subgraph} {st : ℕ → ℝ}
    {H : (Complete A.n).Subgraph}
    (hH : H ∈ underlying
      (Witness (ranks bg err herr).K (ranks bg err herr).g
        (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
        (eps bg err) c B (R.marked (ranks bg err herr).ν) R.eventW
        (R.paperWeight (ranks bg err herr) c B) Dseed st)) :
    (markedInside H (R.marked (ranks bg err herr).ν)).card < (Gcut bg) := by
  obtain ⟨X, hX, rfl⟩ := exists_witness_stamp hH
  have := markedInside_card X (witness_rank R (ranks bg err herr) hX)
  simpa [ranks_g bg err herr] using this

/-- Arbitrary-move set of a witnessing graph: prescribed edges, marked edges,
synchronized cycles, and an optional newtime seed. Non-witnessing graphs
receive the empty set. -/
noncomputable def moveOf {A : Cover.Family} (R : Trial A)
    (bg : Background) {err : ℝ} (herr : 0 < err) {Mp : ℕ}
    (hs : R.Stopped) (hq : R.q = qChoice bg err herr)
    (hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg))
    (htree : R.smallTrees (kCyc bg) (dTree bg err))
    (c B : ℝ) (Dseed : (Complete A.n).Subgraph) (st : ℕ → ℝ)
    (P : (Complete A.n).Subgraph → R.Prescribed Mp)
    (seed : Finset (PairId A.n))
    (H : (Complete A.n).Subgraph) : Finset (PairId A.n) :=
  if H ∈ underlying
      (Witness (ranks bg err herr).K (ranks bg err herr).g
        (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
        (eps bg err) c B (R.marked (ranks bg err herr).ν) R.eventW
        (R.paperWeight (ranks bg err herr) c B) Dseed st) then
    (P H).edges ∪ markedInside H (R.marked (ranks bg err herr).ν) ∪
      (syncOf R bg herr hs hq hsafe htree c B Dseed st H).edges ∪ seed
  else ∅

noncomputable def iqOf {A : Cover.Family} (R : Trial A)
    (bg : Background) {err : ℝ} (herr : 0 < err)
    (hs : R.Stopped) (hq : R.q = qChoice bg err herr)
    (hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg))
    (htree : R.smallTrees (kCyc bg) (dTree bg err))
    (c B : ℝ) (Dseed : (Complete A.n).Subgraph) (st : ℕ → ℝ)
    (H : (Complete A.n).Subgraph) (e : PairId A.n) : Prop :=
  unsyncIQ R (syncOf R bg herr hs hq hsafe htree c B Dseed st H).paths e

lemma move_of_reduction {A : Cover.Family} (R : Trial A)
    (bg : Background) {err : ℝ} (herr : 0 < err) {Mp : ℕ}
    (hs : R.Stopped) (hq : R.q = qChoice bg err herr)
    (hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg))
    (htree : R.smallTrees (kCyc bg) (dTree bg err))
    {c B : ℝ} {Dseed : (Complete A.n).Subgraph} {st : ℕ → ℝ}
    (P : (Complete A.n).Subgraph → R.Prescribed Mp)
    (seed : Finset (PairId A.n)) (hseed : seed.card ≤ 1)
    {H : (Complete A.n).Subgraph}
    (hH : H ∈ underlying
      (Witness (ranks bg err herr).K (ranks bg err herr).g
        (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
        (eps bg err) c B (R.marked (ranks bg err herr).ν) R.eventW
        (R.paperWeight (ranks bg err herr) c B) Dseed st)) :
    (moveOf R bg herr hs hq hsafe htree c B Dseed st P seed H).card ≤
      Marb bg Mp := by
  have hL : R.L.nu = (ranks bg err herr).ν := by
    simp [Trial.L, hq, qChoice, settings, testParams, ranks]
  simp only [moveOf, if_pos hH]
  have hmark := markedInside_card_witness R bg herr hH
  have hsync := (syncOf_spec R bg herr hs hq hsafe htree c B hH).1
  have h1 := Finset.card_union_le
    ((P H).edges ∪ markedInside H (R.marked (ranks bg err herr).ν) ∪
      (syncOf R bg herr hs hq hsafe htree c B Dseed st H).edges) seed
  have h2 := Finset.card_union_le
    ((P H).edges ∪ markedInside H (R.marked (ranks bg err herr).ν))
    (syncOf R bg herr hs hq hsafe htree c B Dseed st H).edges
  have h3 := Finset.card_union_le (P H).edges
    (markedInside H (R.marked (ranks bg err herr).ν))
  have hp := (P H).card_le
  have hm : (markedInside H (R.marked (ranks bg err herr).ν)).card ≤ (Gcut bg) :=
    Nat.le_of_lt hmark
  unfold Marb
  omega

lemma move_prescribed {A : Cover.Family} (R : Trial A)
    (bg : Background) {err : ℝ} (herr : 0 < err) {Mp : ℕ}
    (hs : R.Stopped) (hq : R.q = qChoice bg err herr)
    (hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg))
    (htree : R.smallTrees (kCyc bg) (dTree bg err))
    {c B : ℝ} {Dseed : (Complete A.n).Subgraph} {st : ℕ → ℝ}
    (P : (Complete A.n).Subgraph → R.Prescribed Mp)
    (seed : Finset (PairId A.n))
    {H : (Complete A.n).Subgraph}
    (hH : H ∈ underlying
      (Witness (ranks bg err herr).K (ranks bg err herr).g
        (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
        (eps bg err) c B (R.marked (ranks bg err herr).ν) R.eventW
        (R.paperWeight (ranks bg err herr) c B) Dseed st))
    {e : PairId A.n} (he : e ∈ (P H).edges) :
    e ∈ moveOf R bg herr hs hq hsafe htree c B Dseed st P seed H := by
  simp only [moveOf, if_pos hH]
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ he))

lemma move_fuse {A : Cover.Family} (R : Trial A)
    (bg : Background) {err : ℝ} (herr : 0 < err) {Mp : ℕ}
    (hs : R.Stopped) (hq : R.q = qChoice bg err herr)
    (hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg))
    (htree : R.smallTrees (kCyc bg) (dTree bg err))
    {c B : ℝ} {Dseed : (Complete A.n).Subgraph} {st : ℕ → ℝ}
    (P : (Complete A.n).Subgraph → R.Prescribed Mp)
    (seed : Finset (PairId A.n))
    {H : (Complete A.n).Subgraph}
    (hH : H ∈ underlying
      (Witness (ranks bg err herr).K (ranks bg err herr).g
        (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
        (eps bg err) c B (R.marked (ranks bg err herr).ν) R.eventW
        (R.paperWeight (ranks bg err herr) c B) Dseed st))
    {e : PairId A.n} (he : e ∈ H.edgeSet)
    (hf : R.G.fuse R.L (R.label e)) :
    e ∈ moveOf R bg herr hs hq hsafe htree c B Dseed st P seed H := by
  have hL : R.L.nu = (ranks bg err herr).ν := by
    simp [Trial.L, hq, qChoice, settings, testParams, ranks]
  simp only [moveOf, if_pos hH]
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (fuse_mem_markedInside R hL H he hf)))

lemma move_iq {A : Cover.Family} (R : Trial A)
    (bg : Background) {err : ℝ} (herr : 0 < err) {Mp : ℕ}
    (hs : R.Stopped) (hq : R.q = qChoice bg err herr)
    (hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg))
    (htree : R.smallTrees (kCyc bg) (dTree bg err))
    {c B : ℝ} {Dseed : (Complete A.n).Subgraph} {st : ℕ → ℝ}
    (P : (Complete A.n).Subgraph → R.Prescribed Mp)
    (seed : Finset (PairId A.n))
    {H : (Complete A.n).Subgraph}
    (hH : H ∈ underlying
      (Witness (ranks bg err herr).K (ranks bg err herr).g
        (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
        (eps bg err) c B (R.marked (ranks bg err herr).ν) R.eventW
        (R.paperWeight (ranks bg err herr) c B) Dseed st))
    {e : PairId A.n}
    (hi : iqOf R bg herr hs hq hsafe htree c B Dseed st H e) :
    e ∈ moveOf R bg herr hs hq hsafe htree c B Dseed st P seed H := by
  have hpath : e ∈ (syncOf R bg herr hs hq hsafe htree c B Dseed st H).paths :=
    hi.1
  have hedge := (syncOf_spec R bg herr hs hq hsafe htree c B hH).2.2.1 hpath
  simp only [moveOf, if_pos hH]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ hedge)

/-- On an `iqOf` edge, every admissible time lies in the interquartile
interval `I_e^0`.  This is the last link of the unsynchronized-path
convention: once the forest-path edge is in `S.paths` and is nonisolated
of weak type, `iqOf` forces its measured time into `I_e^0`. -/
lemma admissible_time_interquartile {A : Cover.Family} (R : Trial A)
    (bg : Background) {Mp : ℕ} (P : R.Prescribed Mp)
    (iq : PairId A.n → Prop) {H : (Complete A.n).Subgraph}
    {T : ℝ} {hn : 3 ≤ R.N} {B : ℝ} {M : ℕ}
    {E : PairId A.n → Set ℝ} {t : PairId A.n → ℝ}
    (ht : t ∈ admissible H T hn B M E (goodQ R bg P iq))
    {e : PairId A.n} (he : e ∈ H.edgeSet) (hiq : iq e) :
    t e ∈ R.interquartile (R.label e) := by
  exact goodQ_subset_interquartile R bg P iq hiq ((ht.1 e he).1)

lemma windows_of_reduction {A : Cover.Family} (R : Trial A) (hs : R.Stopped)
    (bg : Background) {err : ℝ} (herr : 0 < err) {Mp : ℕ}
    (hq : R.q = qChoice bg err herr)
    (hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg))
    (htree : R.smallTrees (kCyc bg) (dTree bg err))
    {c B : ℝ} {Dseed : (Complete A.n).Subgraph} {st : ℕ → ℝ}
    (P : (Complete A.n).Subgraph → R.Prescribed Mp)
    (hcompat : ∀ H, CompatibleIQ R (P H)
      (iqOf R bg herr hs hq hsafe htree c B Dseed st H))
    (hshift : 2 * R.N ^ (d2 bg - 2 * R.L.nu) < blockLen A.T R.N)
    (hheavyC : Real.sqrt 41 * R.C ^ 3 ≤ R.N ^ ((1 : ℝ) / 20))
    (hlam : 2 * R.L.lam ≤ (7 : ℝ) / 10)
    (hchi : 3 * R.L.chi ≤ (1 : ℝ) / 20)
    (hnu : 2 * R.L.nu ≤ (9 : ℝ) / 20)
    (hstrong : ∀ e : Edge A.n, R.G.isolated R.L e →
      R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e →
      (R.G.μ e).real (strongCentreBad R e bg) ≤ (1 : ℝ) / 100 * R.G.w e)
    {H : (Complete A.n).Subgraph}
    (hH : H ∈ underlying
      (Witness (ranks bg err herr).K (ranks bg err herr).g
        (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
        (eps bg err) c B (R.marked (ranks bg err herr).ν) R.eventW
        (R.paperWeight (ranks bg err herr) c B) Dseed st)) :
    Windows H R.eventμ A.T R.N (Marb bg Mp)
      (pairException R (d2 bg))
      (goodQ R bg (P H) (iqOf R bg herr hs hq hsafe htree c B Dseed st H)) :=
  good_windows R hs bg (P H)
    (iqOf R bg herr hs hq hsafe htree c B Dseed st H) H
    (moveOf R bg herr hs hq hsafe htree c B Dseed st P ∅ H)
    (move_of_reduction R bg herr hs hq hsafe htree P ∅ (by simp) hH)
    (fun e _ hp => move_prescribed R bg herr hs hq hsafe htree P ∅ hH hp)
    (fun e he hf => move_fuse R bg herr hs hq hsafe htree P ∅ hH he hf)
    (fun e _ hi => move_iq R bg herr hs hq hsafe htree P ∅ hH hi)
    hshift hheavyC hlam hchi hnu (hcompat H) hstrong

lemma trees_of_facts (bg : Background) {err C9 CdaggerD : ℝ} {herr : 0 < err}
    {B c A₀ : ℝ} {n : ℕ} {A : Cover.Family}
    (ev : EventualFacts bg err C9 herr B c A₀ CdaggerD n)
    (hn : A.n = n) (R : Trial A)
    (hctrl : R.rankControl (ranks bg err herr) c B) :
    R.smallTrees (kCyc bg) (dTree bg err) :=
  smallTrees_le R (k1_ge_size bg err) (ev.graphs hn R hctrl).1

/-- Ordinary `l:goodtimes` with the reduction, marked edges, and unsync
windows constructed internally. The caller supplies only the prescribed
data and the paper compatibility condition. -/
theorem l_goodtimes_ordinary_closed (bg : Background) {err CdaggerD : ℝ}
    (herr : 0 < err) (Mp : ℕ) (hCd : 2 ≤ CdaggerD) :
    ∃ ch : FixedChoice bg err herr,
      C10 ch.B bg Mp + 4 ≤ C9of ch.B bg Mp ∧
      1 ≤ C9of ch.B bg Mp ∧
      (∀ n ≥ ch.N0,
        EventualFacts bg err (C9of ch.B bg Mp) herr ch.B ch.c ch.A₀ CdaggerD n) ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
        ∀ R : Trial A, ∀ hq : R.q = qChoice bg err herr,
        ∀ hctrl : R.rankControl (ranks bg err herr) ch.c ch.B,
        ∀ hs : R.Stopped, R.traceSize →
        ∀ hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg),
        ∀ htree : R.smallTrees (kCyc bg) (dTree bg err),
        ∀ (Dseed : (Complete A.n).Subgraph) (a s : ℕ → ℝ),
        R.Cases (ranks bg err herr) ch.c ch.B (alpha bg) (k1 bg err) Dseed a s →
        ∀ (P : (Complete A.n).Subgraph → R.Prescribed Mp),
        (∀ H, CompatibleIQ R (P H)
          (iqOf R bg herr hs hq hsafe htree ch.c ch.B Dseed s H)) →
        selectionZ (R.marked (ranks bg err herr).ν) Dseed
            (ranks bg err herr).r a
            (R.paperWeight (ranks bg err herr) ch.c ch.B) / 2 ≤
          ∑ H ∈ underlying
              (Witness (ranks bg err herr).K (ranks bg err herr).g
                (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
                (eps bg err) ch.c ch.B (R.marked (ranks bg err herr).ν)
                R.eventW (R.paperWeight (ranks bg err herr) ch.c ch.B) Dseed s),
            retainedCost (R.marked (ranks bg err herr).ν) a
                (R.N ^ (ranks bg err herr).ζ) R.eventW H *
              (timeProduct R.eventμ H).real
                (admissible H A.T R.P.sample ch.B (Marb bg Mp)
                  (pairException R (d2 bg))
                  (goodQ R bg (P H)
                    (iqOf R bg herr hs hq hsafe htree
                      ch.c ch.B Dseed s H))) ∧
        ∀ H t, t ∈ admissible H A.T R.P.sample ch.B (Marb bg Mp)
            (pairException R (d2 bg))
            (goodQ R bg (P H)
              (iqOf R bg herr hs hq hsafe htree
                ch.c ch.B Dseed s H)) →
          stampVariation (restamp H (bins (Fin A.n) A.T R.P.sample) t) ≤
              Ustar ch.B bg Mp ∧
            Tracks H A.T t (C10 ch.B bg Mp) := by
  obtain ⟨ch, hC9, hev⟩ :=
    simultaneous_selection_after_B bg herr (C9of · bg Mp)
      (fun B hB => C9of_one hB bg Mp) hCd
  refine ⟨ch, C9of_ge ch.B bg Mp, hC9, hev, ?_⟩
  filter_upwards [ch.hPins, pairException_mass_uniform bg herr,
    strong_centre_uniform bg herr, eventually_exception_rare bg,
    eventually_heavy_const bg herr, eventually_shift_lt_block bg,
    eventually_ge_atTop 3] with
    n hsel hmass hstrong hrare hCbound hshift hn3
  intro A hnA hm R hq hctrl hs ht hsafe htree Dseed a s cases P hcompat
  have hN : R.N = (n : ℝ) := by
    change (A.n : ℝ) = n
    exact_mod_cast hnA
  let iq := iqOf R bg herr hs hq hsafe htree ch.c ch.B Dseed s
  have hwin : ∀ H ∈ underlying
      (Witness (ranks bg err herr).K (ranks bg err herr).g
        (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
        (eps bg err) ch.c ch.B (R.marked (ranks bg err herr).ν) R.eventW
        (R.paperWeight (ranks bg err herr) ch.c ch.B) Dseed s),
      Windows H R.eventμ A.T R.N (Marb bg Mp)
        (pairException R (d2 bg)) (goodQ R bg (P H) (iq H)) := by
    intro H hH
    have hL : R.L = testParams bg := by
      simp [Trial.L, hq, qChoice, settings]
    have hfix := fixed_width_bounds bg
    have hshift' : 2 * R.N ^ (d2 bg - 2 * R.L.nu) < blockLen A.T R.N := by
      have hnu : R.L.nu = nu bg := by
        rw [hL]; rfl
      have hT : A.T = bg.T := hm.2.1
      simpa [hN, hnu, hT] using hshift
    have hCeq : R.C = (n : ℝ) ^ ((qChoice bg err herr).κ *
        (Settings.power bg.p : ℝ)) := by
      have hp : profilePower A = bg.p := matches_profile hm
      simp [Trial.C, hq, hp, Settings.C_eq, hnA]
    refine windows_of_reduction R hs bg herr hq hsafe htree P ?_ hshift' ?_ ?_ ?_ ?_ ?_ hH
    · intro H'
      have := hcompat H'
      convert this
    · simpa [hCeq, hN] using hCbound
    · have hlam : R.L.lam = lam bg := by rw [hL]; rfl
      simpa [hlam] using hfix.1
    · have hchi : R.L.chi = chiMin bg := by rw [hL]; exact test_chi bg
      simpa [hchi] using hfix.2.1
    · have hnu : R.L.nu = nu bg := by rw [hL]; rfl
      simpa [hnu] using hfix.2.2
    · intro e hi hw
      exact hstrong hnA hm R hq hs e hi hw
  have hmE := hmass hnA hm R hq hs ht
  have hsum := hsel hnA R hctrl (pairException R (d2 bg))
    (fun e _ t ht => hmE.2.1 e t ht) hmE.1 hmE.2.2.1
    Dseed a s cases (Marb bg Mp) (fun H => goodQ R bg (P H) (iq H)) hwin
  refine ⟨?_, ?_⟩
  · convert hsum
  · intro H t htadm
    have htr := admissible_tracks R (by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      simpa [hN] using this) htadm
    simpa [Ustar, C10] using htr

lemma key_label_eq {A : Cover.Family} (R : Trial A) {h : PairId A.n}
    (hh : h ∈ (Complete A.n).edgeSet) : key (R.label h) = h :=
  edge_spec R.thre (edge_nondiag hh)

lemma traverse_ne_univ {A : Cover.Family} (R : Trial A) (hs : R.Stopped)
    {e : Edge A.n} (hd : R.deep e) : R.traverse hs hd ≠ univ := by
  intro h
  have h0 : (0 : ℝ) - 1 ∈ R.traverse hs hd := by
    rw [h]; trivial
  have := (R.traverse_subset hs hd h0).1
  linarith

/-- Graph-level newtime payment. `Dredraw` may be large; only `Dmove` is
bounded. The auxiliary product is compared with the target family, whose
seed coordinate is `w_h • newtimeMeasure`. -/
lemma newtime_pay {A : Cover.Family} (R : Trial A) (hs : R.Stopped)
    (bg : Background) {err : ℝ} (herr : 0 < err) {Mp : ℕ}
    (hq : R.q = qChoice bg err herr)
    (hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg))
    (htree : R.smallTrees (kCyc bg) (dTree bg err))
    {c B : ℝ} {Dseed : (Complete A.n).Subgraph} {st : ℕ → ℝ}
    (P : (Complete A.n).Subgraph → R.Prescribed Mp)
    {H : (Complete A.n).Subgraph} {h : PairId A.n}
    (hH : H ∈ underlying
      (Witness (ranks bg err herr).K (ranks bg err herr).g
        (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
        (eps bg err) c B (R.marked (ranks bg err herr).ν) R.eventW
        (R.paperWeight (ranks bg err herr) c B) Dseed st))
    (hhD : h ∈ Dseed.edgeSet)
    (hd : R.deep (R.label h))
    (hmass : 1 ≤ (R.newtimeMeasure hs hd).real univ)
    (htrav : ∀ t ∈ R.traverse hs hd, t ∉ pairException R (d2 bg) h)
    (ht : 0 < A.T) (hn : 3 ≤ R.N)
    (hb : 0 < B) (hc : 0 < c) (hc' : c ≤ 1)
    (hshift : 2 * R.N ^ (d2 bg - 2 * R.L.nu) < blockLen A.T R.N)
    (hheavyC : Real.sqrt 41 * R.C ^ 3 ≤ R.N ^ ((1 : ℝ) / 20))
    (hlam : 2 * R.L.lam ≤ (7 : ℝ) / 10)
    (hchi : 3 * R.L.chi ≤ (1 : ℝ) / 20)
    (hnu : 2 * R.L.nu ≤ (9 : ℝ) / 20)
    (hcompat : CompatibleIQ R (P H)
      (iqOf R bg herr hs hq hsafe htree c B Dseed st H))
    (hstrong : ∀ e : Edge A.n, R.G.isolated R.L e →
      R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e →
      (R.G.μ e).real (strongCentreBad R e bg) ≤ (1 : ℝ) / 100 * R.G.w e)
    (rare : ∀ e ∈ (Complete A.n).edgeSet,
      120 * (R.eventμ e).real (pairException R (d2 bg) e) ≤
        (R.eventμ e).real univ)
    (limit : ∀ e ∈ (Complete A.n).edgeSet, ∀ u ∉ pairException R (d2 bg) e,
      u ≤ A.T)
    {Good : Chart A → Prop}
    (sz : ∀ X, Good X → graphSizeD c B (Real.log R.N) X.1 ≤ 100) :
    let iq := iqOf R bg herr hs hq hsafe htree c B Dseed st H
    let Q := goodQ R bg (P H) iq
    let Qn := fun e => if e = h then R.traverse hs hd else Q e
    let Dmove := moveOf R bg herr hs hq hsafe htree c B Dseed st P {h} H
    (timeProduct R.eventμ H).real
        (retained Good (bins (Fin A.n) A.T R.P.sample) (pairException R (d2 bg)) H) ≤
      40 ^ H.edgeSet.ncard *
        (timeProduct (R.targetFamily hs hd) H).real
          (admissible H A.T R.P.sample B (Marb bg Mp)
            (pairException R (d2 bg)) Qn) := by
  intro iq Q Qn Dmove
  have hh : h ∈ H.edgeSet := seed_mem_witness R (ranks bg err herr) hH hhD
  have hkey : key (R.label h) = h := key_label_eq R (H.edgeSet_subset hh)
  let Dredraw := (Set.toFinite H.edgeSet).toFinset.filter (fun e => Qn e ≠ univ)
  have md (e) : e ∈ Dredraw ↔ e ∈ H.edgeSet ∧ Qn e ≠ univ := by
    simp [Dredraw]
  have hsub : (↑Dredraw : Set (PairId A.n)) ⊆ H.edgeSet :=
    fun e he => ((md e).mp he).1
  have hhR : h ∈ Dredraw :=
    (md h).mpr ⟨hh, by
      simp [Qn, traverse_ne_univ R hs hd]⟩
  have hmove : Dmove.card ≤ Marb bg Mp :=
    move_of_reduction R bg herr hs hq hsafe htree P {h} (by simp) hH
  have hseedMove : h ∈ Dmove := by
    simp only [Dmove, moveOf, ite_eq_left hH]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hmassQ : ∀ e ∈ H.edgeSet,
      (R.eventμ e).real univ ≤ 30 * (R.eventμ e).real (Q e) :=
    fun e _ => goodQ_mass R bg (P H) iq hcompat hstrong e
  have hsame : ∀ e, e ∉ Dredraw →
      R.auxFamily hs hd e = R.eventμ e := by
    intro e he
    have : e ≠ h := fun eq => he (eq ▸ hhR)
    have : e ≠ key (R.label h) := by rwa [hkey]
    exact R.auxFamily_same hs hd this
  have hmassEq : ∀ e ∈ Dredraw,
      (R.auxFamily hs hd e).real univ = (R.eventμ e).real univ := by
    intro e he
    by_cases eh : e = h
    · subst eh
      simpa [hkey] using R.auxFamily_mass hs hd hmass
    · have : e ≠ key (R.label h) := by rwa [hkey]
      simp [R.auxFamily_same hs hd this]
  have hpos : ∀ e ∈ (Complete A.n).edgeSet, 0 < (R.eventμ e).real univ :=
    fun e _ => R.event_pos_mass e
  have hmassPay : ∀ e ∈ Dredraw,
      (R.eventμ e).real univ ≤
        40 * (R.auxFamily hs hd e).real
          (Qn e \ pairException R (d2 bg) e) := by
    intro e he
    by_cases eh : e = h
    · have htr : R.traverse hs hd \ pairException R (d2 bg) h =
          R.traverse hs hd :=
        sdiff_eq_left.mpr (Set.disjoint_left.mpr fun t ht => htrav t ht)
      have hQh : Qn e \ pairException R (d2 bg) e = R.traverse hs hd := by
        simp [Qn, eh, htr]
      rw [hQh, eh]
      have haux : R.auxFamily hs hd h = R.newtimeAux hs hd := by
        simp [Trial.auxFamily, hkey]
      rw [haux, R.newtimeAux_traverse hs hd hmass, R.event_mass]
      have : 0 ≤ R.eventW h := (R.event_pos h).le
      linarith
    · have hQe : Qn e = Q e := by simp [Qn, eh]
      have hsame' : R.auxFamily hs hd e = R.eventμ e := by
        have : e ≠ key (R.label h) := by rwa [hkey]
        exact R.auxFamily_same hs hd this
      rw [hsame']
      simpa [hQe] using reserve (hmassQ e (hsub he))
        (rare e (H.edgeSet_subset (hsub he)))
  have hpay := lift_mass_two_measure (μ := R.eventμ) (μ' := R.auxFamily hs hd)
    Dredraw hsub (fun e => Qn e \ pairException R (d2 bg) e)
    hsame hmassEq hpos hmassPay
    (T := admissible H A.T R.P.sample B (Marb bg Mp)
      (pairException R (d2 bg)) Qn)
    (fun X hX x hx y hy => by
      obtain ⟨g, eq⟩ := stampFibre_mem.mp hX
      have olde (e) (he : e ∈ H.edgeSet) : x e ∉ pairException R (d2 bg) e :=
        (stamp_of_box hx e (by rwa [eq])).2
      have newe (e) (he : e ∈ H.edgeSet) :
          mix Dredraw (x, y) e ∈ Qn e ∧
            mix Dredraw (x, y) e ∉ pairException R (d2 bg) e := by
        by_cases m : e ∈ Dredraw
        · simpa [mix, m] using hy e m
        · have u : Qn e = univ := by_contra fun hq => m ((md e).mpr ⟨he, hq⟩)
          simpa [mix, m, u] using olde e he
      refine ⟨newe, ?_⟩
      rw [← eq]
      apply close_times ht hn hb hc hc' X (sz X g) hx _ hmove
      · intro e he hsE
        have heH : e ∈ H.edgeSet := by rwa [eq] at he
        by_cases m : e ∈ Dredraw
        · by_cases eh : e = h
          · exact (hsE (eh ▸ hseedMove)).elim
          · have hQe : Q e ≠ univ := by
              have := ((md e).mp m).2
              simpa [Qn, eh] using this
            have hchg := good_changes R hs bg (P H) iq H Dmove
              (fun f _ hp => move_prescribed R bg herr hs hq hsafe htree P {h} hH hp)
              (fun f hfE hf => move_fuse R bg herr hs hq hsafe htree P {h} hH hfE hf)
              (fun f hfE hi => move_iq R bg herr hs hq hsafe htree P {h} hH hi)
              hshift hheavyC hlam hchi hnu e heH hsE hQe
              (olde e heH) ((newe e heH).2)
            simpa [mix, m, abs_sub_comm] using hchg
        · simpa [mix, m] using blockLen_pos ht hn
      · intro e he
        have heH : e ∈ H.edgeSet := by rwa [eq] at he
        exact limit e (H.edgeSet_subset heH) _ (newe _ heH).2)
  have hcmp := R.timeProduct_aux_real_le_target hs hd hmass
    (by rwa [hkey]) (admissible H A.T R.P.sample B (Marb bg Mp)
      (pairException R (d2 bg)) Qn)
  exact hpay.trans (mul_le_mul_of_nonneg_left hcmp (by positivity))

lemma pairException_rare_of_mass {A : Cover.Family} (R : Trial A)
    {bg : Background}
    (hmass : ∀ e ∈ (Complete A.n).edgeSet,
      (R.eventμ e).real (pairException R (d2 bg) e) ≤
        R.N ^ (-d2 bg) * R.eventW e)
    (hrare : R.N ^ (-d2 bg) ≤ (1 : ℝ) / 120) :
    ∀ e ∈ (Complete A.n).edgeSet,
      120 * (R.eventμ e).real (pairException R (d2 bg) e) ≤
        (R.eventμ e).real univ := by
  intro e he
  have hw : (R.eventμ e).real univ = R.eventW e := R.event_mass e
  have hle := hmass e he
  have hw0 : 0 ≤ R.eventW e := (R.event_pos e).le
  have h120 : 120 * (R.eventμ e).real (pairException R (d2 bg) e) ≤
      120 * (R.N ^ (-d2 bg) * R.eventW e) :=
    mul_le_mul_of_nonneg_left hle (by norm_num)
  refine h120.trans ?_
  have : 120 * (R.N ^ (-d2 bg) * R.eventW e) ≤ R.eventW e := by
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hrare hw0) (by norm_num : (0 : ℝ) ≤ 120)
    linarith
  simpa [hw] using this

lemma eventually_log_sq_le {α : ℝ} (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop, (Real.log n) ^ 2 ≤ (n : ℝ) ^ α := by
  have hsmall := (isLittleO_log_rpow_atTop (half_pos hα)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop 3,
    tendsto_natCast_atTop_atTop.eventually hsmall] with n hn hlog
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog0 : 0 ≤ Real.log n :=
    (log_pos_of_three_le (by exact_mod_cast hn)).le
  have hle : Real.log n ≤ (n : ℝ) ^ (α / 2) := by
    have := hlog
    simp only [Real.norm_eq_abs, abs_of_nonneg hlog0,
      abs_of_nonneg (Real.rpow_nonneg hN.le _)] at this
    simpa using this
  have := pow_le_pow_left₀ hlog0 hle 2
  refine this.trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  congr 1
  ring

lemma eventually_deep_scale (bg : Background) :
    ∀ᶠ n : ℕ in atTop,
      3 ≤ n ∧
      (Real.log n) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 6) ∧
      (n : ℝ) ^ (4 * (testParams bg).sigma) * (Real.log n) ^ 2 <
        (n : ℝ) ^ ((1 : ℝ) / 3) := by
  have hσ : 4 * (testParams bg).sigma = lam bg / 25 := by
    simp [LocalTestParams.sigma, testParams]
    ring
  have hgap : 0 < (1 : ℝ) / 3 - lam bg / 25 := by
    have := lam_small bg
    have : lam bg / 25 < 1 / 3 := by
      have : lam bg < 1 := lt_trans (lam_small bg) (by norm_num)
      linarith
    linarith
  filter_upwards [eventually_ge_atTop 3, eventually_log_sq_le (by norm_num : (0 : ℝ) < 1 / 6),
    eventually_log_sq_le (half_pos hgap)] with n hn h16 hgapL
  refine ⟨hn, h16, ?_⟩
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 ≤ (Real.log n) ^ 2 := sq_nonneg _
  have hmul : (n : ℝ) ^ (4 * (testParams bg).sigma) * (Real.log n) ^ 2 ≤
      (n : ℝ) ^ (4 * (testParams bg).sigma) *
        (n : ℝ) ^ (((1 : ℝ) / 3 - lam bg / 25) / 2) :=
    mul_le_mul_of_nonneg_left hgapL (Real.rpow_nonneg hN.le _)
  have hsum : (n : ℝ) ^ (4 * (testParams bg).sigma) *
        (n : ℝ) ^ (((1 : ℝ) / 3 - lam bg / 25) / 2) =
      (n : ℝ) ^ (lam bg / 25 + ((1 : ℝ) / 3 - lam bg / 25) / 2) := by
    rw [hσ, ← Real.rpow_add hN]
  have hlt : lam bg / 25 + ((1 : ℝ) / 3 - lam bg / 25) / 2 < (1 : ℝ) / 3 := by
    have := lam_pos bg
    linarith
  have : (n : ℝ) ^ (lam bg / 25 + ((1 : ℝ) / 3 - lam bg / 25) / 2) <
      (n : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < n by omega)) hlt
  exact (hmul.trans_eq hsum).trans_lt this

lemma deep_weight_ge_tenth {A : Cover.Family} (R : Trial A) {e : Edge A.n}
    (hN : 3 ≤ R.N)
    (hL : (R.G.path e).L ^ 2 ≤ R.N ^ ((1 : ℝ) / 6))
    (hw : R.N ^ (1 / 3 : ℝ) / (R.G.path e).L ^ 2 ≤ R.G.w e) :
    R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e := by
  have hLpos : 0 < (R.G.path e).L := log_pos_of_three_le hN
  have hquot : R.N ^ ((1 : ℝ) / 6) ≤
      R.N ^ (1 / 3 : ℝ) / (R.G.path e).L ^ 2 := by
    rw [le_div_iff₀ (pow_pos hLpos 2)]
    have := mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg R.nn.le ((1 : ℝ) / 6))
    refine this.trans_eq ?_
    rw [← Real.rpow_add R.nn]
    congr 1
    ring
  have hpow : R.N ^ (-(1 : ℝ) / 10) ≤ R.N ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow_of_exponent_le R.one (by norm_num)
  exact (hpow.trans hquot).trans hw

lemma deep_not_recent {A : Cover.Family} (R : Trial A) {e : Edge A.n}
    (hN : 3 ≤ R.N)
    (hscale : R.N ^ (4 * R.L.sigma) * (R.G.path e).L ^ 2 < R.N ^ ((1 : ℝ) / 3))
    (hw : R.N ^ (1 / 3 : ℝ) / (R.G.path e).L ^ 2 ≤ R.G.w e) :
    ¬ R.G.recent R.L e := by
  intro hr
  have hLpos : 0 < (R.G.path e).L := log_pos_of_three_le hN
  have hgt : R.N ^ (4 * R.L.sigma) <
      R.N ^ (1 / 3 : ℝ) / (R.G.path e).L ^ 2 := by
    rw [lt_div_iff₀ (pow_pos hLpos 2)]
    exact hscale
  have : R.G.w e ≤ R.N ^ (4 * R.L.sigma) := hr.1
  exact (not_le_of_gt (hgt.trans_le hw)) this

lemma traverse_subset_support {A : Cover.Family} (R : Trial A)
    {e : Edge A.n} (hs : R.Stopped) (hd : R.deep e) :
    R.traverse hs hd ⊆ edgeSupport R e := by
  intro t ht
  have hI := R.traverse_subset hs hd ht
  have hdpos : 0 < (R.G.path e).d := (R.G.path e).dd
  have hs' : (R.G.path e).s = R.P.s := rfl
  exact ⟨(neg_nonpos.2 hdpos.le).trans hI.1, by simpa [hs'] using hI.2⟩

lemma traverse_not_pairException {A : Cover.Family} (R : Trial A)
    (bg : Background) {h : PairId A.n} (hs : R.Stopped) (hd : R.deep (R.label h))
    (hN : 3 ≤ R.N)
    (hL : (R.G.path (R.label h)).L ^ 2 ≤ R.N ^ ((1 : ℝ) / 6))
    (hscale : R.N ^ (4 * R.L.sigma) * (R.G.path (R.label h)).L ^ 2 <
      R.N ^ ((1 : ℝ) / 3))
    (hw : R.N ^ (1 / 3 : ℝ) / (R.G.path (R.label h)).L ^ 2 ≤ R.G.w (R.label h))
    (hnt : ∀ t ∈ R.traverse hs hd,
      t ≤ A.T ∧ t ∉ R.pointBad (R.label h) (d2 bg) ∧
        |t - R.G.τ (R.label h)| ≤
          R.N ^ d2 bg * (R.G.path (R.label h)).width (R.G.τ (R.label h)) ∧
        |t - R.G.τ (R.label h)| ≤
          A.b ^ centrePow bg * (R.G.path (R.label h)).width (R.G.τ (R.label h)) ∧
        (R.G.w (R.label h) ≤ R.N ^ (7 / 10 : ℝ) → t ∉ R.speedBad (R.label h))) :
    ∀ t ∈ R.traverse hs hd, t ∉ pairException R (d2 bg) h := by
  intro t ht hbad
  have hinfo := hnt t ht
  have hsupp := traverse_subset_support R hs hd ht
  have hiso : R.G.isolated R.L (R.label h) := hd.1.1
  have hwt := deep_weight_ge_tenth R hN hL hw
  have hnrec := deep_not_recent R hN hscale hw
  -- Unpack the five pieces of `edgeException`.
  have hnotSupport : t ∈ edgeSupport R (R.label h) := hsupp
  have hnotPoint : t ∉ R.pointBad (R.label h) (d2 bg) := hinfo.2.1
  have hnotSpeed :
      t ∉ (if R.G.w (R.label h) ≤ R.N ^ (7 / 10 : ℝ) then
        R.speedBad (R.label h) ∩ edgeSupport R (R.label h) else ∅) := by
    split_ifs with hlight
    · intro hsp
      exact hinfo.2.2.2.2 hlight hsp.1
    · simp
  have hnotCentre :
      t ∉ (if R.G.isolated R.L (R.label h) ∧
          R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w (R.label h) then
        centreBad R (R.label h) (d2 bg) else ∅) := by
    split_ifs with hc
    · intro hcen
      have : R.N ^ d2 bg * (R.G.path (R.label h)).width (R.G.τ (R.label h)) <
          |t - R.G.τ (R.label h)| := hcen
      exact (not_lt_of_ge hinfo.2.2.1) this
    · simp
  have hnotRecent :
      t ∉ (if R.G.recent R.L (R.label h) ∧
          R.N ^ (-R.L.a / 2) < R.G.star (R.label h) then
        recentBad R (R.label h) else ∅) := by
    split_ifs with hr
    · exact (hnrec hr.1).elim
    · simp
  have : t ∈ edgeException R (R.label h) (d2 bg) := hbad
  unfold edgeException at this
  rcases this with ((((hsuppC | hpt) | hsp) | hcen) | hrec)
  · exact hsuppC hnotSupport
  · exact hnotPoint hpt
  · exact hnotSpeed hsp
  · exact hnotCentre hcen
  · exact hnotRecent hrec

lemma targetFamily_paper {A : Cover.Family} (R : Trial A) (hs : R.Stopped)
    {h : PairId A.n} (hd : R.deep (R.label h))
    (hkey : key (R.label h) = h) (e : PairId A.n) :
    R.targetFamily hs hd e =
      if e = h then ENNReal.ofReal (R.eventW h) • R.newtimeMeasure hs hd
      else R.eventμ e := by
  unfold Trial.targetFamily Trial.newtimeTarget
  by_cases he : e = h
  · subst he
    simp [hkey, eventW]
  · have : e ≠ key (R.label h) := by rwa [hkey]
    simp [he, this]

lemma cases_weight_nonneg {A : Cover.Family} (R : Trial A) {P : Ranks}
    {c B α : ℝ} {k : ℕ} {D : (Complete A.n).Subgraph} {a s : ℕ → ℝ}
    (cases : R.Cases P c B α k D a s) : ∀ g, 0 ≤ a g := by
  intro g
  rcases cases with ⟨i, _, _, _, ha, _⟩ | ⟨_, _, _, _, ha, _⟩
  · subst ha; unfold plain29; split <;> norm_num
  · subst ha; unfold tilt29; positivity

lemma witness_size {A : Cover.Family} (R : Trial A) (P : Ranks)
    {c B α ε : ℝ} {D : (Complete A.n).Subgraph} {s : ℕ → ℝ} {X : Chart A}
    (hX : Witness P.K P.g P.r R.N P.δ α ε c B (R.marked P.ν) R.eventW
      (R.paperWeight P c B) D s X) :
    graphSizeD c B (Real.log R.N) X.1 ≤ 100 :=
  hX.2.2.1

/-- Newtime `l:goodtimes`: the seed coordinate is integrated against
`w_h • newtimeMeasure`, after a single `40^k` payment. -/
theorem l_goodtimes_newtime (bg : Background) {err CdaggerD : ℝ}
    (herr : 0 < err) (Mp : ℕ) (hCd : 2 ≤ CdaggerD) :
    ∃ ch : FixedChoice bg err herr,
      C10 ch.B bg Mp + 4 ≤ C9of ch.B bg Mp ∧
      1 ≤ C9of ch.B bg Mp ∧
      (∀ n ≥ ch.N0,
        EventualFacts bg err (C9of ch.B bg Mp) herr ch.B ch.c ch.A₀ CdaggerD n) ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
        ∀ R : Trial A, ∀ hq : R.q = qChoice bg err herr,
        ∀ hctrl : R.rankControl (ranks bg err herr) ch.c ch.B,
        ∀ hs : R.Stopped, R.traceSize →
        ∀ hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg),
        ∀ htree : R.smallTrees (kCyc bg) (dTree bg err),
        ∀ (Dseed : (Complete A.n).Subgraph) (a s : ℕ → ℝ),
        R.Cases (ranks bg err herr) ch.c ch.B (alpha bg) (k1 bg err) Dseed a s →
        ∀ (h : PairId A.n), h ∈ Dseed.edgeSet →
        ∀ hd : R.deep (R.label h),
        R.N ^ (1 / 3 : ℝ) / (R.G.path (R.label h)).L ^ 2 ≤ R.G.w (R.label h) →
        ∀ (P : (Complete A.n).Subgraph → R.Prescribed Mp),
        (∀ H, CompatibleIQ R (P H)
          (iqOf R bg herr hs hq hsafe htree ch.c ch.B Dseed s H)) →
        selectionZ (R.marked (ranks bg err herr).ν) Dseed
            (ranks bg err herr).r a
            (R.paperWeight (ranks bg err herr) ch.c ch.B) / 2 ≤
          ∑ H ∈ underlying
              (Witness (ranks bg err herr).K (ranks bg err herr).g
                (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
                (eps bg err) ch.c ch.B (R.marked (ranks bg err herr).ν)
                R.eventW (R.paperWeight (ranks bg err herr) ch.c ch.B) Dseed s),
            retainedCost (R.marked (ranks bg err herr).ν) a
                (R.N ^ (ranks bg err herr).ζ) R.eventW H *
              (timeProduct (R.targetFamily hs hd) H).real
                (admissible H A.T R.P.sample ch.B (Marb bg Mp)
                  (pairException R (d2 bg))
                  (fun e => if e = h then R.traverse hs hd
                    else goodQ R bg (P H)
                      (iqOf R bg herr hs hq hsafe htree
                        ch.c ch.B Dseed s H) e)) ∧
        ∀ H t, t ∈ admissible H A.T R.P.sample ch.B (Marb bg Mp)
            (pairException R (d2 bg))
            (fun e => if e = h then R.traverse hs hd
              else goodQ R bg (P H)
                (iqOf R bg herr hs hq hsafe htree
                  ch.c ch.B Dseed s H) e) →
          stampVariation (restamp H (bins (Fin A.n) A.T R.P.sample) t) ≤
              Ustar ch.B bg Mp ∧
            Tracks H A.T t (C10 ch.B bg Mp) := by
  obtain ⟨ch, hC9, hev⟩ :=
    simultaneous_selection_after_B bg herr (C9of · bg Mp)
      (fun B hB => C9of_one hB bg Mp) hCd
  refine ⟨ch, C9of_ge ch.B bg Mp, hC9, hev, ?_⟩
  filter_upwards [ch.hRetains, pairException_mass_uniform bg herr,
    strong_centre_uniform bg herr, eventually_exception_rare bg,
    eventually_heavy_const bg herr, eventually_shift_lt_block bg,
    eventually_ge_atTop 3, newtime_uniform bg herr,
    eventually_deep_scale bg] with
    n hret hmass hstrong hrare hCbound hshift hn3 hnew hdeep
  intro A hnA hm R hq hctrl hs ht hsafe htree Dseed a s cases h hhD hd hw P hcompat
  have hN : R.N = (n : ℝ) := by
    change (A.n : ℝ) = n
    exact_mod_cast hnA
  have hnN : 3 ≤ R.N := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    simpa [hN] using this
  have hLpath : (R.G.path (R.label h)).L = Real.log R.N := rfl
  have hscaleN : (Real.log n) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 6) ∧
      (n : ℝ) ^ (4 * (testParams bg).sigma) * (Real.log n) ^ 2 <
        (n : ℝ) ^ ((1 : ℝ) / 3) := hdeep.2
  have hL6 : (R.G.path (R.label h)).L ^ 2 ≤ R.N ^ ((1 : ℝ) / 6) := by
    simpa [hLpath, hN] using hscaleN.1
  have hsig : R.L.sigma = (testParams bg).sigma := by
    have : R.L = testParams bg := by simp [Trial.L, hq, qChoice, settings]
    rw [this]
  have hsc : R.N ^ (4 * R.L.sigma) * (R.G.path (R.label h)).L ^ 2 <
      R.N ^ ((1 : ℝ) / 3) := by
    simpa [hLpath, hN, hsig] using hscaleN.2
  obtain ⟨hmassNt, htravInfo⟩ := hnew hnA hm R hq hs ht (R.label h) hd hw
  have htrav := traverse_not_pairException R bg hs hd hnN hL6 hsc hw htravInfo
  have hmE := hmass hnA hm R hq hs ht
  have hlow := retains_retained bg herr R ch.c ch.B (hret hnA R hctrl)
    (pairException R (d2 bg)) hmE.1 hmE.2.2.2.2 Dseed a s cases hnN
  have hL : R.L = testParams bg := by
    simp [Trial.L, hq, qChoice, settings]
  have hfix := fixed_width_bounds bg
  have hshift' : 2 * R.N ^ (d2 bg - 2 * R.L.nu) < blockLen A.T R.N := by
    have hnu : R.L.nu = nu bg := by rw [hL]; rfl
    have hT : A.T = bg.T := hm.2.1
    simpa [hN, hnu, hT] using hshift
  have hCeq : R.C = (n : ℝ) ^ ((qChoice bg err herr).κ *
      (Settings.power bg.p : ℝ)) := by
    have hp : profilePower A = bg.p := matches_profile hm
    simp [Trial.C, hq, hp, Settings.C_eq, hnA]
  have hheavyC : Real.sqrt 41 * R.C ^ 3 ≤ R.N ^ ((1 : ℝ) / 20) := by
    simpa [hCeq, hN] using hCbound
  have hlam : 2 * R.L.lam ≤ (7 : ℝ) / 10 := by
    have : R.L.lam = lam bg := by rw [hL]; rfl
    simpa [this] using hfix.1
  have hchi : 3 * R.L.chi ≤ (1 : ℝ) / 20 := by
    have : R.L.chi = chiMin bg := by rw [hL]; exact test_chi bg
    simpa [this] using hfix.2.1
  have hnu : 2 * R.L.nu ≤ (9 : ℝ) / 20 := by
    have : R.L.nu = nu bg := by rw [hL]; rfl
    simpa [this] using hfix.2.2
  have hrare' : R.N ^ (-d2 bg) ≤ (1 : ℝ) / 120 := by
    simpa [hN] using hrare
  have hrareE := pairException_rare_of_mass R hmE.2.2.1 hrare'
  have ha0 := cases_weight_nonneg R cases
  refine ⟨hlow.trans ?_, ?_⟩
  · apply Finset.sum_le_sum
    intro H hH
    have hOW : 0 ≤ outerWeight (R.marked (ranks bg err herr).ν) a
        (R.N ^ (ranks bg err herr).ζ) R.eventW H :=
      mul_nonneg (ha0 _) (capFactor_pos _ _ _).le
    have hpay := newtime_pay R hs bg herr hq hsafe htree P hH hhD hd hmassNt
      htrav A.D.B.hT hnN (lt_of_lt_of_le (by norm_num) ch.hB) ch.hc ch.hc1
      hshift' hheavyC hlam hchi hnu (hcompat H)
      (fun e hi hw' => hstrong hnA hm R hq hs e hi hw')
      hrareE (fun e _ t ht' => hmE.2.1 e t ht')
      (Good := Witness (ranks bg err herr).K (ranks bg err herr).g
        (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
        (eps bg err) ch.c ch.B (R.marked (ranks bg err herr).ν) R.eventW
        (R.paperWeight (ranks bg err herr) ch.c ch.B) Dseed s)
      (fun X hX => witness_size R (ranks bg err herr) hX)
    have hmul := mul_le_mul_of_nonneg_left hpay hOW
    refine hmul.trans_eq ?_
    unfold retainedCost
    ac_rfl
  · intro H t htadm
    have htr := admissible_tracks R hnN htadm
    simpa [Ustar, C10] using htr

/-- Lemma `l:goodtimes`, ordinary restrictions and the optional newtime
replacement on a single deep seed. -/
theorem l_goodtimes (bg : Background) {err CdaggerD : ℝ}
    (herr : 0 < err) (Mp : ℕ) (hCd : 2 ≤ CdaggerD) :
    ∃ ch : FixedChoice bg err herr,
      C10 ch.B bg Mp + 4 ≤ C9of ch.B bg Mp ∧
      1 ≤ C9of ch.B bg Mp ∧
      (∀ n ≥ ch.N0,
        EventualFacts bg err (C9of ch.B bg Mp) herr ch.B ch.c ch.A₀ CdaggerD n) ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
        ∀ R : Trial A, ∀ hq : R.q = qChoice bg err herr,
        ∀ hctrl : R.rankControl (ranks bg err herr) ch.c ch.B,
        ∀ hs : R.Stopped, R.traceSize →
        ∀ hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg),
        ∀ htree : R.smallTrees (kCyc bg) (dTree bg err),
        ∀ (Dseed : (Complete A.n).Subgraph) (a s : ℕ → ℝ),
        R.Cases (ranks bg err herr) ch.c ch.B (alpha bg) (k1 bg err) Dseed a s →
        ∀ (P : (Complete A.n).Subgraph → R.Prescribed Mp),
        (∀ H, CompatibleIQ R (P H)
          (iqOf R bg herr hs hq hsafe htree ch.c ch.B Dseed s H)) →
        (selectionZ (R.marked (ranks bg err herr).ν) Dseed
            (ranks bg err herr).r a
            (R.paperWeight (ranks bg err herr) ch.c ch.B) / 2 ≤
          ∑ H ∈ underlying
              (Witness (ranks bg err herr).K (ranks bg err herr).g
                (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
                (eps bg err) ch.c ch.B (R.marked (ranks bg err herr).ν)
                R.eventW (R.paperWeight (ranks bg err herr) ch.c ch.B) Dseed s),
            retainedCost (R.marked (ranks bg err herr).ν) a
                (R.N ^ (ranks bg err herr).ζ) R.eventW H *
              (timeProduct R.eventμ H).real
                (admissible H A.T R.P.sample ch.B (Marb bg Mp)
                  (pairException R (d2 bg))
                  (goodQ R bg (P H)
                    (iqOf R bg herr hs hq hsafe htree
                      ch.c ch.B Dseed s H)))) ∧
        (∀ H t, t ∈ admissible H A.T R.P.sample ch.B (Marb bg Mp)
            (pairException R (d2 bg))
            (goodQ R bg (P H)
              (iqOf R bg herr hs hq hsafe htree
                ch.c ch.B Dseed s H)) →
          stampVariation (restamp H (bins (Fin A.n) A.T R.P.sample) t) ≤
              Ustar ch.B bg Mp ∧
            Tracks H A.T t (C10 ch.B bg Mp)) ∧
        (∀ (h : PairId A.n), h ∈ Dseed.edgeSet →
          ∀ hd : R.deep (R.label h),
          R.N ^ (1 / 3 : ℝ) / (R.G.path (R.label h)).L ^ 2 ≤
              R.G.w (R.label h) →
            selectionZ (R.marked (ranks bg err herr).ν) Dseed
                (ranks bg err herr).r a
                (R.paperWeight (ranks bg err herr) ch.c ch.B) / 2 ≤
              ∑ H ∈ underlying
                  (Witness (ranks bg err herr).K (ranks bg err herr).g
                    (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
                    (eps bg err) ch.c ch.B (R.marked (ranks bg err herr).ν)
                    R.eventW (R.paperWeight (ranks bg err herr) ch.c ch.B)
                    Dseed s),
                retainedCost (R.marked (ranks bg err herr).ν) a
                    (R.N ^ (ranks bg err herr).ζ) R.eventW H *
                  (timeProduct (R.targetFamily hs hd) H).real
                    (admissible H A.T R.P.sample ch.B (Marb bg Mp)
                      (pairException R (d2 bg))
                      (fun e => if e = h then R.traverse hs hd
                        else goodQ R bg (P H)
                          (iqOf R bg herr hs hq hsafe htree
                            ch.c ch.B Dseed s H) e))) ∧
        (∀ (H : (Complete A.n).Subgraph)
            (hH : H ∈ underlying
              (Witness (ranks bg err herr).K (ranks bg err herr).g
                (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
                (eps bg err) ch.c ch.B (R.marked (ranks bg err herr).ν)
                R.eventW (R.paperWeight (ranks bg err herr) ch.c ch.B) Dseed s)),
            Nonempty (TraceCovers
              (embedEdge (syncPackageOf R bg herr hs hq hsafe htree
                ch.c ch.B Dseed s hH).X.1.sub)
              (syncPackageOf R bg herr hs hq hsafe htree
                ch.c ch.B Dseed s hH).red.trace
              (syncOf R bg herr hs hq hsafe htree ch.c ch.B Dseed s H).paths)) := by
  obtain ⟨ch, hC10, hC9, hev, hord⟩ :=
    l_goodtimes_ordinary_closed bg herr Mp hCd
  refine ⟨ch, hC10, hC9, hev, ?_⟩
  filter_upwards [hord, ch.hRetains, pairException_mass_uniform bg herr,
    strong_centre_uniform bg herr, eventually_exception_rare bg,
    eventually_heavy_const bg herr, eventually_shift_lt_block bg,
    eventually_ge_atTop 3, newtime_uniform bg herr,
    eventually_deep_scale bg] with
    n hordN hret hmass hstrong hrare hCbound hshift hn3 hnew hdeep
  intro A hnA hm R hq hctrl hs ht hsafe htree Dseed a s cases P hcompat
  obtain ⟨hsum, htr⟩ :=
    hordN hnA hm R hq hctrl hs ht hsafe htree Dseed a s cases P hcompat
  refine ⟨hsum, htr, ?_, ?_⟩
  intro h hhD hd hw
  have hN : R.N = (n : ℝ) := by
    change (A.n : ℝ) = n
    exact_mod_cast hnA
  have hnN : 3 ≤ R.N := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    simpa [hN] using this
  have hLpath : (R.G.path (R.label h)).L = Real.log R.N := rfl
  have hL6 : (R.G.path (R.label h)).L ^ 2 ≤ R.N ^ ((1 : ℝ) / 6) := by
    simpa [hLpath, hN] using hdeep.2.1
  have hsig : R.L.sigma = (testParams bg).sigma := by
    have : R.L = testParams bg := by simp [Trial.L, hq, qChoice, settings]
    rw [this]
  have hsc : R.N ^ (4 * R.L.sigma) * (R.G.path (R.label h)).L ^ 2 <
      R.N ^ ((1 : ℝ) / 3) := by
    simpa [hLpath, hN, hsig] using hdeep.2.2
  obtain ⟨hmassNt, htravInfo⟩ := hnew hnA hm R hq hs ht (R.label h) hd hw
  have htrav := traverse_not_pairException R bg hs hd hnN hL6 hsc hw htravInfo
  have hmE := hmass hnA hm R hq hs ht
  have hlow := retains_retained bg herr R ch.c ch.B (hret hnA R hctrl)
    (pairException R (d2 bg)) hmE.1 hmE.2.2.2.2 Dseed a s cases hnN
  have hL : R.L = testParams bg := by
    simp [Trial.L, hq, qChoice, settings]
  have hfix := fixed_width_bounds bg
  have hshift' : 2 * R.N ^ (d2 bg - 2 * R.L.nu) < blockLen A.T R.N := by
    have hnu : R.L.nu = nu bg := by rw [hL]; rfl
    have hT : A.T = bg.T := hm.2.1
    simpa [hN, hnu, hT] using hshift
  have hCeq : R.C = (n : ℝ) ^ ((qChoice bg err herr).κ *
      (Settings.power bg.p : ℝ)) := by
    have hp : profilePower A = bg.p := matches_profile hm
    simp [Trial.C, hq, hp, Settings.C_eq, hnA]
  have hheavyC : Real.sqrt 41 * R.C ^ 3 ≤ R.N ^ ((1 : ℝ) / 20) := by
    simpa [hCeq, hN] using hCbound
  have hlam : 2 * R.L.lam ≤ (7 : ℝ) / 10 := by
    have : R.L.lam = lam bg := by rw [hL]; rfl
    simpa [this] using hfix.1
  have hchi : 3 * R.L.chi ≤ (1 : ℝ) / 20 := by
    have : R.L.chi = chiMin bg := by rw [hL]; exact test_chi bg
    simpa [this] using hfix.2.1
  have hnu : 2 * R.L.nu ≤ (9 : ℝ) / 20 := by
    have : R.L.nu = nu bg := by rw [hL]; rfl
    simpa [this] using hfix.2.2
  have hrare' : R.N ^ (-d2 bg) ≤ (1 : ℝ) / 120 := by
    simpa [hN] using hrare
  have hrareE := pairException_rare_of_mass R hmE.2.2.1 hrare'
  have ha0 := cases_weight_nonneg R cases
  refine hlow.trans ?_
  apply Finset.sum_le_sum
  intro H hH
  have hOW : 0 ≤ outerWeight (R.marked (ranks bg err herr).ν) a
      (R.N ^ (ranks bg err herr).ζ) R.eventW H :=
    mul_nonneg (ha0 _) (capFactor_pos _ _ _).le
  have hpay := newtime_pay R hs bg herr hq hsafe htree P hH hhD hd hmassNt
    htrav A.D.B.hT hnN (lt_of_lt_of_le (by norm_num) ch.hB) ch.hc ch.hc1
    hshift' hheavyC hlam hchi hnu (hcompat H)
    (fun e hi hw' => hstrong hnA hm R hq hs e hi hw')
    hrareE (fun e _ t ht' => hmE.2.1 e t ht')
    (Good := Witness (ranks bg err herr).K (ranks bg err herr).g
      (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
      (eps bg err) ch.c ch.B (R.marked (ranks bg err herr).ν) R.eventW
      (R.paperWeight (ranks bg err herr) ch.c ch.B) Dseed s)
    (fun X hX => witness_size R (ranks bg err herr) hX)
  have hmul := mul_le_mul_of_nonneg_left hpay hOW
  refine hmul.trans_eq ?_
  unfold retainedCost
  ac_rfl
  · intro H hH
    exact (syncOf_spec R bg herr hs hq hsafe htree ch.c ch.B
      (Dseed := Dseed) (st := s) hH).2.2.2.2

end
end NewtonI.Physical
