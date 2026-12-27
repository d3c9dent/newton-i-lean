import NewtonI.Tree.Clocks

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Tree
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 95000
open NewtonI.Particles Physical Physical.Trial
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open CoulombR3.Section3.Coordinates.Range
open Sync Reduction.Blocks Replay TreeVolume
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d s C : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {r : TreeVolume.Rows q x} {use : Set (Ed q)}
  {j : Extra q x → Cell} {a₀ : CoulombR3.Section2.Particles.State A.n}
  {z₀ z₁ : Phases H.verts} {w : FixedLabels p}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
attribute [local instance high] Replay.liveEq

/-- No choice of times on discarded edges is required. The padding in
this statement is fixed by the tree coordinates. -/
structure OnTree (P : Trial A) (bg : Background) (p : PinLedger.Plan H)
    (q : Branch H) (v : Times q) (U : ℝ) : Prop where
  span : ∀ e : Ed q, v e ∈ edgeSupport P (P.label (TreeVolume.label q e))
  ok : ∀ f ∈ p.U.edgeSet, P.ForestTime bg (edgeOf P H f) (pad q v (embedEdge H f))
  path : ∀ f ∈ p.paths, pad q v (embedEdge H f) ∉ pairException P (d2 bg) (embedEdge H f)
  centre : ∀ f ∈ p.U.edgeSet, P.G.angle P.L (edgeOf P H f) →
    |clock H (pad q v) f - P.G.τ (edgeOf P H f)| ≤ A.b ^ centrePow bg * P.G.h (edgeOf P H f)
  mid : ∀ f ∈ p.paths, ¬ P.G.isolated P.L (edgeOf P H f) →
    P.G.star (edgeOf P H f) ≤ P.N ^ (-P.L.a/2) →
    pad q v (embedEdge H f) ∈ P.interquartile (edgeOf P H f)
  tracks : TrackTree q A.T (pad q v) U

lemma in_forest (h : p.Valid bg P) {e} (m : e ∈ p.paths) : e ∈ p.U.edgeSet := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,a,_⟩ := h
  exact a m

theorem OnTree.atTime {U : ℝ} (w : OnTree P bg p q v U) (h : p.Valid bg P) :
    AtTime P bg H p (pad q v) := by
  refine ⟨?_,w.ok,w.centre,w.path,w.mid⟩
  intro e _
  by_cases m : e ∈ Set.range (TreeVolume.label q)
  · obtain ⟨j,rfl⟩ := m
    rw [pad_at]; exact w.span j
  rw [pad,Function.extend_apply' _ _ _ m]
  exact ⟨neg_nonpos.mpr (P.G.path _).dd.le,(P.G.path _).origin⟩

lemma on_tree (f : Frame p q) (valid : p.Valid bg P) (a : AtTime P bg H p u)
    {U : ℝ} (tr : Pins.Tracks H A.T u U) :
    OnTree P bg p q (project q u) U := by
  have eq (e : Sym2 H.verts) (m : e ∈ p.U.edgeSet) :
      pad q (project q u) (embedEdge H e) = u (embedEdge H e) :=
    pad_kept u (edgeSet_mono f.below (by rw [f.forest]; exact m))
  refine ⟨fun e => a.span _ (embed_mem_edgeSet (edgeSet_mono f.within e.property)),?_,?_,?_,?_,?_⟩
  · intro e m; rw [eq e m]; exact a.ok e m
  · intro e m; rw [eq e (in_forest valid m)]; exact a.path e m
  · intro e m ha; rw [clock,eq e m]; exact a.centre e m ha
  · intro e m; rw [eq e (in_forest valid m)]; exact a.mid e m
  intro k v inj ad
  apply le_trans _ (tr k (fun i => (v i).val) (fun _ hi _ hj b => inj hi hj (Subtype.ext b))
    (fun i hi => f.within (ad i hi)))
  refine le_of_eq (Finset.sum_congr rfl fun i hi => ?_)
  have hi := Finset.mem_range.mp hi
  simp only [clock,Restoration.linkAt]
  rw [pad_kept u (show s(v i,v (i+1)) ∈ q.tree.edgeSet from ad i (by omega)),
    pad_kept u (show s(v (i+1),v (i+1+1)) ∈ q.tree.edgeSet from ad (i+1) (by omega))]
  rfl

lemma tree_ready (a : NewtonI.Coordinates.Chosen P ch C₀ H) (r : Playback P bg p l)
    (f : Frame p q) (x : H.verts) (test : P.G.Tests (pinParam bg p.i))
    (clock : OnTree P bg p q v (baseTrack bg Mp ch.B))
    (root : ∀ y, p.z y = y → t₀ y ∈ Icc 0 P.P.s) :
    Ready P ch Mp C₀ p l (pad q v) t₀ := by
  have h := clock.atTime r.valid
  exact ⟨a,r,test,h,tree_to_all f r.valid x clock.tracks
    (fun _ m => (h.span _ m).2.trans P.P.duration),root⟩

lemma project_ready (a : NewtonI.Coordinates.Chosen P ch C₀ H)
    (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (r : Script P bg p l) (x : H.verts) (test : P.G.Tests (pinParam bg p.i))
    (pr : P.Prescribed Mp) (g : InWindow P a.stop bg ch.B p pr u)
    (root : ∀ y, p.z y = y → t₀ y ∈ Icc 0 P.P.s) :
    let q := branch p l
    Ready P ch Mp C₀ p l (pad q (project q u)) t₀ ∧ Records P bg p (labels P bg p) := by
  obtain ⟨b,c⟩ := admit_ready a s m r test pr g root
  have hu : Pins.Tracks H A.T u (baseTrack bg Mp ch.B) := by
    rcases g with g|⟨_,_,g⟩ <;> exact g.2.2
  exact ⟨tree_ready a r.play (frame r) x test (on_tree (frame r) r.valid b.atTime hu) root,c⟩
end
end NewtonI.Tree



