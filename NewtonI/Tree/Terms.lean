import NewtonI.Tree.Project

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

variable {G B : ℝ}
open Restoration (castPin)

structure Scheme (bg : Background) {err : ℝ} (h : 0 < err) (p : PinLedger.Plan H)
    (q : Branch H) (x : H.verts) (d : ℝ) : Prop extends Frame p q where
  sound : q.order.Sound (scaleRange bg h)
  isTree : q.tree.IsTree
  fixed : p.z x = x
  band : Restore.Band bg d
  price : q.order.π.middle ≠ none → 2*lam bg ≤ d

lemma make_scheme (a : Script P bg p l) (root : p.z x = x) (h : 0 < err)
    (d₀ : Restore.Band bg d) : Scheme bg h p (branch p l) x d :=
  ⟨frame a,sound h a,(frame a).isTree a.valid,root,d₀,fun a => (a rfl).elim⟩

lemma Scheme.rows (a : Scheme bg h₀ p q x d) : Nonempty (TreeVolume.Rows q x) :=
  TreeVolume.rows a.sound a.below a.isTree (by rw [a.root,a.fixed])

abbrev lay (p : PinLedger.Plan H) (l : List (Move H.verts)) (q : Branch H)
    (v : Times q) (t₀ : H.verts → ℝ) := gaugeAt p l (pad q v) t₀

def actual (o : Orientation q) (v : Times q) (P : Trial A) (e : Ed q) :=
  Restore.segment P (o.child e).val (o.father e).val (v e)

def anchorsFit (o : Orientation q) (use : Set (Ed q)) (v : Times q) (L : Layout H.verts) :=
  ∀ e ∈ use, e.val ∈ q.order.R.edgeSet → L.anchor (o.child e) = max (v e) 0

def pointAt (P : Trial A) (i j : H.verts) (t : ℝ) := P.P.z t i - P.P.z t j

def pinData (o : Orientation q) (use : Set (Ed q)) (v : Times q) (L : Layout H.verts)
    (P : Trial A) (e : Ed q) :=
  if e.val ∈ q.order.R.edgeSet ∧ e ∉ use then
    pointAt (H:=H) P (o.child e) (o.father e) (L.anchor (o.child e))
  else actual o v P e

structure MatchesPins (o : Orientation q) (x : H.verts) (use : Set (Ed q)) (v : Times q)
    (L : Layout H.verts) (s : ℝ) (P : Trial A) (y : Phases (Ed q) × PhasePoint) : Prop where
  root : y.2 = P.P.z (L.anchor x) x
  kept : ∀ e, e.val ∈ q.order.forest.edgeSet → y.1 e = pinData o use v L P e
  free : ∀ e, lost q e → cell s (y.1 e) = cell s (actual o v P e)

def CellsOf (o : Orientation q) (r : TreeVolume.Rows q x) (s : ℝ) (v : Times q) (P : Trial A)
    (j : Extra q x → Cell) := ∀ i, cell s (actual o v P (r.bridge i)) = j i

structure PartialPins (o : Orientation q) (r : TreeVolume.Rows q x) (v : Times q)
    (L : Layout H.verts) (s : ℝ) (P : Trial A) (y : Phases H.verts) : Prop where
  equal : ∀ j, firm q x j → y j = Restore.observed P L j
  apart : ∀ i : Extra q x, cell s (y i.val) = cell s (actual o v P (r.bridge i))

lemma negate (P : Trial A) (i j : Fin A.n) (t : ℝ) :
    Restore.segment P j i t = -Restore.segment P i j t := by
  unfold Restore.segment
  rw [← neg_sub]
  simp [castPin,add_comm]
  rw [←smul_neg,neg_sub]

lemma near (g : Scheme bg h₀ p q x d) (sp : 0 < s)
    (a : CellsOf o r s v P j) (b : CellsOf o r s v Q j) :
    Restore.Close P Q p (pad q v) (2*s) := by
  intro y z m f
  let e : Ed q := ⟨s(y,z),by rw [g.tree]; exact m⟩
  have le : lost q e := by rw [lost,g.forest]; exact f
  obtain ⟨i,t⟩ := r.surj g.sound e le
  have ne := cell_near sp ((a i).trans (b i).symm)
  rw [t] at ne
  have te : pad q v s(y.val,z.val) = v e := pad_at v e
  rw [te]
  unfold actual at ne
  rcases Sym2.eq_iff.mp (show s(y,z) = s(o.child e,o.father e) from o.names e) with
    ⟨y₀,z₀⟩|⟨y₀,z₀⟩
  · rw [y₀,z₀]; exact ne
  rw [y₀,z₀,negate P,negate Q,neg_sub_neg,norm_sub_rev]; exact ne
end
end NewtonI.Tree

