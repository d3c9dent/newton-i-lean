import NewtonI.Tree.Decode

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
variable {S : Set (Phases H.verts)} {pay price : Phases H.verts → ℝ≥0∞}
  {g : Phases (Ed q) × PhasePoint → ℝ≥0∞}

structure SceneData (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ G B : ℝ)
    (p : PinLedger.Plan H) (l : List (Move H.verts)) (q : Branch H) (v : Times q)
    (t₀ : H.verts → ℝ) (w : FixedLabels p) : Prop where
  ready : Ready P ch Mp C₀ p l (pad q v) t₀
  records : Records P bg p w
  cover : q.order.π.middle = none → covered l = p.L.toFinset
  bulk : (∃ e, lost q e) → P.BulkBounds G B

lemma SceneData.fit (a : SceneData P ch Mp C₀ G B p l q v t₀ w) : (lay p l q v t₀).Fits P.P.s :=
  fun i => (a.ready.fits a.ready i).trans (min_le_left ..)

def lengthLoss (bg : Background) (Mp : ℕ) (B : ℝ) :=
  Restore.coefficient bg (trackCost bg Mp B) 2

def rad (H : Full A.n) (d : ℝ) := Restore.coarse A.n d

def spreadLoss (bg : Background) (Mp : ℕ) (B : ℝ) :=
  2 * cubeFee (2*(Gcut bg)) (lengthLoss bg Mp B)

lemma diameter (c : Scheme bg h₀ p q x d) (h : Restore.Equipped bg ch Mp C₀ A.n)
    (m : Matches bg A A.n) (a : SceneData P ch Mp C₀ G B p l q v t₀ w)
    (b : SceneData Q ch Mp C₀ G B p l q v t₀ w)
    (j₀ : P.P.x = fill a₀ z₀) (j₁ : Q.P.x = fill a₀ z₁)
    (eq : (TreeVolume.split q x (NewtonI.Coordinates.measure (lay p l q v t₀) a₀ z₀)).1 =
      (TreeVolume.split q x (NewtonI.Coordinates.measure (lay p l q v t₀) a₀ z₁)).1)
    (left : CellsOf o r (rad H d) v P j) (right : CellsOf o r (rad H d) v Q j) :
    ‖(TreeVolume.split q x (NewtonI.Coordinates.measure (lay p l q v t₀) a₀ z₀)).2 -
      (TreeVolume.split q x (NewtonI.Coordinates.measure (lay p l q v t₀) a₀ z₁)).2‖ ≤
      lengthLoss bg Mp ch.B * rad H d := by
  have pos : 0 < rad H d := Real.rpow_pos_of_pos P.nn _
  have np : 0 ≤ lengthLoss bg Mp ch.B := (Restore.coeff_pos bg _ (by norm_num : (0:ℝ) ≤ 2)).le
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg np pos.le)).mpr
  intro i
  have free : ∃ e, lost q e := ⟨r.bridge i,r.bridge_off c.sound i⟩
  have read : Restore.ReadSame P Q (lay p l q v t₀) x := by
    intro k mk
    rw [← Restore.read_eq j₀ a.fit,← Restore.read_eq j₁ b.fit]
    rw [lay,c.parent] at mk
    exact congrFun eq (⟨_,mk⟩ : TreeVolume.Fixed q x)
  have near₀ := near c pos left right
  have ctrl := (Restore.p_restore h m a.ready b.ready a.records b.records
    ⟨G,B,a.bulk free,b.bulk free⟩ c.band
    ((em (q.order.π.middle = none)).imp a.cover c.price) c.fixed read (by norm_num : (0:ℝ) ≤ 2) near₀).1
  have rt : q.order.blank.parent i = none := not_not.mp (not_or.mp i.property).2
  let L := lay p l q v t₀
  have w₀ := ctrl i.val i.val.property (L.anchor i)
    ⟨le_max_right ..,a.ready.fits b.ready i⟩
  change ‖NewtonI.Coordinates.measure (lay p l q v t₀) a₀ z₀ i.val -
    NewtonI.Coordinates.measure (lay p l q v t₀) a₀ z₁ i.val‖ ≤ _
  rw [Restore.read_eq j₀ a.fit,Restore.read_eq j₁ b.fit,root_phase c a.ready _ rt,
    root_phase c b.ready _ rt,Prod.norm_def]
  exact max_le ((le_add_of_nonneg_right (norm_nonneg _)).trans w₀)
    ((le_add_of_nonneg_left (norm_nonneg _)).trans w₀)
end
end NewtonI.Tree

