import NewtonI.Plain.Track
import NewtonI.Tree.Terms
import CoulombR3.Section3.PlainReading

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Plain
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}

open Restoration (castPin)
open CoulombR3.Section3.Coordinates.Tree
variable {u : TreeVolume.Times q → H.verts → ℝ}

lemma rootB (p : PinLedger.Plan H) (l : List (Move H.verts))
    (m : Measurable u) (i : H.verts) :
    Measurable fun v => roots p l (Tree.pad q v) (u v) i := by
  unfold roots setRoot
  cases lock (blank p) p.M l i with
  | none => exact (measurable_pi_apply i).comp m
  | some e => exact (pad_cont q _).measurable.max measurable_const

lemma gaugeB (p : PinLedger.Plan H) (l : List (Move H.verts))
    (m : Measurable u) (i : H.verts) :
    Measurable fun v => (lay p l q v (u v)).anchor i := by
  have a (j : H.verts) : Measurable fun v =>
      time p.U p.z (Tree.pad q v) (roots p l (Tree.pad q v) (u v)) j := by
    unfold time
    split
    · exact rootB p l m _
    exact (pad_cont q _).measurable
  unfold Layout.anchor
  refine Measurable.max ?_ measurable_const
  simp only [lay,gaugeAt,CoulombR3.Section3.Coordinates.Tree.gauge]
  split
  · exact rootB p l m _
  split
  · exact (a _).max measurable_const
  exact (pad_cont q _).measurable

def lens (P : Trial A) (i : H.verts) (s : ℝ) := P.P.z (P.liveTime s) i

def capture (P : Trial A) (o : Orientation q) (use : Set (Ed q)) (v : TreeVolume.Times q)
    (L : Layout H.verts) (j : Ed q) :=
  if j.val ∈ q.order.R.edgeSet ∧ j ∉ use then
    lens (H:=H) P (o.child j) (L.anchor (o.child j)) -
      lens (H:=H) P (o.father j) (L.anchor (o.child j))
  else castPin (v j) (lens (H:=H) P (o.child j) (max (v j) 0) -
      lens (H:=H) P (o.father j) (max (v j) 0))

def imageAt (P : Trial A) (o : Orientation q) (x : H.verts) (use : Set (Ed q))
    (v : TreeVolume.Times q) (L : Layout H.verts) :=
  pack v (capture P o use v L,lens (H:=H) P x (L.anchor x))

open Pair Weights Passage
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {R : X → Trial A}
  {s : Settings} {α₀ : Arc.Parameters} {τ : X → ℝ}
variable (b : Stop.Known R s α₀)
include b

lemma lensB (i : H.verts) (mt : Measurable τ) :
    Measurable fun x => lens (H:=H) (R x) i (τ x) :=
  (measurable_pi_apply i.val).comp (b.read (b.live mt) (fun x => (R x).liveTime_mem _))

lemma imageB (p : PinLedger.Plan H) (l : List (Move H.verts))
    (o : Orientation q) (i : H.verts) (use : Set (Ed q)) (mu : Measurable u)
    {v : X → TreeVolume.Times q} (mv : Measurable v) :
    Measurable fun x => imageAt (R x) o i use (v x) (lay p l q (v x) (u (v x))) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun j => Measurable.prodMk
    ((measurable_pi_apply j).comp mv) ?_) (lensB b i ((gaugeB p l mu i).comp mv))
  dsimp only [capture]
  split
  · exact (lensB b _ ((gaugeB p l mu _).comp mv)).sub (lensB b _ ((gaugeB p l mu _).comp mv))
  let t (x : X) := v x j
  have w : Measurable t := (measurable_pi_apply j).comp mv
  have z := (lensB b (o.child j) (w.max (measurable_const (a:=0)))).sub
    (lensB b (o.father j) (w.max (measurable_const (a:=0))))
  exact (z.fst.add ((w.min (measurable_const (a:=0))).smul z.snd)).prodMk z.snd

end
end NewtonI.Plain

