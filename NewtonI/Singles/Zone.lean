import NewtonI.Singles.Signals
import NewtonI.Singles.Keep

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Singles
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
open Pair Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {t : Entry bg h₀ g H} {d : Badge A t} {h : Ed t.q} {u : Levels A.n}
  {x : TreeVolume.Times t.q} {Y : Type} [MeasurableSpace Y] {R : Y → Trial A} {q₀ : Settings}

structure Zone (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (t : Entry bg h₀ g H) (d : Badge A t) (h : Ed t.q) (u : Levels A.n)
    (x : TreeVolume.Times t.q) : Prop extends
    Region P ch Mp (dimer (physicalEdge P t.q h)) (tiltFloor P bg) t d x where
  inside : h.val ∈ t.q.order.forest.edgeSet
  check : Gate P t.q h (df bg err) u

variable (b : Stop.Known R q₀ σ)
include b

lemma gateB (q : Branch H) (i : Ed q) (δ : ℝ) (u : Levels A.n) :
    Known fun x => Gate (R x) q i δ u := by
  rcases isEmpty_or_nonempty Y with t|t
  · unfold Known; simp [Set.eq_empty_of_isEmpty]
  let e := physicalEdge (R (Classical.choice t)) q i
  cases u with
  | none => exact b.tiny e
  | some j =>
    have w : Known fun x => (R x).passing e :=
      (iso b e).both (Known.neg (s:=fun x => (R x).P.tiny e) (b.tiny e))
    have c := Known.lt (measurable_const (a:=(A.n:ℝ)^(-(7:ℝ)/25))) (b.scale e)
    have a := Known.eq (b.depth e) (measurable_const (a:=(A.n:ℝ)^δ))
    have r := Known.le (measurable_const (a:=dyad j/2)) (b.scale e)
    have y := Known.le (b.scale e) (measurable_const (a:=dyad j))
    exact (w.both (c.both (a.both (r.both (y.both (Known.const (0 ≤ δ))))))).congr
      (fun _ => ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,
        fun k => ⟨k.passing,k.above,k.value,k.low,k.high,k.positive⟩⟩)

lemma zoneB (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (t : Entry bg h₀ g H) (d : Badge A t) (h : Ed t.q) (u : Levels A.n)
    {v : Y → TreeVolume.Times t.q} (m : Measurable v) :
    Known fun x => Zone (R x) ch Mp t d h u (v x) := by
  rcases isEmpty_or_nonempty Y with y|y
  · unfold Known; simp [Set.eq_empty_of_isEmpty]
  let P := R (Classical.choice y)
  have z := regionB b ch Mp (dimer (physicalEdge P t.q h)) (tiltFloor P bg) t d m
  exact (z.both ((Known.const (h.val ∈ t.q.order.forest.edgeSet)).both
    (gateB b t.q h (df bg err) u))).congr
    (fun _ => ⟨fun ⟨w,a,f⟩ => ⟨w,a,f⟩,fun k => ⟨k.toRegion,k.inside,k.check⟩⟩)

end
end NewtonI.Singles
