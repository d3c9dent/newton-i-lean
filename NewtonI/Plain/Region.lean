import NewtonI.Plain.Track
import NewtonI.Plain.Stamp
import NewtonI.Plain.Badge
import NewtonI.Plain.Signals
import CoulombR3.Section3.PlainSelectionB
import NewtonI.Stop.Conditions
import NewtonI.Coarse.Forecast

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

variable {t : Entry bg h₀ g H} {d : Badge A t} {D₀ : Full A.n} {f₀ : ℕ → ℝ}

/-- A concrete event on a history and the times retained on the tree. -/
structure Region (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (D₀ : Full A.n) (f₀ : ℕ → ℝ) (t : Entry bg h₀ g H) (d : Badge A t)
    (v : TreeVolume.Times t.q) : Prop where
  witness : H ∈ Pins.underlying (Good P bg h₀ ch.c ch.B D₀ f₀)
  script : Script P bg (decode t) (moves t)
  dist : t.F = marks P bg H
  stamp : Records P bg (decode t) (book t d)
  clock : OnTree P bg (decode t) t.q v (baseTrack bg Mp ch.B)
  bins : Stamped t.q P.P.sample (Pins.variationCap ch.B (clockBudget bg Mp)) v
  centered : Coarse.Centered P bg (q:=t.q) v
  good : ∀ i : Ed t.q, v i ∉ pairException P (d2 bg) (TreeVolume.label t.q i)

open Pair Weights Passage
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {R : X → Trial A}
  {s : Settings} {α₀ : Arc.Parameters} {τ : X → ℝ}
variable (b : Stop.Known R s α₀)
include b

lemma witnessMeas (ch : FixedChoice bg err h₀) (D₀ : Full A.n) (f₀ : ℕ → ℝ) (H : Full A.n) :
    Known fun x => H ∈ Pins.underlying (Good (R x) bg h₀ ch.c ch.B D₀ f₀) := by
  let L := ranks bg err h₀
  refine witnessB (N:=(A.n:ℝ)) (fun x => (R x).marked L.ν) (fun x => (R x).eventW)
    (fun x => (R x).paperWeight L ch.c ch.B) (fun J => b.paper L _ _ J) ?_
    (fun e _ => b.labelW e) L.K L.g L.r L.δ (alpha bg) (eps bg err) ch.c ch.B D₀ H f₀
  intro j
  exact Known.finite (fun x => (R x).marked L.ν) (fun z => b.labels _ z)
    (fun z => ⟨_,Known.const (j ∈ z), fun x h => by rw [h]⟩)

lemma regionB (ch : FixedChoice bg err h₀) (Mp : ℕ) (D₀ : Full A.n) (f₀ : ℕ → ℝ)
    (t : Entry bg h₀ g H) (d : Badge A t) {v : X → TreeVolume.Times t.q} (m : Measurable v) :
    Known fun x => Region (R x) ch Mp D₀ f₀ t d (v x) := by
  rcases isEmpty_or_nonempty X with h|h
  · unfold Known; simp [Set.eq_empty_of_isEmpty]
  let z := Classical.choice h
  have a := witnessMeas b ch D₀ f₀ H
  have r := scriptB b bg (decode t) (moves t)
  have s := marksB b bg H t.F
  have k := recordB b bg (decode t) (book t d)
  have c := onTreeB b bg (decode t) t.q (baseTrack bg Mp ch.B) m
  have c₁ := stampedB m (R z).P.sample (Pins.variationCap ch.B (clockBudget bg Mp))
  have j : Known fun x => Coarse.Centered (R x) bg (q:=t.q) (v x) := by
    apply Known.all
    intro i
    let e := physicalEdge (R z) t.q i
    exact (Known.lt (measurable_const (a:=Coarse.threshold A.n)) (b.weight e)).imp
      (Known.le (((measurable_pi_apply i).comp m).sub (b.minimumTime e)).abs
        ((measurable_const (a:=Predict.slack bg A)).mul (widthB b e)))
  have y := Known.all fun i : Ed t.q =>
    (edgeB b ((R z).label (TreeVolume.label t.q i)) (d2 bg) ((measurable_pi_apply i).comp m)).neg
  exact (a.both (r.both (s.both (k.both (c.both (c₁.both (j.both y))))))).congr fun _ =>
    ⟨fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩,
      fun u => ⟨u.witness,u.script,u.dist,u.stamp,u.clock,u.bins,u.centered,u.good⟩⟩

end
end NewtonI.Plain


