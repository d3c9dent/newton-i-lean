import NewtonI.Plain.Recheck
import NewtonI.Stop.Charges
import CoulombR3.Section3.PlainCases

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

open Pair Weights Passage
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {R : X → Trial A}
  {s : Settings} {α₀ : Arc.Parameters} {τ : X → ℝ}
variable (b : Stop.Known R s α₀)
include b

lemma minScale (e : PairId A.n) : Measurable fun x => (R x).pinQ e := by
  rcases isEmpty_or_nonempty X with h|h
  · exact measurable_of_empty _
  exact b.scale ((R (Classical.choice h)).label e)

lemma gapB (p : PinLedger.Plan H) (bg : Background) :
    Known fun x => Pins.Gap H (R x).pinQ (R x).N (pinLevels bg) p.i := by
  apply Known.each
  intro e _
  exact (Known.le (minScale b e)
    (measurable_const (a:=Pins.upper (A.n:ℝ) (pinLevels bg) (p.i+1)))).either
      (Known.le (measurable_const (a:=Pins.upper (A.n:ℝ) (pinLevels bg) p.i)) (minScale b e))

lemma graphB (p : PinLedger.Plan H) (r : ℝ) :
    Known fun x => p.M = pinPairs (R x) H r := by
  have e : Known fun x => ∀ i j : H.verts, p.M.Adj i j ↔ (pinPairs (R x) H r).Adj i j := by
    refine Known.all fun i => Known.all fun j => (Known.const _).iff ?_
    exact (Known.const (i ≠ j)).both ((Known.const (s(i.val,j.val) ∈ H.edgeSet)).both
      (Known.le (minScale b s(i.val,j.val)) (measurable_const (a:=(A.n:ℝ)^(-(1/3:ℝ)+r)))))
  exact e.congr fun _ => ⟨fun h => SimpleGraph.ext (funext fun i => funext fun j => propext (h i j)),fun h i j => by rw [h]⟩

lemma spanB (H : Full A.n) (C : Finset (Sym2 H.verts)) (z : C.Nonempty) :
    Measurable fun x => cycleSpan (clocks (R x) H) C z := by
  have m (i : Sym2 H.verts) (v : ℝ) : Measurable fun x => clocks (R x) H i v :=
    b.labelQ (embedEdge H i) v
  unfold cycleSpan cycleRight cycleLeft
  apply Measurable.sub
  · apply measurable_of_Iic
    intro a
    exact (Known.each fun i _ => Known.le (m i (3/4)) (measurable_const (a:=a))).congr
      (l:=fun x => cycleRight (clocks (R x) H) C z ≤ a)
      (fun _ => (Finset.sup'_le_iff z _).symm)
  apply measurable_of_Ici
  intro a
  exact (Known.each fun i _ => Known.le (measurable_const (a:=a)) (m i (1/4))).congr
    (l:=fun x => a ≤ cycleLeft (clocks (R x) H) C z)
    (fun _ => (Finset.le_inf'_iff z _).symm)

end
end NewtonI.Plain

