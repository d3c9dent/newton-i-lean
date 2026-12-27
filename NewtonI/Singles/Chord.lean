import NewtonI.Singles.Visible
import NewtonI.Single.Tariff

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
open Coarse
open FirstEquality (power)
variable {Z : Pattern t.q → Set (TreeVolume.Config (Ed t.q))}
variable (b : Plate ch Mp C₀ C a δ t d h u Q Z)

lemma dial_measurable (t : Entry bg h₀ g H) : Measurable (dial t) := by
  have obs : Measurable (observedTimes (q:=t.q)) :=
    by
      apply measurable_pi_lambda
      intro i
      exact measurable_fst.comp (measurable_pi_apply i)
  exact (gaugeB (q:=t.q) (decode t) (moves t)
    (measurable_const (a:=fun _ => (0:ℝ))) t.x).comp obs

include b
lemma Plate.chord (tube : Coarse.Single.TubeBudget bg err)
    (alone : tags t ⊆ {h}) (pos : 0 < (omitted t.q).card) (r : Pattern t.q) :
    lawAt Q ch a δ t h u (Z r) ≤
      Coarse.price (fixedMass ch a) 0 A.n H.edgeSet.ncard 1 0 *
      Tree.laws (feesAt Q ch a δ t h u) h univ := by
  obtain ⟨S,hu,⟨i⟩⟩ := b.stage
  obtain ⟨e,m⟩ := Finset.card_pos.mp (pos.trans_eq (card_chords t.q).symm)
  induction e using Sym2.inductionOn with
  | _ y z =>
    let o := fromPin t h
    let c := fun v => (plainLayout t v).anchor (o.child h)
    refine Coarse.Single.charged (schemeOf (t:=t) b.band) i b.cal b.matched hu
      (fromPin_away t h) tube (.modified Q b.records h (mode u) b.control b.price b.same)
      alone (dial_measurable t) (b.flags r) (l:=moves t) (use:=∅) (cl:=c) (σ:=r)
      (a₁:=y) (b₁:=z) ?_ (mem_chords.mp m).1 (mem_chords.mp m).2
    intro v w hw
    obtain ⟨P,ev⟩ := b.scene _ _ hw
    have p := ev.flag.1
    have test := p.visible_chord b.matched b.cal.toTuned ev.us.toPrefixOK m
    exact ⟨P,_,ev.seen,ev.flag.2.1,ev.flag.spec ev.us.stop,rfl,live_edge test,
      fun _ => cycle_checked o (observedTimes v) test
        (fun i _ => edgeException_point _ _ (p.good i))⟩

end
end NewtonI.Singles

