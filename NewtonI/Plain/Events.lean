import NewtonI.Plain.Read
import NewtonI.Stop.Centers
import NewtonI.Plain.Marks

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

lemma isolatedB (e : Edge A.n) (L : LocalTestParams) :
    Known fun x => (R x).G.isolated L e := by
  apply Known.some
  intro j
  apply Known.both (Known.lt measurable_const (b.omega e (b.shell e j)))
  apply Known.all
  intro f
  refine Known.imp ?_ (Known.le (b.weight f)
    (measurable_const (a:=(A.n:ℝ)^(1-L.rho)*dyad j^2)))
  exact (Known.const (e.Adj f)).congr (fun x => ((R x).adj (e:=e) (f:=f)).symm)

lemma angleB (e : Edge A.n) (L : LocalTestParams) :
    Known fun x => (R x).G.angle L e :=
  (isolatedB b e L).both (Known.le (measurable_const (a:=(A.n:ℝ)^(-L.chi))) (b.depth e))

lemma startB (e : Edge A.n) : Measurable fun x => (R x).G.star e :=
  b.star e (Stop.Section.fixed MeasurableSet.univ)

lemma keyB (e : Edge A.n) (k : Cover.Key) :
    Known fun x => A.key ((R x).seed e) = k := by
  have m : Measurable (Binary.select e.l e.r) := by unfold Binary.select; fun_prop
  exact (A.key_meas.comp (m.comp b.origin)) (measurableSet_singleton k)

lemma cellB (e : PairId A.n) (k : Option Cover.Key) :
    Known fun x => cellLabel (R x) e = k := by
  rcases isEmpty_or_nonempty X with h|hz
  · unfold Known; simp [Set.eq_empty_of_isEmpty]
  let z := Classical.choice hz
  have u : Known (fun x => (R x).P.tiny ((R x).label e)) := b.tiny ((R z).label e)
  cases k with
  | none => exact u.neg.congr fun x => by simp [cellLabel]
  | some k =>
    exact (u.both (keyB b ((R z).label e) k)).congr fun x => by
      unfold cellLabel
      split <;> simp_all

lemma recordB (bg : Background) (p : PinLedger.Plan H) (d : FixedLabels p) :
    Known fun x => Records (R x) bg p d := by
  rcases isEmpty_or_nonempty X with h|hz
  · unfold Known; simp [Set.eq_empty_of_isEmpty]
  let z := Classical.choice hz
  apply Known.both
  · exact Known.each fun e _ =>
      (angleB b (edgeOf (R z) H e) (pinParam bg p.i)).iff (Known.const (e ∈ d.angular))
  exact Known.each fun e _ => cellB b (embedEdge H e) (d.keys e)

lemma marksB (bg : Background) (H : Full A.n) (F : Set (PairId A.n)) :
    Known fun x => F = marks (R x) bg H := by
  apply Known.finite (fun x => (R x).marked (nu bg)) (fun z => b.labels _ z)
  intro z
  exact ⟨_,Known.const (F = H.edgeSet ∩ ↑z),fun x h => by rw [marks,h]⟩

end
end NewtonI.Plain

