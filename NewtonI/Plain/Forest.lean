import NewtonI.Count.Chord
import CoulombR3.Section3.PlainTicket
import CoulombR3.Section2.ReduceIndexed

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

lemma tree_free (a : p.Valid bg P) (f : Frame p q) (t : H.coe.IsTree) :
    TreeVolume.bridges q = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,free⟩ := a
  have z := free t
  unfold TreeVolume.bridges
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e m
  apply (Finset.mem_filter.mp m).2
  rw [f.forest,PinLedger.Plan.U,edgeSet_deleteEdges]
  exact ⟨edgeSet_mono f.within e.property,by simp [z]⟩

end
end NewtonI.Plain


