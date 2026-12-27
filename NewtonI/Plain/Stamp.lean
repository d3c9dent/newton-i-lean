import NewtonI.Plain.Track
import CoulombR3.Section3.PlainTags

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

abbrev treeBins (q : Branch H) (p : 3 ≤ (A.n:ℝ)) (v : TreeVolume.Times q) :
    Counting.Tags q.tree (blockCount A.n) := fun i => wordBin A.T p (v i)

def Stamped (q : Branch H) (p : 3 ≤ (A.n:ℝ)) (L : ℝ) (v : TreeVolume.Times q) :=
  treeBins q p v ∈ Counting.feasible q.tree (blockCount A.n) L

lemma time_transfer (s : q.tree ≤ H.coe) (p : 3 ≤ (A.n:ℝ)) (u : Pins.Times A.n) :
    stampVariation (Counting.tagged q.tree (treeBins q p (project q u))) ≤
      stampVariation (Pins.restamp H (Pins.bins _ A.T p) u) := by
  refine stamp_inclusion (f:=Subtype.val) Subtype.val_injective (fun _ _ a => s a) ?_
  intro x y a
  have l : s(x,y) ∈ q.tree.edgeSet := a
  have g : s(x.val,y.val) ∈ H.edgeSet := s a
  simp only [Counting.tagged,l,↓reduceDIte,Pins.restamp,g,↓reduceIte]
  rfl

lemma stampedB {X : Type} [MeasurableSpace X] {v : X → TreeVolume.Times q} (m : Measurable v)
    (p : 3 ≤ (A.n:ℝ)) (L : ℝ) : Known fun x => Stamped q p L (v x) := by
  refine Known.finite (fun x => treeBins q p (v x)) ?_ ?_
  · intro d
    refine (Known.all (f:=fun i x => treeBins q p (v x) i = d i) ?_).congr
      (fun _ => funext_iff.symm)
    intro i
    exact (Pins.bins_meas A.D.B.hT p (TreeVolume.label q i) (d i)).preimage ((measurable_pi_apply i).comp m)
  exact fun d => ⟨_,Known.const (d ∈ Counting.feasible q.tree (blockCount A.n) L),
    fun x h => by rw [Stamped,h]⟩

end
end NewtonI.Plain
