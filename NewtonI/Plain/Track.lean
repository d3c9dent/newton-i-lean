import NewtonI.Plain.Windows
import NewtonI.Tree.Project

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

open Restoration (linkAt)

lemma pad_cont (q : Branch H) (e : PairId A.n) :
    Continuous fun v => pad q v e := by
  by_cases m : e ∈ Set.range (TreeVolume.label q)
  · obtain ⟨i,rfl⟩ := m
    simp_rw [pad_at]
    exact continuous_apply _
  simp only [Tree.pad,Function.extend_apply' _ _ _ m]
  exact continuous_const

lemma track_closed (q : Branch H) (U : ℝ) :
    IsClosed {v | TrackTree q A.T (pad q v) U} := by
  simp only [TrackTree,ofPred_forall]
  refine isClosed_iInter (fun k => isClosed_iInter fun y =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le ?_ continuous_const)
  have c (i) : Continuous fun v => clock H (pad q v) (linkAt y i) :=
    (pad_cont q _).max continuous_const
  exact continuous_finsetSum _ fun i _ => ((c i).sub (c (i+1))).abs

open Pair Weights Passage
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {R : X → Trial A}
  {s : Settings} {α₀ : Arc.Parameters} {τ : X → ℝ}
variable (b : Stop.Known R s α₀)
include b

lemma angularB (e : Edge A.n) : Known fun x => (R x).G.angle (R x).L e := by
  simp only [Trial.L,b.settings]
  exact angleB b e s.test

lemma midB (e : Edge A.n) (m : Measurable τ) :
    Known fun x => ¬ (R x).G.isolated (R x).L e →
      (R x).G.star e ≤ (R x).N ^ (-(R x).L.a / 2) → τ x ∈ (R x).interquartile e := by
  apply (iso b e).neg.imp
  apply Known.imp
  · simp only [Trial.L,b.settings]
    exact Known.le (startB b e) (measurable_const (a:=(A.n:ℝ)^(-s.test.a/2)))
  exact (Known.le (b.quant e (measurable_const (a:=1/4))) m).both
    (Known.le m (b.quant e (measurable_const (a:=3/4))))

lemma forestTimeB (e : Edge A.n) (bg : Background) (m : Measurable τ) :
    Known fun x => (R x).ForestTime bg e (τ x) := by
  have k : Known fun x => (R x).G.star e ≤ (R x).N ^ (-(R x).L.a / 2) := by
    simp only [Trial.L,b.settings]
    exact Known.le (startB b e) (measurable_const (a:=(A.n:ℝ)^(-s.test.a/2)))
  exact (edgeB b e (d2 bg) m).neg.either ((spanTime b e m).both ((speedB b e m).neg.both k))

lemma onTreeB (bg : Background) (p : PinLedger.Plan H) (q : Branch H) (U : ℝ)
    {v : X → TreeVolume.Times q} (m : Measurable v) :
    Known fun x => OnTree (R x) bg p q (v x) U := by
  rcases isEmpty_or_nonempty X with h|h
  · unfold Known; simp [Set.eq_empty_of_isEmpty]
  let z := Classical.choice h
  have w (e : PairId A.n) : Measurable fun x => pad q (v x) e := (pad_cont q e).measurable.comp m
  have s₁ := Known.all (fun i : Ed q =>
    spanTime b ((R z).label (TreeVolume.label q i)) ((measurable_pi_apply i).comp m))
  have s₂ := Known.each (c:=fun i => i ∈ p.U.edgeSet) (fun i _ =>
    forestTimeB b (edgeOf (R z) H i) bg (w (embedEdge H i)))
  have sp := Known.each (c:=fun i => i ∈ p.paths) (fun i _ =>
    (edgeB b (edgeOf (R z) H i) (d2 bg) (w (embedEdge H i))).neg)
  have s₃ := Known.each (c:=fun i => i ∈ p.U.edgeSet) (fun i _ =>
    (angularB b (edgeOf (R z) H i)).imp (Known.le
      (((w (embedEdge H i)).max (measurable_const (a:=0))).sub (b.minimumTime (edgeOf (R z) H i))).abs
      ((measurable_const (a:=A.b^centrePow bg)).mul (widthB b (edgeOf (R z) H i)))))
  have s₄ := Known.each (c:=fun i => i ∈ p.paths) (fun i _ =>
    midB b (edgeOf (R z) H i) (w (embedEdge H i)))
  have s₅ : Known fun x => TrackTree q A.T (pad q (v x)) U :=
    (track_closed q U).measurableSet.preimage m
  exact (s₁.both (s₂.both (sp.both (s₃.both (s₄.both s₅))))).congr fun _ =>
    ⟨fun ⟨a,b,p,c,d,e⟩ => ⟨a,b,p,c,d,e⟩,fun t => ⟨t.span,t.ok,t.path,t.centre,t.mid,t.tracks⟩⟩

end
end NewtonI.Plain


