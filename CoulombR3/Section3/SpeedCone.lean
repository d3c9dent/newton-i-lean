import CoulombR3.Section3.SpeedBranch
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {epoch : (V → RoughPin) → ℝ} {E : Set (Config V)}

structure Timed (epoch : (V → RoughPin) → ℝ) : Prop where
  meas : Measurable epoch
  same : ∀ p p' : V → RoughPin, (∀ j, (p j).1 = (p' j).1) → epoch p = epoch p'

def cone (B : ExtendedBackground) (L : RoughSpatialField) (tree : G.IsTree) (o u y : V)
    (epoch : (V → RoughPin) → ℝ) (R : ℝ) :=
  {v : Config V | ‖smooth B L tree o v.1 (epoch v.1) v.2 y -
    smooth B L tree o v.1 (epoch v.1) v.2 u‖ ≤ R}

lemma cone_meas (e : Timed epoch) : MeasurableSet (cone B L tree o u y epoch R) := by
  have h : Measurable fun p : Config V => start B L (epoch p.1) p.2 := by
    refine L.pulse_flow_measurable (g:=fun _ : Config V => fun _ => 0)
      measurable_const (fun _ => integrableOn_zero) ?_ measurable_const
      (fun p => (rootTime B (epoch p.1)).property) (fun _ => Kick.zero B) measurable_snd
    exact (continuous_subtypeVal.comp continuous_projIcc).measurable.comp (e.meas.comp measurable_fst)
  have m (v : V) : Measurable fun p : Config V => smooth B L tree o p.1 (epoch p.1) p.2 v :=
    roughArrayForest_phase_measurable G tree o (still B V) L (Kick.zero B) ∅
      Prod.fst (fun p _ => start B L (epoch p.1) p.2)
      (fun i => (measurable_pi_apply i).comp measurable_fst) (fun _ => h) v
  exact measurableSet_le ((m y).sub (m u)).norm measurable_const

lemma cone_ball (e : Timed epoch) (d : G.dist o u ≤ G.dist o y) (ne : u ≠ y)
    (ht : t ∈ Kick.span B) (x : R3) (p : V → RoughPin) (z : PhasePoint)
    {w w' : R3}
    (m : (update p y (t,x,w), z) ∈ cone B L tree o u y epoch R)
    (m' : (update p y (t,x,w'), z) ∈ cone B L tree o u y epoch R) :
    ‖w-w'‖ ≤ gain B L * (2*R) := by
  have a : epoch (update p y (t,x,w)) = epoch (update p y (t,x,w')) := by
    apply e.same
    intro i
    by_cases hi : i=y
    · simp [hi]
    rw [update_of_ne hi,update_of_ne hi]
  simp only [cone,mem_ofPred_eq,a,flat (p:=p) (cannot tree d ne)] at m m'
  exact diameter d ne ht x w w' m m'

def ballFee (B : ExtendedBackground) (L : RoughSpatialField) (R : ℝ) :=
  ENNReal.ofReal (257*unitBallVolumeR3*(gain B L*(2*R))^2)

lemma slice (e : Timed epoch) (d : G.dist o u ≤ G.dist o y) (ne : u ≠ y)
    (ht : t ∈ Kick.span B) (x : R3) (p : V → RoughPin) (z : PhasePoint)
    (hr : 0 < R) (W : ℝ) :
    roughPinVelocityLaw W {w | (update p y (t,x,w),z) ∈ cone B L tree o u y epoch R}
      ≤ ballFee B L R := by
  by_cases h : ∃ w', (update p y (t,x,w'),z) ∈ cone B L tree o u y epoch R
  · obtain ⟨w',m'⟩ := h
    refine (measure_mono ?_).trans (roughPinVelocityLaw_ball W w'
      (show 0 < gain B L * (2*R) from mul_pos (gain_pos ..) (by positivity)))
    intro w m
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact cone_ball e d ne ht x p z m m'
  simp [Set.eq_empty_of_forall_notMem (s:={w | (update p y (t,x,w),z) ∈ cone B L tree o u y epoch R})
    (fun w m => h ⟨w,m⟩)]

end
end CoulombR3.Section3.VelocityTest
