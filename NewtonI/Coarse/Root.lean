import NewtonI.Coarse.Pass
import NewtonI.Coarse.Meas

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq

variable {n : ℕ} {H : Full n} {q : Branch H} {x y z : H.verts}
  {o : Orientation q} {v : Times q} {use : Set (Ed q)}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
  {ask short : H.verts → H.verts → Prop}
  {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
  {M₀ r₀ : ℕ} {free : H.verts → Prop}
variable {B : Kit}

def vector {I : Set ℝ} {F : ℝ → R3 → R3} {f : ℝ → R3} (Y : RoughLeg I F f) (s : ℝ) : PhasePoint := (Y.x s,Y.v s)

def legs (B : Kit) (tree : q.tree.IsTree) (x : H.verts)
    (σ : Finset (Ed q)) (L : RoughSpatialField) (z₃ : PhasePoint)
    (p : H.verts → RoughPin) (y : H.verts) :=
  RoughLeg.ofSpatialFlow L (B.zero) ((pulses B tree x σ p).integrable y)
    ((roughArrayForest q.tree tree x (pulses B tree x σ p) (B.zero) ∅ p).vertexPhase
      L (B.zero) (fun _ => z₃) y)

def reset (B : Kit) (tree : q.tree.IsTree) (x : H.verts)
    (σ : Finset (Ed q)) (L : RoughSpatialField) (p : H.verts → RoughPin)
    {s : ℝ} (hs : s ∈ B.interval) (z₂ : PhasePoint) :=
  (L.flow hs ((pulses B tree x σ p).integrable x)).atPhase z₂ 0

lemma legs_zero (B : Kit) (tree : q.tree.IsTree) (x : H.verts)
    (σ : Finset (Ed q)) (L : RoughSpatialField) (z₃ : PhasePoint)
    (p : H.verts → RoughPin) (y : H.verts) :
    vector (legs B tree x σ L z₃ p y) 0 =
      (roughArrayForest q.tree tree x (pulses B tree x σ p) (B.zero) ∅ p).vertexPhase
        L (B.zero) (fun _ => z₃) y :=
  (L.flow (B.zero) ((pulses B tree x σ p).integrable y)).initial (B.zero) _

lemma root_at_zero (B : Kit) (tree : q.tree.IsTree) (x : H.verts)
    (σ : Finset (Ed q)) (L : RoughSpatialField) (z₃ : PhasePoint) (p : H.verts → RoughPin) :
    vector (legs B tree x σ L z₃ p x) 0 = z₃ := by
  rw [legs_zero,RoughRootedForest.vertexPhase_parent]
  simp [roughArrayForest]

lemma reset_mp (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q))
    (data : RoughFieldData B.Tbar B.T) (p : H.verts → RoughPin) {s : ℝ}
    (hs : s ∈ B.interval) :
    MeasurePreserving (reset B tree x σ data.field p hs) volume volume := by
  apply data.field.flow_measurePreserving hs (B.zero) ((pulses B tree x σ p).integrable x)
  intro t _ z u v
  by_cases h : t ∈ Icc 0 B.T
  · simpa [RoughFieldData.field,RoughFieldData.extend,h] using data.sym t h z u v
  simp [RoughFieldData.field,RoughFieldData.extend,h]

def ballCost (B : Kit) :=
  volume (Metric.closedBall (0 : PhasePoint) (B.C))

lemma ballCost_lt (B : Kit) :
    ballCost B < ⊤ := (isCompact_closedBall _ _).measure_lt_top

namespace Desk
variable (j : Desk q x)
def sheets (B : Kit)
    (L : RoughSpatialField) :=
  {p : Tape H | p.1 ∈ j.event B L p.2}

lemma at_zero (h : p ∈ j.event B L z₃) :
    z₃ ∈ Metric.closedBall (0 : PhasePoint) (B.C) := by
  have e := root_at_zero B j.tree x j.marks L z₃ p
  rw [legs_zero] at e
  exact e ▸ (h.1 x).2.1

lemma integrate [∀ y, IsFiniteMeasure (μ y)] {r : ℕ}
    (bound : ∀ z, Measure.pi μ (j.event B L z) ≤ cost B q r) :
    ((Measure.pi μ).prod volume) (j.sheets B L) ≤
      ballCost B * cost B q r := by
  let ball := Metric.closedBall (0 : PhasePoint) (B.C)
  have m : MeasurableSet ball := measurableSet_closedBall
  rw [sheets,Measure.prod_apply_symm (j.joint B L)]
  calc
    _ ≤ ∫⁻ z, ball.indicator (fun _ => cost B q r) z ∂volume := by
      refine lintegral_mono fun z => ?_
      change Measure.pi μ (j.event B L z) ≤ _
      by_cases h : z ∈ ball
      · rw [indicator_of_mem h]
        exact bound z
      have e : j.event B L z = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ u => h (j.at_zero u)
      rw [e,measure_empty]; exact bot_le
    _ = _ := by rw [lintegral_indicator m,setLIntegral_const,mul_comm]; rfl
end Desk

end
end NewtonI.Coarse
