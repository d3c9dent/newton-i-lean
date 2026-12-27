import NewtonI.Coarse.Root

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

variable {D : RoughSpatialField} {g : H.verts → RoughPin}
  {s : ℝ} {z₂ : Phases (Ed q) × PhasePoint}

set_option maxHeartbeats 120000
set_option maxRecDepth 390

lemma restart_aux (B : Kit) (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q))
    (D : RoughSpatialField) (g : H.verts → RoughPin) (s : ℝ) (z₃ : PhasePoint) :
    vector (legs B tree x σ D z₃ g x) s =
      (D.flow B.zero ((pulses B tree x σ g).integrable x)).atPhase z₃ s := by
  have a := NewtonI.Coarse.root_at_zero B tree x σ D z₃ g
  rw [NewtonI.Coarse.legs_zero] at a
  exact congrArg (fun z => (D.flow B.zero ((pulses B tree x σ g).integrable x)).atPhase z s) a

lemma reset_initial (B : Kit) (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q))
    (D : RoughSpatialField) (g : H.verts → RoughPin) (hs : s ∈ B.interval) (z₃ : PhasePoint) :
    vector (legs B tree x σ D (reset B tree x σ D g hs z₃) g x) s = z₃ := by
  rw [restart_aux]
  unfold reset
  exact (D.flow_restart hs B.zero hs ((pulses B tree x σ g).integrable x) z₃).trans
    ((D.flow hs ((pulses B tree x σ g).integrable x)).initial hs z₃)


end
end NewtonI.Coarse
