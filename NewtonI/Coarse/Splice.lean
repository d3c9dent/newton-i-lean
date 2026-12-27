import NewtonI.Coarse.Restart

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

set_option maxHeartbeats 380000
set_option maxRecDepth 480

lemma legs_at (B : Kit) (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q))
    (D : RoughSpatialField) (z₃ : PhasePoint) (g : H.verts → RoughPin) (y : H.verts) (s : ℝ) :
    vector (legs B tree x σ D z₃ g y) s =
    (roughArrayForest q.tree tree x (pulses B tree x σ g) B.zero ∅ g).vertexAt
      D B.zero ((pulses B tree x σ g).integrable y) (fun _ => z₃) y s := rfl

lemma legs_edge (B : Kit) (tree : q.tree.IsTree) (away : Away o x) (σ : Finset (Ed q))
    (D : RoughSpatialField) (z₃ : PhasePoint) (fit : IndexFit o v z₂ g)
    (j : Ed q) (time : v j ∈ B.interval) :
    vector (legs B tree x σ D z₃ g (o.child j)) (v j) -
      vector (legs B tree x σ D z₃ g (o.father j)) (v j) = z₂.1 j := by
  rw [legs_at,legs_at]
  have h := roughArrayForest_child_at_raw q.tree tree x (pulses B tree x σ g) D B.zero g
    (fun _ => z₃) (down_pos tree (away.ne j)) time time (z₂.1 j).1 (z₂.1 j).2 (fit j)
  dsimp only at h
  rw [away.parent tree,(D.flow time _).initial time] at h
  rw [h,add_sub_cancel_left]

end
end NewtonI.Coarse
