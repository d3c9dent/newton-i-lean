import NewtonI.Coarse.Law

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

def singleDesk (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q))
    (free : H.verts → Prop) (a b : H.verts) : Desk q x :=
  ⟨tree,σ,fun i j => i=a ∧ j=b,fun i j =>
    ¬ Long tree free i j ∧ chordCycleLen q.tree s(i,j) ≤ 300⟩

def manyDesk (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q))
    (J : Finset (Sym2 H.verts)) : Desk q x :=
  ⟨tree,σ,fun i j => s(i,j) ∈ J,fun i j => chordCycleLen q.tree s(i,j) ≤ 300⟩

def cost (B : Kit) (q : Branch H) (r : ℕ) :=
  roughEdgeCost (B.M) ^ q.tree.edgeFinset.card *
    ENNReal.ofReal ((n:ℝ) ^ (-Rough.double * r))

structure Pass (B : Kit)
    (L : RoughSpatialField) (n : ℕ) : Prop where
  single : ∀ {H : Full n} {q : Branch H} (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q))
      (free : H.verts → Prop) [DecidablePred free] (a b : H.verts),
      cutOK tree x free → usable tree x free a b → (singleDesk tree x σ free a b).sound →
      ∀ (μ : H.verts → Measure RoughPin), ProductLaw B x μ → ∀ z : PhasePoint,
      ∀ fixed : {y // ¬free y} → RoughPin,
      Measure.pi (fun y : Subtype free => μ y) (roughPinSection free fixed
        ((singleDesk tree x σ free a b).event B L z)) ≤ cost B q 1
  many : ∀ {H : Full n} {q : Branch H} (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q))
      {r M₀ : ℕ} (J : Finset (Sym2 H.verts)), Packed tree r M₀ J → (manyDesk tree x σ J).sound →
      ∀ (μ : H.verts → Measure RoughPin), ProductLaw B x μ → ∀ z : PhasePoint,
      Measure.pi μ ((manyDesk tree x σ J).event B L z) ≤ cost B q r

end
end NewtonI.Coarse
