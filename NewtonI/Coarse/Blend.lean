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

def rootTime (B : Kit) (s : ℝ) : B.interval :=
  projIcc _ _ ((B.zero).1.trans (B.zero).2) s

def pos39 (B : Kit) (L : RoughSpatialField) (j : Desk q x)
    (p : H.verts → RoughPin) (s : B.interval) (z : PhasePoint) :=
  reset B j.tree x j.marks L p s.property z

def image39 (B : Kit) (L : RoughSpatialField)
    (j : Desk q x) (p : H.verts → RoughPin) (s : ℝ) (z : PhasePoint) :=
  pos39 B L j p (rootTime B s) z

lemma image39_eq (B : Kit) (L : RoughSpatialField) (j : Desk q x)
    (p : H.verts → RoughPin) {s : ℝ} (hs : s ∈ B.interval) (z : PhasePoint) :
    image39 B L j p s z = reset B j.tree x j.marks L p hs z := by
  have u : rootTime B s = ⟨s,hs⟩ := projIcc_of_mem _ hs
  unfold image39
  rw [u]; rfl

theorem blend {I : Type} [Fintype I] (menu : I → Desk q x)
    (tree : q.tree.IsTree) (away : Away o x) (data : RoughFieldData B.Tbar B.T)
    (ν : Ed q → Measure RoughPin) [∀ j, IsFiniteMeasure (ν j)]
    (s : (Ed q → RoughPin) → ℝ) (E : Set (Config (Ed q))) (mE : MeasurableSet E)
    (test : ∀ a z, (a,z) ∈ E → ∃ i, plant tree away a ∈ (menu i).event B data.field
      (image39 B data.field (menu i) (plant tree away a) (s a) z))
    (law : ProductLaw B x (assign tree x ν))
    (bound : ∀ i z, Measure.pi (assign tree x ν) ((menu i).event B data.field z) ≤
      cost B q r₀) :
    ((Measure.pi ν).prod volume) E ≤
      (Fintype.card I:ℝ≥0∞)*(ballCost B * cost B q r₀) := by
  let := law.finite
  refine fuse_sheets (plant_mp tree away ν) (fun i => (menu i).sheets B data.field)
    (fun i => (menu i).joint B data.field) E mE
    (fun i a => image39 B data.field (menu i) (plant tree away a) (s a))
    (fun i a => ?_) test (fun i => (menu i).integrate (bound i))
  exact reset_mp (menu i).tree x (menu i).marks data (plant tree away a) (rootTime B (s a)).property

end
end NewtonI.Coarse
