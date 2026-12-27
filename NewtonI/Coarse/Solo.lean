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

lemma Desk.at_m (j : Desk q x) (B : Kit) (L : RoughSpatialField) (z : PhasePoint) : MeasurableSet (j.event B L z) :=
  (j.joint B L).preimage (measurable_id.prodMk measurable_const)

lemma Pass.unfixed (issued : Pass B L n) (tree : q.tree.IsTree) (x : H.verts)
    (a b : H.verts) (ne : a ≠ b) (na : ¬q.tree.Adj a b)
    (s : (singleDesk tree x σ (except x) a b).sound) (law : ProductLaw B x μ)
    (z : PhasePoint) :
    Measure.pi μ ((singleDesk tree x σ (except x) a b).event B L z) ≤ cost B q 1 := by
  let j := singleDesk tree x σ (except x) a b
  let u := fun _ : {v // ¬ except x v} => (0 : RoughPin)
  let := law.finite
  have h := roughPi_apply_fixed μ (except x) u (j.at_m B L z)
  have e : (fun v => if d : except x v then μ v else Measure.dirac (u ⟨v,d⟩)) = μ := by
    funext v; split
    · rfl
    next d =>
      change Measure.dirac (0:RoughPin) = μ v
      rw [show v=x from not_not.mp d,law.root]
  rw [e] at h
  rw [h]
  exact issued.single tree x σ (except x) a b (open_root tree x)
    (except_path tree x a b ne na) s μ law z u
lemma assignment (tree : q.tree.IsTree) (x : H.verts)
    (law : ∀ i : Ed q, Control B.Tbar B.T B.R B.M B.D (ν i)) :
    ProductLaw B x (assign tree x ν) := by
  refine ⟨by simp [assign],fun y e => ?_⟩
  rw [assign,dite_eq_left e]
  exact law _


end
end NewtonI.Coarse
