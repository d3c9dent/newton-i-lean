import NewtonI.Single.Second

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 510000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 480
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq
open NewtonI.Single

variable {n : ℕ} {H : Full n} {q : Branch H} {x y z : H.verts}
  {o : Orientation q} {v : Times q} {use : Set (Ed q)}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
  {ask short : H.verts → H.verts → Prop}
  {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
  {M₀ r₀ : ℕ} {free : H.verts → Prop}
variable {B : Kit}

variable {h : Ed q} {ω : Ed q → Measure RoughPin} {data : RoughFieldData B.Tbar B.T}
  {anchor : (Ed q → RoughPin) → ℝ} {E : Set (TreeVolume.Config (Ed q))}
  {I : Type} [Fintype I]
theorem flexible_gain (c : Certified B data n) (sub : q.tree ≤ H.coe)
    (tree : q.tree.IsTree) (away : Away o y)
    (adj : q.tree.Adj y (o.child h))
    (law : ∀ i, Control B.Tbar B.T B.R B.M B.D (ω i))
    [∀ i, IsFiniteMeasure (ν i)] (agree : ∀ i, i ≠ h → ν i = ω i)
    (me : MeasurableSet E)
    (check : ∀ a z, (a,z) ∈ E → ∃ σ l r, H.coe.Adj l r ∧ ¬q.tree.Adj l r ∧
      let free := loose y (o.child h)
      let j := singleDesk tree y σ free l r
      Alternative tree y (o.child h) σ l r ∧ j.sound ∧
      plant tree away a ∈ j.event B data.field
        (reroot data tree y σ (plant tree away a) x (anchor a) z)) :
    ((Measure.pi ν).prod volume) E ≤ gain B H (ν h univ) := by
  let free := loose y (o.child h)
  let menu (i : SingleList q) := singleDesk tree y i.val.1 free i.val.2.1 i.val.2.2
  let J := {i : SingleList q // Alternative tree y (o.child h) i.val.1 i.val.2.1 i.val.2.2 ∧ (menu i).sound}
  have card := (Fintype.card_le_of_injective (fun i : J => i.val) Subtype.val_injective).trans
    (single_count tree sub)
  have mp := plant_mp tree away ν
  haveI : ∀ i, IsFiniteMeasure (assign tree y ν i) := fun i => by
    unfold assign; split <;> infer_instance
  refine le_trans ?_ (sum_cost c q sub card (ν h univ))
  refine fuse_sheets mp (fun i : J => (menu i).sheets B data.field)
    (fun i => (menu i).joint B data.field) E me
    (fun i a => reroot data tree y i.val.val.1 (plant tree away a) x (anchor a))
    (fun i a => reroot_mp ..) ?_ ?_
  · intro a z ha
    obtain ⟨σ,l,r,b,f,u,s,m⟩ := check a z ha
    exact ⟨⟨⟨(σ,l,r),b,f⟩,u,s⟩,m⟩
  intro i
  have b (z : PhasePoint) : Measure.pi (assign tree y ν)
      ((menu i).event B data.field z) ≤ cost B q 1 * ν h univ := by
    refine sections tree away agree ((menu i).at_m ..) ?_
    exact second (z₃:=z) c (assignment tree y law) adj i.property.1 i.property.2
  exact compact_bound (menu i) b

end
end NewtonI.Coarse.Single
