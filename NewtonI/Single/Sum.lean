import NewtonI.Single.Freeze

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 310000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 420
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

def gain (B : Kit) (H : Full n) (m : ℝ≥0∞) :=
  price B.M 0 n H.edgeSet.ncard 1 0 * m

lemma sum_cost (c : Certified B data n) (q : Branch H)
    (sub : q.tree ≤ H.coe) (count : Fintype.card I ≤ 8^H.edgeSet.ncard) (m : ℝ≥0∞) :
    Fintype.card I * (ballCost B * (cost B q 1 * m)) ≤ gain B H m := by
  have e := total c.fit c.budget q 0 0 1 _ le_rfl sub count
  simp only [mul_zero,zero_mul,Real.rpow_zero,ENNReal.ofReal_one,one_mul] at e
  rw [←mul_assoc (ballCost B),←mul_assoc _ _ m]
  exact mul_le_mul' ((mul_le_mul' le_rfl
    (mul_le_mul' (le_max_right ..) le_rfl)).trans e) le_rfl

lemma compact_bound (j : Desk q x) [∀ y, IsFiniteMeasure (μ y)] {K : ℝ≥0∞}
    (bound : ∀ z, Measure.pi μ (j.event B L z) ≤ K) :
    ((Measure.pi μ).prod volume) (j.sheets B L) ≤
      ballCost B * K := by
  let ball := Metric.closedBall (0 : PhasePoint) (B.C)
  have m : MeasurableSet ball := measurableSet_closedBall
  rw [Desk.sheets,Measure.prod_apply_symm (j.joint B L)]
  calc
    _ ≤ ∫⁻ z, ball.indicator (fun _ => K) z ∂volume := by
      refine lintegral_mono fun z => ?_
      change Measure.pi μ (j.event B L z) ≤ _
      by_cases h : z ∈ ball
      · rw [indicator_of_mem h]
        exact bound z
      have e : j.event B L z = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ u => h (j.at_zero u)
      rw [e,measure_empty]; exact bot_le
    _ = _ := by rw [lintegral_indicator m,setLIntegral_const,mul_comm]; rfl

theorem fixed_gain (c : Certified B data n) (sub : q.tree ≤ H.coe)
    (tree : q.tree.IsTree) (away : Away o y)
    (adj : q.tree.Adj y (o.child h))
    (law : ∀ i, Control B.Tbar B.T B.R B.M B.D (ω i))
    [∀ i, IsFiniteMeasure (ν i)] (agree : ∀ i, i ≠ h → ν i = ω i)
    (me : MeasurableSet E)
    (check : ∀ a z, (a,z) ∈ E → ∃ σ l r, H.coe.Adj l r ∧ ¬q.tree.Adj l r ∧
      let free := loose y (o.child h)
      let j := singleDesk tree y σ free l r
      usable tree y free l r ∧ j.sound ∧
      plant tree away a ∈ j.event B data.field
        (reroot data tree y σ (plant tree away a) x (anchor a) z)) :
    ((Measure.pi ν).prod volume) E ≤ gain B H (ν h univ) := by
  let free := loose y (o.child h)
  let menu (i : SingleList q) := singleDesk tree y i.val.1 free i.val.2.1 i.val.2.2
  let J := {i : SingleList q // usable tree y free i.val.2.1 i.val.2.2 ∧ (menu i).sound}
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
    exact c.valid.single tree y _ free _ _ (fixed_pair tree adj) i.property.1
      i.property.2 _ (assignment tree y law) z
  exact compact_bound (menu i) b

end
end NewtonI.Coarse.Single


