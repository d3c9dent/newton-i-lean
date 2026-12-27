import NewtonI.Single.Line
import NewtonI.Single.Clocks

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

variable {data : RoughFieldData B.Tbar B.T}
  {c : Certified B data n} {j : Desk q x}
  {E : Set (H.verts → RoughPin)} {f : {v // ¬free v} → RoughPin}
  {v₁ v₂ v₃ : H.verts} {K : ℝ≥0∞}

def capV (B : Kit) (N : ℝ) :=
  ENNReal.ofReal (257*unitBallVolumeR3 * floorU N^2) + ENNReal.ofReal (lineCost B.R (thin N))

lemma velocity_fee (c : Certified B data n) :
    ENNReal.ofReal B.D * ENNReal.ofReal (B.T - -B.Tbar) * capV B n ≤ quota n := by
  have m := c.fit.1.toLarge
  have d := m.unit (zero_le_one.trans B.density) c.budget.density
  have t := m.unit (sub_nonneg.mpr (B.zero.1.trans B.zero.2)) c.fit.1.span
  have two := m.fixed (a:=2) (by norm_num) (by norm_num)
  have l := ((two.mul (m.unit B.radius.le c.budget.radius)).add
    (m.fixed (a:=3) (by norm_num) (by norm_num)))
  have u := (m.fixed (a:=257) (by norm_num) (by norm_num)).mul
    (m.unit unitBallVolumeR3_nonneg c.fit.1.ball)
  have s := ((m.fixed (a:=8) (by norm_num) (by norm_num)).mul u).mul
    (((m.fixed (a:=4) (by norm_num) (by norm_num)).mul l).pow 2)
  have k := (d.mul t).mul (u.add s)
  have h₁ : floorU n ^ 2 ≤ roughDelta n := by
    rw [floorU,←Real.rpow_mul_natCast m.pos.le]
    exact Real.rpow_le_rpow_of_exponent_le m.ge (by norm_num)
  have h₂ : thin n ≤ roughDelta n := Real.rpow_le_rpow_of_exponent_le m.ge (by norm_num)
  rw [capV,lineCost,← ENNReal.ofReal_mul d.nonneg,←ENNReal.ofReal_add
    (mul_nonneg u.nonneg (sq_nonneg _)) (mul_nonneg s.nonneg (show 0 ≤ thin n from Real.rpow_nonneg m.pos.le _)),
    ←ENNReal.ofReal_mul (d.mul t).nonneg]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (small_pay m.pos.le k (by decide)))
  rw [mul_assoc _ _ (roughDelta n),add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ u.nonneg)
    (mul_le_mul_of_nonneg_left h₂ s.nonneg)) (d.mul t).nonneg

def Narrow (n : ℕ) (F : Set R3) :=
  ∃ Y : R3, ∀ v ∈ F, floorU n ≤ ‖v‖ → ∃ c : ℝ, ‖v-c • Y‖ ≤ thin n

lemma velocity_section (c : Certified B data n) {F : Set R3} (h : Narrow n F) :
    roughPinVelocityLaw B.R F ≤ capV B n := by
  have m := c.fit.1.toLarge
  obtain ⟨Y,k⟩ := h
  let U := {z ∈ F | floorU n ≤ ‖z‖}
  have s : F ⊆ closedBall (0:R3) (floorU n) ∪ U := by
    intro z hz
    exact (le_total ‖z‖ (floorU n)).imp mem_closedBall_zero_iff.mpr (fun a => ⟨hz,a⟩)
  apply (measure_mono s).trans
  apply (measure_union_le _ _).trans
  exact add_le_add (roughPinVelocityLaw_ball _ _ (Real.rpow_pos_of_pos m.pos _))
    (line_price B.radius (Real.rpow_pos_of_pos m.pos _)
      (Real.rpow_le_one_of_one_le_of_nonpos m.ge (by norm_num)) Y (fun z a => k z a.1 a.2))

lemma narrow_fee (c : Certified B data n) (tree : q.tree.IsTree) (law : ProductLaw B x μ)
    (fv : free a₁) (ne : a₁ ≠ x) (me : MeasurableSet E)
    (u : ∀ p t z, Narrow n {v | update p a₁ (t,z,v) ∈ E}) :
    charge μ f E ≤ toll B q := by
  refine charge_one tree law ⟨a₁,fv⟩ me (fun p => ?_)
  obtain ⟨ρ,i,b⟩ := (law.pins a₁ ne).dom
  have h : Measurable fun r => update p a₁ r := by
    refine Measurable.of_eval (fun j => ?_)
    by_cases r : j = a₁
    · subst j;simp only [update_self];exact measurable_id
    simp only [update_of_ne r];exact measurable_const
  exact (rough_ordinary_pin_fiber B.radius _ ρ b (h me)
    (fun t _ z => velocity_section c (u p t z))).trans (velocity_fee c)

end
end NewtonI.Coarse.Single


