-- Adapted from CoulombR3/Section3/LagCross.lean for the attractive comparison field.
import CoulombR3.Section3.LagSphere
import NewtonI.Lag.Motion
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Lag
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section3.Lag TreeVolume VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 80000
variable {V : Type} [Fintype V] [DecidableEq V] {s d : Finset V} {i j k l x y z u v : V}
    {X : Type} [MeasurableSpace X] {μ : V → Measure X} [∀ i, SigmaFinite (μ i)]
    {a b t r R C Q D m U W : ℝ} {K M : ℝ≥0∞} {n : ℕ}
    {B : Coarse.Kit} {data : RoughFieldData B.Tbar B.T} {L : RoughSpatialField}

open Kick
variable {c : Circuit V} {p q τ : V → ℝ} {P P' : V → PhasePoint}
    {Z Z' : PhasePoint} {F : V → V} {u₀ v₀ x₀ : R3}

lemma double_hit (data : RoughFieldData B.Tbar B.T)
    {s : ℝ} (hs : s ∈ B.interval) (ht : t ∈ B.interval) (gap : 0 < |t-s|)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {E : Set PhasePoint} (mE : MeasurableSet E)
    (h : ∀ z ∈ E, ‖(move B data.field s z).1 - x₀‖ ≤ a)
    (g : ∀ z ∈ E, ‖(move B data.field t z).1 - v₀‖ ≤ b) :
    volume E ≤ ENNReal.ofReal (content a (3*b/|t-s|)) := by
  let T := move B data.field s
  let A := T '' E
  have mp := move_mp data s
  have inj : Injective T := move_inj _ _ _
  have me : MeasurableSet A := (mp.measurable.measurableEmbedding inj).measurableSet_image.mpr mE
  have v : volume A = volume E := by
    rw [←mp.measure_preimage me.nullMeasurableSet]
    exact congrArg _ (preimage_image_eq E inj)
  rw [←v]
  refine sphere (x₀:=x₀) me ha (by positivity) ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩; exact h z hz
  let Y := (data.field.flow hs (g:=fun _ => 0) integrableOn_zero).atPhase
  have core (z : PhasePoint) (hz : z ∈ A) : ‖(Y z t).1-v₀‖ ≤ b := by
    obtain ⟨w,hw,rfl⟩ := hz
    unfold Y T
    rw [move_at hs,data.field.flow_restart (B.zero) hs ht,←move_at ht]
    exact g w hw
  intro x u w cu cw
  have low := data.short.single_leg hs ht (g:=fun _ => 0) integrableOn_zero x u w
  have up := (norm_sub_le_norm_sub_add_norm_sub (Y (x,u) t).1 v₀ (Y (x,w) t).1).trans
    (add_le_add (core _ cu) ((norm_sub_rev _ _).le.trans (core (x,w) cw)))
  apply (le_div_iff₀ gap).mpr
  linarith only [show 14/15 * |t-s| * ‖u-w‖ ≤ b+b from low.trans up,hb]

end
end NewtonI.Lag
