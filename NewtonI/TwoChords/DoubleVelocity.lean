-- Adapted from CoulombR3/Section3/DoubleVelocity.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.DoubleSquare
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {i j k n l : ℕ}
    {x y z u v : V} {s t a b c p q r d g h w C R K T N M Q W : ℝ} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint} {f : ℝ → ℝ → PhasePoint → ℝ≥0∞}
    {p' q' t' x₁ x₂ y₁ y₂ : ℝ} {L₀ : ℝ≥0∞}

variable {m σ τ ξ δ β γ : ℝ} {E : Set PhasePoint}
open NewtonI.Lag
open CoulombR3.Section3.Lag (Circuit box content box_mem box_m ball_eq box_eq sphere)

lemma velocity_hit (data : RoughFieldData B.Tbar B.T)
    {x₀ v₀ : R3} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : ∀ z ∈ E, ‖(move B data.field t z).1-x₀‖ ≤ a)
    (h₂ : ∀ z ∈ E, ‖(move B data.field t z).2-v₀‖ ≤ b) :
    volume E ≤ ENNReal.ofReal (content a b) := by
  let S := Metric.closedBall x₀ a ×ˢ Metric.closedBall v₀ b
  have m : MeasurableSet S := measurableSet_closedBall.prod measurableSet_closedBall
  have sub : E ⊆ move B data.field t ⁻¹' S := fun z h =>
    ⟨by rw [Metric.mem_closedBall,dist_eq_norm];exact h₁ z h,
     by rw [Metric.mem_closedBall,dist_eq_norm];exact h₂ z h⟩
  refine (measure_mono sub).trans_eq ?_
  rw [(move_mp data t).measure_preimage m.nullMeasurableSet]
  unfold S content
  rw [Measure.volume_eq_prod,Measure.prod_prod,volume_closedBall_R3 _ ha,
    volume_closedBall_R3 _ hb,← ENNReal.ofReal_mul (by positivity [unitBallVolumeR3_pos])]
  congr 1;ring

def volumeFactor (C : ℝ) := C^3 * (3*C)^3 * unitBallVolumeR3^2
lemma factor_nn (cp : 0 < C) : 0 ≤ volumeFactor C := by unfold volumeFactor;positivity

lemma velocity_cost (cp : 0 < C) (hp : 0 < p) (_hp' : 0 < p') (hr : 0 < r) (hq : 0 < q)
    (small : r*q ≤ p') :
    content (C*p) (C*q) ≤ volumeFactor C * (p^3*p'^3) * (r^3)⁻¹ := by
  unfold volumeFactor content
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ = C^3*C^3*unitBallVolumeR3^2 * (p^3*(r*q)^3) := by ring
    _ ≤ _ := by gcongr;linarith

def Thin (B : Coarse.Kit) (L : RoughSpatialField) (E : Set PhasePoint)
    (t : ℝ) (C q : ℝ) :=
  ∃ v₀ : R3, ∀ z ∈ E, ‖(move B L t z).2-v₀‖ ≤ C*q

structure PairHit (B : Coarse.Kit) (L : RoughSpatialField) (E : Set PhasePoint)
    (X Z : ℝ → PhasePoint) (C p p' r t t' : ℝ) : Prop where
  left : ∀ z ∈ E, ‖(move B L t z).1-(X t).1‖ ≤ C*p
  right : ∀ z ∈ E, ‖(move B L t' z).1-(Z t').1‖ ≤ C*p'
  thin : (∃ q, 0 < q ∧ r*q ≤ p' ∧ Thin B L E t C q) ∨
    (∃ q', 0 < q' ∧ r*q' ≤ p ∧ Thin B L E t' C q')

end
end NewtonI.TwoChords
