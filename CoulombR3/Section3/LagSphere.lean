import CoulombR3.Section3.LagCircuit
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Lag
open Section1 Section2 SimpleGraph TreeVolume VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 80000
variable {V : Type} [Fintype V] [DecidableEq V] {s d : Finset V} {i j k l x y z u v : V}
    {X : Type} [MeasurableSpace X] {μ : V → Measure X} [∀ i, SigmaFinite (μ i)]
    {a b t r R C Q D m U W : ℝ} {K M : ℝ≥0∞} {n : ℕ}
    {B : ExtendedBackground} {data : RoughFieldData B.Tbar B.T} {L : RoughSpatialField}

open Kick
variable {c : Circuit V} {p q τ : V → ℝ} {P P' : V → PhasePoint}
    {Z Z' : PhasePoint} {F : V → V} {u₀ v₀ x₀ : R3}

def box (a b : ℝ) := Metric.closedBall (0:R3) a ×ˢ Metric.closedBall (0:R3) b
def content (a b : ℝ) := a ^ 3 * b ^ 3 * unitBallVolumeR3 ^ 2

lemma box_mem : Z ∈ box a b ↔ ‖Z.1‖ ≤ a ∧ ‖Z.2‖ ≤ b := by
  simp [box,Metric.mem_closedBall]
lemma box_m : MeasurableSet (box a b) := measurableSet_closedBall.prod measurableSet_closedBall
lemma ball_eq (x : R3) (ha : 0 ≤ a) :
    volume (Metric.closedBall x a) = ENNReal.ofReal (a ^ 3 * unitBallVolumeR3) := by
  rw [← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  exact congrArg ENNReal.ofReal (volume_real_closedBall_R3 x ha)

lemma box_eq (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume (box a b) = ENNReal.ofReal (content a b) := by
  have := unitBallVolumeR3_nonneg
  rw [box,Measure.volume_eq_prod,Measure.prod_prod,ball_eq _ ha,ball_eq _ hb,
    ←ENNReal.ofReal_mul (by positivity),content]
  ring_nf

lemma sphere {E : Set PhasePoint} (mE : MeasurableSet E) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ z ∈ E, ‖z.1 - x₀‖ ≤ a)
    (hv : ∀ x v w, (x,v) ∈ E → (x,w) ∈ E → ‖v-w‖ ≤ b) :
    volume E ≤ ENNReal.ofReal (content a b) := by
  have := unitBallVolumeR3_nonneg
  let J := Metric.closedBall x₀ a
  let d := ENNReal.ofReal (b^3 * unitBallVolumeR3)
  rw [Measure.volume_eq_prod,Measure.prod_apply mE]
  calc
    _ ≤ ∫⁻ x, J.indicator (fun _ => d) x ∂volume := by
      apply lintegral_mono
      intro x
      by_cases h : (Prod.mk x ⁻¹' E).Nonempty
      · obtain ⟨v,hv₁⟩ := h
        have hm : x ∈ J := Metric.mem_closedBall.mpr (by rw [dist_eq_norm];exact hx (x,v) hv₁)
        rw [indicator_of_mem hm]
        refine (measure_mono (show Prod.mk x ⁻¹' E ⊆ Metric.closedBall v b from ?_)).trans_eq
          (ball_eq v hb)
        intro w hw
        rw [Metric.mem_closedBall,dist_eq_norm]
        exact hv x w v hw hv₁
      change volume (Prod.mk x ⁻¹' E) ≤ _
      rw [not_nonempty_iff_eq_empty.mp h,measure_empty]
      exact bot_le
    _ = _ := by
      rw [lintegral_indicator_const (show MeasurableSet J from measurableSet_closedBall)]
      unfold J d content
      rw [ball_eq _ ha,←ENNReal.ofReal_mul (by positivity)]
      ring_nf

end
end CoulombR3.Section3.Lag
