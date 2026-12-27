import NewtonI.VP.Window

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal
namespace NewtonI.Run
open CoulombR3.Section1 CoulombR3.Section2
open NewtonI.VP
noncomputable section
set_option maxHeartbeats 650000
variable {T : ℝ}

open CoulombR3.Section2.Background Metric

lemma nonzero : 0 < ‖attractiveK‖ := by
  obtain ⟨v,hv⟩ := exists_ne (0:R3)
  have p := norm_pos_iff.mpr hv
  have h := (attractiveK v).le_opNorm (1:ℝ)
  change ‖(1:ℝ) • (-v)‖ ≤ _ at h
  rw [one_smul,norm_neg,norm_one,mul_one] at h
  exact pos_of_mul_pos_left (p.trans_le (h.trans (attractiveK.le_opNorm v))) p.le

lemma near_nn (R : ℝ) : 0 ≤ ∫ z, nearK R z := by
  apply integral_nonneg
  intro x
  unfold nearK
  simp only [Set.indicator]
  split_ifs <;> positivity

lemma ball_pos {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
    (μ : Measure X) [Measure.IsOpenPosMeasure μ] [IsLocallyFiniteMeasure μ] (x : X)
    {r : ℝ} (hr : 0 < r) : 0 < μ.real (Metric.closedBall x r) :=
  ENNReal.toReal_pos (measure_closedBall_pos μ x hr).ne'
    (isCompact_closedBall x r).measure_lt_top.ne

lemma ball_integral_pos {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
    (μ : Measure X) [Measure.IsOpenPosMeasure μ] [IsLocallyFiniteMeasure μ] (x : X)
    {r : ℝ} (hr : 0 < r) :
    0 < ∫ z, (Metric.closedBall x r).indicator (fun _ => (1:ℝ)) z ∂μ := by
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,mul_one]
  exact ball_pos μ x hr

lemma far_pos (R : ℝ) (h : 1 ≤ R) : 0 < ∫ z, farK R z :=
  ball_integral_pos volume (0:PhasePoint) (by linarith : 0 < R+1)

lemma positive_cost (F : VP.ClassicalDensity T) : 0 < F.M := by
  have s : 0 < VP.ClassicalDensity.boundK attractiveK F.cf F.c₀ :=
    mul_pos (mul_pos nonzero F.hcf) (add_pos_of_nonneg_of_pos (near_nn _) (far_pos _ F.hc₀))
  exact s.trans_le (le_max_of_le_right (le_max_left _ _))
end
end NewtonI.Run


