import CoulombR3.Section2.PositiveData
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 1200000

def flipAt (x : R3) : PhasePoint ≃ᵐ PhasePoint :=
  (MeasurableEquiv.subLeft x).prodCongr (MeasurableEquiv.refl _)

theorem flip_vol (x : R3) : MeasurePreserving (flipAt x) volume volume :=
  (Measure.measurePreserving_sub_left volume x).prod (MeasurePreserving.id volume)

theorem flip_twice (x : R3) (z : PhasePoint) : flipAt x (flipAt x z) = z :=
  Prod.ext (sub_sub_cancel x z.1) rfl

def nearK (R : ℝ) (z : PhasePoint) :=
  (ball (0:R3) 1).indicator (fun y => ‖coulombK y‖) z.1 *
  (closedBall (0:R3) R).indicator (fun _ => (1:ℝ)) z.2

theorem km : Measurable coulombK := by unfold coulombK; fun_prop

theorem near_int (R : ℝ) : Integrable (nearK R) := by
  have h : IntegrableOn (fun y => ‖coulombK y‖) (ball (0:R3) 1) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2)
      (by simp [R3]) (by norm_num [R3]) (Eventually.of_forall ?_) km.norm.aestronglyMeasurable
    intro y
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_coulombK, one_mul, Real.rpow_neg (norm_nonneg _),Real.rpow_two]
  exact (h.integrable_indicator measurableSet_ball).mul_prod
    ((integrableOn_const (C := (1:ℝ)) (isCompact_closedBall (0:R3) R).measure_lt_top.ne).integrable_indicator measurableSet_closedBall)

def farK (R : ℝ) := (closedBall (0:PhasePoint) (R+1)).indicator (fun _ => (1:ℝ))
theorem far_int (R : ℝ) : Integrable (farK R) :=
  (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator measurableSet_closedBall

def major (R C : ℝ) (x : R3) (z : PhasePoint) :=
  C * (nearK R z + farK R (flipAt x z))

theorem major_int (R C : ℝ) (x : R3) : Integrable (major R C x) :=
  ((near_int R).add (show Integrable (fun z : PhasePoint => farK R (flipAt x z)) volume from ((flip_vol x).integrable_comp (far_int R).1).mpr (far_int R))).const_mul C

theorem major_eq (R C : ℝ) (x : R3) :
    (∫ z, major R C x z) = C * ((∫ z, nearK R z) + ∫ z, farK R z) := by
  unfold major
  rw [integral_const_mul,integral_add (near_int R) (show Integrable (fun z : PhasePoint => farK R (flipAt x z)) volume from ((flip_vol x).integrable_comp (far_int R).1).mpr (far_int R)),
    (flip_vol x).integral_comp (flipAt x).measurableEmbedding]

theorem major_dom {R C : ℝ} (hc : 0 ≤ C) {x y : R3} (hy : dist y x ≤ 1)
    (z : PhasePoint) {b : ℝ} (hb : b ≤ C * ‖coulombK z.1‖)
    (hs : b ≠ 0 → ‖flipAt y z‖ ≤ R) : b ≤ major R C x z := by
  have hn : 0 ≤ nearK R z := mul_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) _)
    (indicator_nonneg (fun _ _ => zero_le_one) _)
  have hf : 0 ≤ farK R (flipAt x z) := indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases h : b = 0
  · exact h.le.trans (mul_nonneg hc (add_nonneg hn hf))
  have hz := hs h
  rw [Prod.norm_def,max_le_iff] at hz
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ hc)
  by_cases he : ‖z.1‖ < 1
  · refine le_add_of_le_of_nonneg ?_ hf
    unfold nearK
    rw [indicator_of_mem (mem_ball_zero_iff.mpr he),indicator_of_mem (mem_closedBall_zero_iff.mpr (show ‖z.2‖ ≤ R from hz.2)),mul_one]
  have hxy : ‖x - z.1‖ ≤ R + 1 := by
    rw [← dist_eq_norm]
    exact (dist_triangle x y z.1).trans (by rw [dist_comm x y,dist_eq_norm y z.1]; have hh : ‖y-z.1‖ ≤ R := hz.1; linarith)
  have hx : flipAt x z ∈ closedBall (0:PhasePoint) (R+1) :=
    mem_closedBall_zero_iff.mpr (by rw [Prod.norm_def]; exact max_le hxy (hz.2.trans (by linarith)))
  refine le_add_of_nonneg_of_le hn ?_
  rw [farK,indicator_of_mem hx,norm_coulombK]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (not_lt.mp he))
end
end CoulombR3.Section2.Background
