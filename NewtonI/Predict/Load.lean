import NewtonI.Predict.Radius

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical RealInnerProductSpace
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Predict
open Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 85000
variable {m ρ R S T a b c d s t u v w k r q p N X Y Z D W M : ℝ} {x y : R3}

open scoped Interval
open Moment Passage
variable (U : Arc) {δ : ℝ}
def fee (ha : a ∈ U.J₀) (hb : b ∈ U.J₀) : Load (min a b) (max a b) where
  f u := 16 * U.D u
  c := U.τ
  order := min_le_max
  nn u _ := mul_nonneg (by norm_num) (U.D_nonneg u)
  integrable := (continuousOn_const.mul (U.cD.mono (uIcc_subset_Icc ha hb))).intervalIntegrable_of_Icc min_le_max

variable {U} (ha : a ∈ U.J₀) (hb : b ∈ U.J₀)

lemma fee_le (v : ℝ) :
    (fee U ha hb).M v ≤ 16 * (∫ t in (0:ℝ)..U.s, |t-v| *U.D t) := by
  rw [Load.M]
  change (∫ t in min a b..max a b, |t-v| *(16*U.D t)) ≤ _
  simp_rw [show ∀ t, |t-v| *(16*U.D t) = 16*(|t-v| *U.D t) from fun t => by ring]
  rw [intervalIntegral.integral_const_mul]
  have h : ContinuousOn (fun t => |t-v| *U.D t) U.J₀ :=
    (continuous_id.sub continuous_const).abs.continuousOn.mul U.cD
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval (le_min ha.1 hb.1)
    min_le_max (max_le ha.2 hb.2) (Eventually.of_forall fun t =>
      mul_nonneg (abs_nonneg _) (U.D_nonneg t))
        (h.intervalIntegrable_of_Icc U.zero.2)) (by norm_num)

lemma fee_centre (h : U.θ ≤ δ) (hd : 144 ≤ δ) :
    (fee U ha hb).M (fee U ha hb).c ≤ 16*(3456002*(1+Real.log δ)) := by
  have hp : 0 < U.θ := by have := U.mm; have := U.pp; have := U.QQ; unfold Arc.θ; positivity
  exact (fee_le ha hb U.τ).trans (mul_le_mul_of_nonneg_left (U.pmoment.trans
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      (add_le_add le_rfl (max_le (Real.log_nonneg (by linarith only [hd]))
        (Real.log_le_log hp h)))) (by norm_num))) (by norm_num))

lemma shifted (U : Arc) (a : ℝ) :
    (∫ t in (0:ℝ)..U.s, |t-a| *U.D t) ≤
      3456002*U.θ+|a-U.τ| *(1728002*U.Q*U.A) := by
  have h : ContinuousOn (fun t => |t-a| *U.D t) U.J₀ :=
    (continuous_id.sub continuous_const).abs.continuousOn.mul U.cD
  have f := U.cmoment.intervalIntegrable_of_Icc (μ:=volume) U.zero.2
  have g := (continuousOn_const (c:=|a-U.τ|) |>.mul U.cD).intervalIntegrable_of_Icc (μ:=volume) U.zero.2
  have v : ∀ t ∈ U.J₀, |t-a| * U.D t ≤ U.moment t + |a-U.τ| * U.D t := by
    intro t _
    rw [Arc.moment,←add_mul,abs_sub_comm a U.τ]
    exact mul_le_mul_of_nonneg_right (abs_sub_le t U.τ a) (U.D_nonneg t)
  refine (intervalIntegral.integral_mono_on U.zero.2 (h.intervalIntegrable_of_Icc U.zero.2)
    (f.add g) v).trans ?_
  rw [intervalIntegral.integral_add f g]
  simp only [Pi.mul_apply, intervalIntegral.integral_const_mul]
  exact add_le_add (U.pmoment.trans (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)))
    (mul_le_mul_of_nonneg_left U.D_upper (abs_nonneg _))

lemma fee_initial (h : U.θ ≤ W) (hw : 0 < W) (hz : |a-U.τ| ≤ W * U.h) :
    (fee U ha hb).M a ≤ 16*(3456002*W+W*(1728002*W)) := by
  have hq := U.QQ
  have hp := U.pp
  have hm := U.mm
  have hA : 0 < U.A := by unfold Arc.A; positivity
  refine (fee_le ha hb a).trans (mul_le_mul_of_nonneg_left ((shifted U a).trans
    (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num)) ?_)) (by norm_num))
  refine (mul_le_mul_of_nonneg_right hz (by positivity)).trans ?_
  rw [show W * U.h * (1728002*U.Q*U.A) = W*(1728002*U.θ) by
    unfold Arc.h Arc.A Arc.θ;field_simp]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num)) hw.le

end
end NewtonI.Predict



