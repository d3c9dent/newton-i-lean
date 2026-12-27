import NewtonI.Weights.Core

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2

namespace Geometry
variable {P : Pulse} {τ C t : ℝ} (Y : Geometry P τ C)

def outside (τ d : ℝ) := {t | d < |t-τ|}
lemma outside_meas (τ d : ℝ) : MeasurableSet (outside τ d) :=
  measurableSet_lt measurable_const (measurable_id.sub measurable_const).abs

variable {M : ℝ}
include Y

lemma D_tail (hm : 0 < M) :
    (∫ t in outside τ (M*P.width τ) ∩ Ioc 0 P.s, P.D t) ≤
      8*C^3*P.Q*P.amp τ*(M^2)⁻¹ := by
  have hs : outside τ (M*P.width τ) ∩ Ioc 0 P.s ⊆ P.J :=
    inter_subset_right.trans Ioc_subset_Icc_self
  have hp := Y.pp
  have hq := P.QQ
  have hc := Y.pos
  have hd : 0 < M*P.r τ/C := by positivity
  apply (Y.integral_bound (show 2 ≤ 3 by decide) ((outside_meas _ _).inter measurableSet_Ioc)
    hs hd ?_).trans_eq
  · unfold Pulse.amp
    norm_num
    field_simp
  · intro t ht
    rw [div_le_iff₀ hc,mul_comm _ C]
    apply le_trans _ (Y.linear _ (hs ht))
    have hx := mul_le_mul_of_nonneg_left
      (show M*P.width τ ≤ |t-τ| from ht.1.le) hq.le
    exact (show M*P.r τ = P.Q*(M*P.width τ) by unfold Pulse.width; field_simp).le.trans hx

lemma W_tail (hm : 0 < M) :
    (∫ t in outside τ (M*P.width τ) ∩ Ioc 0 P.s, P.W t) ≤
      32*P.L^2*C^4*P.amp τ*(M^2)⁻¹ := by
  let B := outside τ (M*P.width τ) ∩ Ioc 0 P.s
  have hs : B ⊆ P.J := inter_subset_right.trans Ioc_subset_Icc_self
  have hc := Y.pos
  have hq := P.QQ
  have h := setIntegral_mono_on (P.interval hs P.cW)
    ((P.interval hs P.cD).const_mul (4*P.L^2*C/P.Q)) ((outside_meas _ _).inter measurableSet_Ioc)
    (fun _ ht => Y.W_cap (hs ht))
  rw [integral_const_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (Y.D_tail hm)
    (by positivity : 0 ≤ 4*P.L^2*C/P.Q)).trans_eq (by field_simp; ring))

lemma initial_tail (hm : 0 < M) :
    P.start/P.d*volume.real (outside τ (M*P.width τ) ∩ Icc (-P.d) 0) ≤
      (1+C)^2*P.amp τ*(M^2)⁻¹ := by
  let B := outside τ (M*P.width τ) ∩ Icc (-P.d) 0
  have ha := Y.AA
  have hc := Y.pos
  change P.start/P.d*volume.real B ≤ _
  rcases B.eq_empty_or_nonempty with h|⟨t,ht⟩
  · rw [h,measureReal_empty,mul_zero]; positivity
  have hq := P.QQ
  have hp := Y.pp
  have hr := P.rad 0 P.zero
  have ht' : M*P.width τ < |t-τ| := ht.1
  rw [abs_of_nonpos (sub_nonpos.mpr (ht.2.2.trans Y.time.1))] at ht'
  have hτ := Y.linear 0 P.zero
  rw [zero_sub,abs_neg,abs_of_nonneg Y.time.1] at hτ
  have h₀ : P.d * P.Q ≤ P.r 0 := (le_div_iff₀ P.QQ).mp (min_le_right _ _)
  have he : M*P.r τ ≤ (1+C)*P.r 0 := by
    have h1 : M*P.width τ ≤ τ+P.d := by linarith [ht.2.1]
    have h2 := mul_le_mul_of_nonneg_right h1 hq.le
    rw [mul_assoc,Pulse.width,div_mul_cancel₀ _ hq.ne'] at h2
    linarith
  have hv : volume.real B ≤ P.d := by
    apply (measureReal_mono (μ:=volume) (show B ⊆ Icc (-P.d) 0 from inter_subset_right)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).trans
    rw [Real.volume_real_Icc,zero_sub,neg_neg,max_eq_left P.dd.le]
  apply (mul_le_mul_of_nonneg_left hv (div_pos P.initial P.dd).le).trans
  rw [div_mul_cancel₀ _ P.dd.ne',Pulse.start,Pulse.amp]
  have hn := P.nn
  field_simp
  linarith [pow_le_pow_left₀ (by positivity) he 2]

lemma raw_tail (hm : 0 < M) :
    P.Z*P.raw.μ.real (outside τ (M*P.width τ)) ≤
    ((1+C)^2+32*P.L^2*C^4)*P.amp τ*(M^2)⁻¹ + 8*P.ℓ⁻¹*C*(P.r τ*P.Q)*P.amp τ := by
  let B := outside τ (M*P.width τ)
  have hs : B ∩ Ioc 0 P.s ⊆ P.J := inter_subset_right.trans Ioc_subset_Icc_self
  have hi : (∫ t in B ∩ Ioc 0 P.s, P.i t) ≤ 8*C*P.r τ*P.Q*P.amp τ := by
    have he := Y.impulse
    rw [intervalIntegral.integral_of_le P.origin,← integral_Icc_eq_integral_Ioc] at he
    exact (setIntegral_mono_set P.ci.integrableOn_Icc (Eventually.of_forall fun t => P.i_nn t)
      (Eventually.of_forall fun _ h => hs h)).trans he
  rw [P.raw.apply (outside_meas _ _) P.dd]
  change P.Z * (P.start/P.Z/P.d*volume.real (B ∩ Icc (-P.d) 0) +
    (∫ t in B ∩ Ioc 0 P.s, P.rate t / P.Z)) ≤ _
  rw [mul_add,← mul_assoc,← mul_div_assoc,mul_div_cancel₀ _ P.ZZ.ne',integral_div,
    mul_div_cancel₀ _ P.ZZ.ne']
  unfold Pulse.rate
  rw [integral_add ((P.interval hs P.ci).const_mul _)
      (P.interval hs P.cW),integral_const_mul]
  unfold B at *
  linarith [Y.initial_tail hm,Y.W_tail hm,mul_le_mul_of_nonneg_left hi (inv_pos.mpr P.length).le]

end Geometry

end
end NewtonI.Weights
