import NewtonI.Weights.Geometry

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2

namespace Geometry
variable {P : Pulse} {τ C t : ℝ} (Y : Geometry P τ C)

include Y

lemma D_upper : P.dStar.mass ≤ 9*C*P.Q*P.amp τ := by
  rw [P.dStar.total P.origin P.dd]
  change P.start*P.Q + _ ≤ _
  linarith [Y.D_pos,mul_le_mul_of_nonneg_right Y.initial_mass P.QQ.le,
    le_mul_of_one_le_left (mul_pos P.QQ Y.AA).le Y.one]

lemma D_near (h : P.width τ ≤ τ) :
    P.Q*P.amp τ/(8*C^3) ≤ P.dStar.pos := by
  have h₀ := sub_nonneg.mpr h
  have h₁ : τ-P.width τ ≤ τ := sub_le_self _ Y.hh.le
  have h₂ := Y.time.2
  have sub := Icc_subset_Icc h₀ h₂
  have hp := Y.pp
  have hq := P.QQ
  have hc := Y.pos
  have hr (x) (hx : x ∈ Icc (τ-P.width τ) τ) :
      P.m * ((2*C*P.r τ)^3)⁻¹ ≤ P.D x := by
    have hd : |x-τ| ≤ P.width τ := abs_le.mpr
      ⟨by linarith [hx.1],by linarith [hx.2,Y.hh]⟩
    have h' : P.Q*|x-τ| ≤ P.r τ := by
      rw [mul_comm]; exact (le_div_iff₀ P.QQ).mp hd
    have hrad : P.r x ≤ 2*C*P.r τ := by
      linarith [Y.radial x (sub hx),mul_le_mul_of_nonneg_left h' hc.le]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (P.rad _ (sub hx)) 3)
      (pow_le_pow_left₀ (P.rad _ (sub hx)).le hrad 3)) P.mm.le
  have he := intervalIntegral.integral_mono_on (μ:=volume) h₁ intervalIntegrable_const
    ((P.cD.mono sub).intervalIntegrable_of_Icc h₁) hr
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel] at he
  change _ ≤ ∫ t in (0:ℝ)..P.s, P.D t
  rw [intervalIntegral.integral_of_le P.origin,← integral_Icc_eq_integral_Ioc]
  rw [intervalIntegral.integral_of_le h₁,← integral_Icc_eq_integral_Ioc] at he
  apply le_trans _ (he.trans (setIntegral_mono_set P.cD.integrableOn_Icc
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => P.D_nn ht)
    (Eventually.of_forall fun _ h' => sub h')))
  unfold Pulse.width Pulse.amp
  field_simp
  linarith

lemma D_lower : P.Q*P.amp τ/(8*C^3) ≤ P.dStar.mass := by
  rcases le_total (P.width τ) τ with h|h
  · exact (Y.D_near h).trans (P.dStar.pos_le P.origin P.dd)
  have h' : P.Q*|0-τ| ≤ P.r τ := by
    rw [zero_sub,abs_neg,abs_of_nonneg Y.time.1,mul_comm]; exact (le_div_iff₀ P.QQ).mp h
  have hr : P.r 0 ≤ 2*C*P.r τ := by
    linarith [Y.radial 0 P.zero,mul_le_mul_of_nonneg_left h' Y.pos.le]
  apply le_trans _ (P.dStar.init_le P.origin P.dd)
  have hc := Y.pos
  have hp := Y.pp
  have hn := P.nn
  have hq := P.QQ
  have hz := P.rad _ P.zero
  rw [P.initial_D,Pulse.amp]
  field_simp
  linarith [pow_le_pow_left₀ hz.le hr 2,
    mul_le_mul_of_nonneg_right Y.one (sq_nonneg (C*P.r τ)),sq_nonneg (C*P.r τ)]

lemma base (E : Extra P) : P.amp τ ≤ 8*C^4 * P.Z * E.w := by
  have he := E.dStar_bound MeasurableSet.univ (mul_pos Y.pos P.QQ).le
    (fun _ ht => Y.high_hat ht.2.2)
  have h := Y.D_lower.trans he
  have hc := Y.pos
  rw [div_le_iff₀ (by positivity)] at h
  apply (mul_le_mul_iff_right₀ P.QQ).mp
  unfold Extra.w
  linarith

lemma W_cap (ht : t ∈ P.J) : P.W t ≤ (4*P.L^2*C/P.Q)*P.D t := by
  apply (P.W_upper ht).trans
  apply mul_le_mul_of_nonneg_right _ (P.D_nn ht)
  rw [div_le_div_iff₀ (P.qq ht) P.QQ]
  linarith [mul_le_mul_of_nonneg_left (Y.low t ht) (sq_nonneg P.L)]

lemma W_upper : (∫ t in (0:ℝ)..P.s, P.W t) ≤ 32*P.L^2*C^2*P.amp τ := by
  have hq := P.QQ
  have hc := Y.pos
  have h := intervalIntegral.integral_mono_on (μ:=volume) P.origin
    (P.cW.intervalIntegrable_of_Icc P.origin) ((P.cD.intervalIntegrable_of_Icc P.origin).const_mul _)
    (fun _ ht => Y.W_cap ht)
  rw [intervalIntegral.integral_const_mul] at h
  apply h.trans
  have hd : (∫ t in (0:ℝ)..P.s, P.D t) ≤ 8*C*P.Q*P.amp τ := Y.D_pos
  exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 4*P.L^2*C/P.Q)).trans_eq
    (by field_simp; ring)

end Geometry

end
end NewtonI.Weights
