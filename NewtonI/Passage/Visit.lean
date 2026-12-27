import NewtonI.Passage.Weights

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

namespace Arc
variable (P : Arc) {t : ℝ}

/-! A short interval ending at closest approach supplies the lower
bound unless the pair starts within twice its minimum radius. -/
open Weights

def visit := P.h/P.V
lemma visit_pos : 0 < P.visit := div_pos P.h_pos P.V_pos
lemma visit_eq : P.V*P.Q*P.visit = P.p := by
  have hv := P.V_pos
  have hq := P.QQ
  unfold visit h
  field_simp

lemma visit_radius (ht : t ∈ P.J₀) (hv : |t-P.τ| ≤ P.visit) : P.r t ≤ 2*P.p := by
  linarith [P.radius_inc ht,P.visit_eq,mul_le_mul_of_nonneg_left hv (mul_pos P.V_pos P.QQ).le]

lemma visit_start (h : 2*P.p < P.r 0) : P.visit ≤ P.τ := by
  by_contra! hh
  exact h.not_ge (P.visit_radius P.zero (by rw [zero_sub,abs_neg,abs_of_nonneg P.nearest.1]; exact hh.le))

lemma visit_D (h : 2*P.p < P.r 0) :
    P.Q * P.A / (8*P.V) ≤ ∫ t in (0:ℝ)..P.s, P.D t := by
  have h₀ := sub_nonneg.mpr (P.visit_start h)
  have h₁ : P.τ-P.visit ≤ P.τ := sub_le_self _ P.visit_pos.le
  have h₂ := P.nearest.2
  have sub := Icc_subset_Icc h₀ h₂
  have hr (x) (hx : x ∈ Icc (P.τ-P.visit) P.τ) :
      P.m * ((2*P.p)^3)⁻¹ ≤ P.D x := by
    have hrad := P.visit_radius (sub hx) (abs_le.mpr
      ⟨by linarith [hx.1],by linarith [hx.2,P.visit_pos]⟩)
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (P.rr (sub hx)) 3)
      (pow_le_pow_left₀ (P.rr (sub hx)).le hrad 3)) P.mm.le
  have he := intervalIntegral.integral_mono_on h₁ intervalIntegrable_const
    (Integrate.on_sub P.cD h₀ h₂ h₁) hr
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel] at he
  apply le_trans _ (he.trans (intervalIntegral.integral_mono_interval h₀ h₁ h₂
    (Eventually.of_forall fun t => P.D_nonneg t) (P.cD.intervalIntegrable_of_Icc P.orbit.time)))
  have hp := P.pp
  have hq := P.QQ
  have hv := P.V_pos
  unfold A visit Arc.h
  field_simp
  linarith

lemma W_controls (A : Parameters) (ht : t ∈ P.J₀) :
    P.D t ≤ P.V*P.Q*(P.pulse A).W t :=
  ((P.pulse A).qD ht).trans
    (mul_le_mul_of_nonneg_right (P.speed_scale ht).2 ((P.pulse A).W_nn ht))

lemma D_raw (A : Parameters) :
    (∫ t in (0:ℝ)..P.s, P.D t) ≤ P.V*P.Q*((P.pulse A).Z*(P.pulse A).raw.pos) := by
  let B := P.pulse A
  have hv := mul_pos P.V_pos P.QQ
  have he := intervalIntegral.integral_mono_on (μ:=volume) P.orbit.time
    (P.cD.intervalIntegrable_of_Icc P.orbit.time)
    ((B.crate.intervalIntegrable_of_Icc B.origin).const_mul (P.V*P.Q))
    (fun x hx => (P.W_controls A hx).trans (mul_le_mul_of_nonneg_left (B.W_rate hx) hv.le))
  rw [intervalIntegral.integral_const_mul] at he
  apply he.trans_eq
  change _ = P.V*P.Q*(B.Z*(∫ t in (0:ℝ)..B.s, B.rate t/B.Z))
  rw [intervalIntegral.integral_div,mul_div_cancel₀ _ B.ZZ.ne']; rfl

lemma visit_raw (A : Parameters) (h : 2*P.p < P.r 0) :
    P.A/(8*P.V^2) ≤ (P.pulse A).Z*(P.pulse A).raw.pos := by
  apply (mul_le_mul_iff_right₀ (mul_pos P.V_pos P.QQ)).mp
  apply le_trans _ ((P.visit_D h).trans (P.D_raw A))
  have hv := P.V_pos
  field_simp
  exact le_rfl

end Arc

end
end NewtonI.Passage
