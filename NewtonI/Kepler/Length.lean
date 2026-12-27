import NewtonI.Kepler.Elapsed

/-! The estimate (kstime) on every segment, the square-integrable
weight, and its polynomial pointwise bound. -/
open MeasureTheory Set Function Filter
open scoped Topology RealInnerProductSpace
namespace NewtonI.Kepler.Arc
open Transfer
noncomputable section
set_option maxHeartbeats 850000

variable (P : Arc) {s t b : ℝ}

def span (K : ℝ) := 2*(16*K^2)^3
def ω (t : ℝ) := 1+(P.q*P.a t)⁻¹

lemma span_eq : span P.K = 2*P.C^3 := rfl
lemma span_pos : 0 < span P.K := by rw [P.span_eq]; have := P.Cpos; positivity
lemma span_one : 1 ≤ span P.K := by rw [P.span_eq]; linarith [one_le_pow₀ (n:=3) P.C1]

lemma virial_lower (ht : t ∈ P.I) :
    -(4*P.C^3*P.q^2) ≤ 2*P.h t+⟪P.y t,P.F t⟫ := by
  have hc := P.Cpos
  have hr := P.rpos ht
  have h1 := (P.yF ht).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr.le (P.rC ht) 2) hc.le)
  have h2 : P.C ≤ P.C^3 := le_self_pow₀ P.C1 (by decide)
  linarith only [(abs_le.mp (P.hC ht)).1,(abs_le.mp h1).1,
    mul_le_mul_of_nonneg_right h2 (sq_nonneg P.q),
    le_mul_of_one_le_right (pow_nonneg hc.le 3) P.q2,
    mul_nonneg (pow_nonneg hc.le 3) (sq_nonneg P.q)]

lemma qα (ht : t ∈ P.I) : |P.α t| ≤ P.C^2*P.q⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ P.qpos]
  linarith only [mul_le_mul_of_nonneg_right (P.α_bound ht) P.qpos.le,
    mul_le_mul_of_nonneg_left (P.aq ht) P.Cpos.le]

lemma length_forward (hs : s ∈ P.I) (ht : t ∈ P.I) (h : s ≤ t) :
    P.elapsed s t ≤ span P.K * (P.q^2 * (t-s) + P.q⁻¹) := by
  let G (v : ℝ) := P.α v-2*P.clock v
  let g (v : ℝ) := 2*P.h v+⟪P.y v,P.F v⟫
  have hd (u) (hu : u ∈ P.I) : HasDerivWithinAt G (g u) P.I u := by
    refine ((P.reg.orbit.dvirial hu).sub ((P.clock_deriv hu).const_mul 2)).congr_deriv ?_
    change 2*P.h u + 2*(P.r u)⁻¹ + _ - 2*(P.r u)⁻¹ = _
    unfold g; ring
  have hb := growth hd (fun _ hu => P.virial_lower hu) hs ht h
  rw [P.elapsed_le_of_le hs ht h,P.span_eq]
  have h₁ := (abs_le.mp (P.qα hs)).1
  have h₂ := (abs_le.mp (P.qα ht)).2
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ P.C1 (by decide : 2 ≤ 3))
    (inv_pos.mpr P.qpos).le
  unfold G at hb
  linarith only [hb,h₁,h₂,h₃,mul_nonneg (sq_nonneg P.C) (inv_pos.mpr P.qpos).le]

theorem length (hs : s ∈ P.I) (ht : t ∈ P.I) :
    P.elapsed s t ≤ span P.K * (P.q^2 * |t-s| + P.q⁻¹) := by
  rcases le_total s t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact P.length_forward hs ht h
  · rw [P.elapsed_symm,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact P.length_forward ht hs h

lemma duration (hs : s ∈ P.I) (ht : t ∈ P.I) : |t-s| ≤ 1 :=
  abs_sub_le_iff.mpr ⟨by linarith [P.short,ht.2,hs.1],by linarith [P.short,hs.2,ht.1]⟩

lemma elapsed_bound (hs : s ∈ P.I) (ht : t ∈ P.I) :
    P.elapsed s t ≤ 2*span P.K * P.q^2 := by
  have hi := (inv_le_one_of_one_le₀ P.q1).trans P.q2
  apply (P.length hs ht).trans
  rw [mul_comm (2:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ P.span_pos.le
  linarith only [hi,mul_le_mul_of_nonneg_left (P.duration hs ht) (sq_nonneg P.q)]

lemma ω_one (ht : t ∈ P.I) : 1 ≤ P.ω t :=
  le_add_of_nonneg_right (inv_pos.mpr (mul_pos P.qpos (P.apos ht))).le
lemma cω : ContinuousOn P.ω P.I :=
  continuousOn_const.add ((continuousOn_const.mul P.ca).inv₀
    (fun _ ht => (mul_pos P.qpos (P.apos ht)).ne'))

lemma ωsq (t : ℝ) : P.ω t^2 ≤ 2+2*(P.q^2)⁻¹*(P.r t)⁻¹ := by
  have he : ((P.q*P.a t)⁻¹)^2 = (P.q^2)⁻¹*(P.r t)⁻¹ := by
    rw [inv_pow,mul_pow,P.a2,mul_inv]
  rw [ω]
  linarith only [he,sq_nonneg (1-(P.q*P.a t)⁻¹)]

theorem ω_integral : (∫ t in P.I, P.ω t^2) ≤ 2 + 4*span P.K := by
  let c := 2*(P.q^2)⁻¹
  have hp := P.qpos
  have hc : 0 ≤ c := by unfold c; positivity
  have hint : (∫ t in P.I, (P.r t)⁻¹) = P.elapsed 0 P.T := by
    rw [P.elapsed_le_of_le P.zero P.endpt P.time,clock,clock,intervalIntegral.integral_same,
      sub_zero,intervalIntegral.integral_of_le P.time,integral_Icc_eq_integral_Ioc]
  have ht : (∫ _t in P.I, (2:ℝ)) = 2*P.T := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le P.time,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_comm]
  have hi : IntegrableOn (fun t => c*(P.r t)⁻¹) P.I volume :=
    (continuousOn_const.mul P.inv_cont).integrableOn_Icc
  have hj : IntegrableOn (fun _ => (2:ℝ)) P.I volume := continuousOn_const.integrableOn_Icc
  apply (setIntegral_mono_on (P.cω.pow 2).integrableOn_Icc (hj.add hi)
    measurableSet_Icc (fun t _ => P.ωsq t)).trans
  change (∫ t in P.I, 2+c*(P.r t)⁻¹) ≤ _
  rw [integral_add hj hi,integral_const_mul,hint,ht]
  have h₁ := mul_le_mul_of_nonneg_left (P.elapsed_bound P.zero P.endpt) hc
  have h₂ : c*(2*span P.K*P.q^2) = 4*span P.K := by unfold c; field_simp; ring
  linarith only [h₁,h₂,P.short]

lemma ω_bound (hb : 2 ≤ b) (hr : Binary.threshold b ≤ P.r t) (ht : t ∈ P.I) :
    P.ω t ≤ b^11 := by
  have hp : 0 < b := by linarith
  have h₁ : 1 ≤ P.a t*b^10 := by
    apply le_of_sq_le_sq _ (mul_pos (P.apos ht) (by positivity)).le
    rw [one_pow,mul_pow,P.a2,← pow_mul]
    unfold Binary.threshold at hr
    have h₂ := (div_le_iff₀ (by positivity : 0 < b^20)).mp hr
    norm_num; linarith
  have h₂ : (P.q*P.a t)⁻¹ ≤ b^10 := by
    rw [inv_le_iff_one_le_mul₀ (mul_pos P.qpos (P.apos ht)),mul_comm (b^10),mul_assoc]
    exact one_le_mul_of_one_le_of_one_le P.q1 h₁
  rw [ω,pow_succ]
  linarith [mul_le_mul_of_nonneg_left hb (pow_nonneg hp.le 10),one_le_pow₀ (n:=10)
    (show 1 ≤ b by linarith)]

end
end NewtonI.Kepler.Arc
