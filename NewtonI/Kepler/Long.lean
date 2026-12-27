import NewtonI.Kepler.Initial

/-! Long-arc impulse estimate. The term 1/q³ is removed by the
short-arc analysis at the natural Kepler time scale. -/
open Set Function
open scoped RealInnerProductSpace
namespace NewtonI.Kepler
noncomputable section
set_option maxHeartbeats 1100000
namespace Arc
variable (P : Arc) {s t : ℝ}
def wave (K : ℝ) := (11+12*gain K*span K)*(16*K^2)^2
def longCost (K : ℝ) := 3*(16*K^2)*wave K
lemma wave_eq : wave P.K = (11+12*gain P.K*span P.K)*P.C^2 := rfl
lemma wave_pos : 0 < wave P.K := by
  rw [P.wave_eq]; have := P.Cpos; have := P.span_pos; have := P.gain_pos; positivity
lemma long_pos : 0 < longCost P.K := mul_pos (mul_pos (by norm_num) P.Cpos) P.wave_pos
lemma weighted_one (ht : t ∈ P.I) : 1 ≤ P.q*P.a t*P.ω t := by
  have h := mul_pos P.qpos (P.apos ht)
  rw [ω,mul_add,mul_inv_cancel₀ h.ne',mul_one]
  linarith
lemma scaled_length (hs : s ∈ P.I) (ht : t ∈ P.I) :
    P.q * P.elapsed s t ≤ span P.K*(1+P.q^3*|t-s|) := by
  apply (mul_le_mul_of_nonneg_left (P.length hs ht) P.qpos.le).trans
  have := P.qpos
  field_simp
  exact le_of_eq (by ring)
end Arc
namespace Variation
open Arc
variable {P : Arc} (V : Variation P) {t : ℝ} (h : V.d V.s = 0)
include h

lemma base_amplitude :
    P.q^3*P.a V.s*V.Y V.s ≤ 11*P.C^2*‖V.e V.s‖ := by
  have h₁ := mul_le_mul_of_nonneg_left (V.impulse_Y h)
    (mul_nonneg (sq_nonneg P.q) (P.apos V.start).le)
  have h₂ := mul_le_mul_of_nonneg_right (P.rad V.start)
    (mul_nonneg P.Cpos.le (norm_nonneg (V.e V.s)))
  rw [← P.a2] at h₂
  linarith only [h₁,h₂]

theorem wide_amplitude (ht : t ∈ P.I) :
    P.q^3 * P.a V.s * V.Y t ≤ wave P.K * (1+P.q^3*|t-V.s|)*‖V.e V.s‖ := by
  have hp := P.qpos
  have ha := P.apos V.start
  have hb := P.gain_pos
  have he := norm_nonneg (V.e V.s)
  have h₁ := mul_le_mul_of_nonneg_left (V.amplitude ht)
    (show 0 ≤ P.q^3*P.a V.s by positivity)
  have h₂ := mul_le_mul (V.impulse_size h) (P.scaled_length V.start ht)
    (mul_nonneg hp.le (P.elapsed_nn _ _)) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left h₂ hb.le
  rw [mul_add,mul_assoc (P.q^3) (P.a V.s) (V.Y V.s)] at h₁
  have heq : P.q^3*P.a V.s*(gain P.K*V.size V.s/P.q^2*P.elapsed V.s t) =
      gain P.K*(P.a V.s*V.size V.s*(P.q*P.elapsed V.s t)) := by field_simp
  rw [heq] at h₁
  rw [P.wave_eq]
  linarith only [h₁,h₃,V.base_amplitude h,
    show 0 ≤ P.C^2*P.q^3*|t-V.s| * ‖V.e V.s‖ by positivity]

theorem impulse_long (ht : t ∈ P.I) :
    ‖V.d t‖ ≤ longCost P.K * (|t-V.s|+(P.q^3)⁻¹)*P.ω t*P.ω V.s*‖V.e V.s‖ := by
  have hp := P.qpos
  have ha := P.apos V.start
  have hu := P.apos ht
  have hc := P.Cpos
  have he := norm_nonneg (V.e V.s)
  have hw := P.wave_pos
  have ht' := P.weighted_one ht
  have hs' := P.weighted_one V.start
  have h₁ := mul_le_mul_of_nonneg_left (V.d_scaled ht)
    (show 0 ≤ P.q^3*P.a V.s by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (V.wide_amplitude h ht)
    (show 0 ≤ 3*P.C by positivity)
  have h₃ := one_le_mul_of_one_le_of_one_le ht' hs'
  have h₄ := mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ 3*P.C*wave P.K*(1+P.q^3*|t-V.s|)*‖V.e V.s‖ by positivity)
  change _ ≤ 3*P.C*wave P.K*_*_*_*_
  apply (mul_le_mul_iff_right₀ (show 0 < P.q^5*P.a V.s*P.a t by positivity)).mp
  have hcanc : P.q^5*P.a V.s*P.a t*
      (3*P.C*wave P.K*(|t-V.s|+(P.q^3)⁻¹)*P.ω t*P.ω V.s*‖V.e V.s‖) =
      3*P.C*wave P.K*(1+P.q^3*|t-V.s|)*‖V.e V.s‖*
        (P.q*P.a t*P.ω t*(P.q*P.a V.s*P.ω V.s)) := by field_simp; ring
  rw [hcanc]
  linarith only [h₁,h₂,h₄]

end Variation
end
end NewtonI.Kepler
