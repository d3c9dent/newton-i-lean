import NewtonI.Kepler.Oscillation

/-! Initial oscillator data, including the extra small factors specific
to a velocity impulse. -/
open Set Function MeasureTheory
open scoped RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Kepler.Variation
noncomputable section
set_option maxHeartbeats 1200000
variable {P : Arc} (V : Variation P)

lemma lam0 : V.lam V.s = 0 := intervalIntegral.integral_same
lemma θ0 : V.θ V.s = 0 := by rw [θ,V.lam0,zero_mul]
lemma X0 : V.X V.s = V.d V.s := by rw [X,V.θ0,zero_smul,add_zero]
lemma R0 : V.R V.s = V.γ V.s := by rw [R,V.lam0,zero_mul,add_zero]
lemma W0 : V.W V.s = V.w V.s := by rw [W,V.lam0,zero_smul,add_zero]
lemma B0 : V.B V.s = V.β V.s := by rw [B,V.lam0,zero_mul,add_zero]
lemma Z0 : V.Z V.s = V.β V.s := by rw [Z,V.B0,V.θ0,mul_zero,zero_add]
lemma U0 : P.q * ‖V.U V.s‖ = ‖V.D V.s‖ := by
  rw [U,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr P.qpos),
    mul_inv_cancel_left₀ P.qpos.ne']

lemma Y_sum (t : ℝ) :
    V.Y t ≤ 2*‖V.ξ t‖+‖V.W t‖+2*|V.ρ t|+|V.B t|+|V.Z t|+‖V.U t‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [V.Y2,N,← sq_abs (V.B t),← sq_abs (V.Z t),← sq_abs (V.ρ t)]
  have hn := norm_nonneg (V.ξ t)
  have hw := norm_nonneg (V.W t)
  have hr := abs_nonneg (V.ρ t)
  have hb := abs_nonneg (V.B t)
  have hz := abs_nonneg (V.Z t)
  have hu := norm_nonneg (V.U t)
  nlinarith only [sq_nonneg ‖V.ξ t‖,sq_nonneg |V.ρ t|,
    mul_nonneg hn hw,mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn) hw) hr,
    mul_nonneg (show 0 ≤ 2*‖V.ξ t‖+‖V.W t‖+2*|V.ρ t| by positivity) hb,
    mul_nonneg (show 0 ≤ 2*‖V.ξ t‖+‖V.W t‖+2*|V.ρ t|+|V.B t| by positivity) hz,
    mul_nonneg (show 0 ≤ 2*‖V.ξ t‖+‖V.W t‖+2*|V.ρ t|+|V.B t|+|V.Z t| by positivity) hu]

lemma initial_bound : V.Y V.s ≤
    4*P.q*‖V.d V.s‖+2*‖V.U V.s‖+‖V.w V.s‖+2*|V.β V.s| := by
  have h := V.Y_sum V.s
  rw [V.W0,V.B0,V.Z0,ρ,V.R0,abs_mul,abs_of_pos P.qpos,ξ,V.X0] at h
  have hb := norm_add_le (P.q • V.d V.s) ((1/2:ℝ) • V.U V.s)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos P.qpos,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hb
  linarith only [h,hb,mul_le_mul_of_nonneg_left (V.γ_le V.start) P.qpos.le]

variable (h : V.d V.s = 0)
include h

lemma γ0 : V.γ V.s = 0 := by simp [γ,h]
lemma β0 : V.β V.s = ⟪P.y V.s,V.e V.s⟫ := by simp [β,h]
lemma η0 : V.η V.s = ⟪P.v V.s,V.e V.s⟫ := by simp [η,V.γ0 h]
lemma w0 : V.w V.s = P.r V.s • V.e V.s := by simp [w,V.γ0 h]
lemma D0 : V.D V.s = (2*V.η V.s) • P.y V.s -
    (V.β V.s • P.v V.s + P.α V.s • V.e V.s) := by
  simp [D,δL,V.γ0 h,h]

lemma impulse_w : ‖V.w V.s‖ = P.r V.s*‖V.e V.s‖ := by
  rw [V.w0 h,norm_smul,Real.norm_eq_abs,abs_of_pos (P.rpos V.start)]
lemma impulse_β : |V.β V.s| ≤ P.r V.s*‖V.e V.s‖ := by
  rw [V.β0 h]; exact dot_bound _ _
lemma impulse_η : P.a V.s*|V.η V.s| ≤ P.C*‖V.e V.s‖ := by
  rw [V.η0 h]
  linarith only [mul_le_mul_of_nonneg_left (dot_bound (P.v V.s) (V.e V.s)) (P.apos V.start).le,
    mul_le_mul_of_nonneg_right (P.speed V.start) (norm_nonneg (V.e V.s))]
lemma impulse_D : ‖V.D V.s‖ ≤ 4*P.C*P.a V.s*‖V.e V.s‖ := by
  have hb := norm_add_le (V.β V.s • P.v V.s) (P.α V.s • V.e V.s)
  rw [V.D0 h]
  apply (norm_sub_le _ _).trans
  apply (add_le_add le_rfl hb).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change 2*|V.η V.s| * P.r V.s + _ ≤ _
  have ha := P.apos V.start
  have he := norm_nonneg (V.e V.s)
  have h₁ := mul_le_mul_of_nonneg_right (V.impulse_η h) ha.le
  have h₂ := mul_le_mul_of_nonneg_right (V.impulse_β h) (norm_nonneg (P.v V.s))
  have h₃ := mul_le_mul_of_nonneg_right (P.speed V.start) (mul_nonneg ha.le he)
  have h₄ := mul_le_mul_of_nonneg_right (P.α_bound V.start) he
  rw [← P.a2] at h₂ ⊢
  linarith only [h₁,h₂,h₃,h₄]

theorem impulse_Y : P.q*V.Y V.s ≤ 11*P.C*P.a V.s*‖V.e V.s‖ := by
  have hi := V.initial_bound
  rw [h,norm_zero,mul_zero,V.impulse_w h] at hi
  have h₁ := mul_le_mul_of_nonneg_left hi P.qpos.le
  have h₂ := mul_le_mul_of_nonneg_left (V.impulse_β h) P.qpos.le
  have h₃ := mul_le_mul_of_nonneg_right (P.aq V.start)
    (mul_nonneg (P.apos V.start).le (norm_nonneg (V.e V.s)))
  rw [← P.a2] at h₁ h₂
  linarith only [h₁,h₂,h₃,V.U0,V.impulse_D h]

theorem impulse_size : P.a V.s * V.size V.s ≤ 12*P.C^2*‖V.e V.s‖ := by
  have h₁ := (le_mul_of_one_le_left (V.Ynn V.s) P.q1).trans (V.impulse_Y h)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (P.apos V.start).le
  have h₃ := mul_le_mul_of_nonneg_left (P.rC V.start)
    (mul_nonneg P.Cpos.le (norm_nonneg (V.e V.s)))
  rw [← P.a2] at h₃
  rw [size]
  linarith only [h₂,h₃,V.impulse_η h,
    mul_le_mul_of_nonneg_right (le_self_pow₀ P.C1 (by decide : 2 ≠ 0)) (norm_nonneg (V.e V.s))]

end
end NewtonI.Kepler.Variation
