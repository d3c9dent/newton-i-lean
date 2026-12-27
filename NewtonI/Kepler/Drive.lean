import NewtonI.Kepler.Forcing

/-! Pointwise bounds for the translated oscillator drives. -/
open Set Function MeasureTheory
open scoped RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Kepler.Variation
noncomputable section
set_option maxHeartbeats 950000
variable {P : Arc} (V : Variation P) {t : ℝ}

def allowance (t : ℝ) := P.C^4*V.size t

lemma allowance_nn (t : ℝ) : 0 ≤ V.allowance t := mul_nonneg (by positivity) (V.size_nn t)
lemma cost (t : ℝ) {j : ℕ} (h : j ≤ 4) : P.C^j*V.Y t ≤ V.allowance t :=
  mul_le_mul (pow_le_pow_right₀ P.C1 h) (V.smallY _) (V.Ynn _) (by positivity)
lemma cost_r (ht : t ∈ P.I) : P.C^3*P.r t*V.Y t ≤ V.allowance t := by
  apply le_trans _ (V.cost t (le_refl 4))
  linarith only [mul_le_mul_of_nonneg_right (P.rC ht)
    (mul_nonneg (pow_nonneg P.Cpos.le 3) (V.Ynn t))]
lemma Ud_bound (ht : t ∈ P.I) : P.q^2*‖V.Ud t‖ ≤ 40*V.allowance t := by
  have hp := P.qpos
  rw [Ud,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ P.q⁻¹),inv_mul_eq_div]
  have h := div_le_self (norm_nonneg (V.Ddot t)) P.q1
  linarith only [V.Ddot_bound ht,V.cost_r ht,mul_le_mul_of_nonneg_left h (sq_nonneg P.q)]

lemma qθr (ht : t ∈ P.I) :
    P.q^2*(P.q*|V.θ t| *(P.C*P.r t^2)) ≤ V.allowance t := by
  have hr := P.rpos ht
  have hc := P.Cpos
  have h₁ : P.q*P.r t ≤ P.C := by
    linarith only [P.rad ht,mul_le_mul_of_nonneg_right (le_self_pow₀ P.q1
      (by decide : (2:ℕ) ≠ 0)) hr.le]
  have h₂ := mul_le_mul h₁ (P.rC ht) hr.le hc.le
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul h₂ (V.θ_le t)
    (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (by positivity)) hc.le,V.cost t (by decide : 3 ≤ 4)]

lemma ρd_bound (ht : t ∈ P.I) : P.q^2*|V.ρd t| ≤ V.allowance t := by
  simp only [ρd,abs_mul,abs_of_pos P.qpos]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P.yF ht)
    (mul_nonneg P.qpos.le (abs_nonneg _))) (sq_nonneg _)).trans (V.qθr ht)

lemma ξd_bound (ht : t ∈ P.I) : P.q^2*‖V.ξd t‖ ≤ 21*V.allowance t := by
  have hr := P.rpos ht
  have h := mul_le_mul_of_nonneg_left (P.tidal ht)
    (mul_nonneg (sq_nonneg P.q) (mul_nonneg (mul_nonneg P.qpos.le (abs_nonneg (V.θ t))) hr.le))
  unfold ξd
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos P.qpos,abs_of_pos hr,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith only [h,V.qθr ht,V.Ud_bound ht]

lemma extra_cost (ht : t ∈ P.I) :
    P.q^2*(P.r t*(10*P.C^3*V.size t)) ≤ 10*V.allowance t := by
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_right (P.rad ht)
    (mul_nonneg (pow_nonneg P.Cpos.le 3) (V.size_nn t))]

lemma Wd_bound (ht : t ∈ P.I) : P.q^2*‖V.Wd t‖ ≤ 14*V.allowance t := by
  unfold Wd
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul (P.defect ht) (V.X_le t)
      (mul_nonneg P.qpos.le (norm_nonneg _)) P.Cpos.le,
    mul_le_mul_of_nonneg_left (V.extraW_bound ht) (sq_nonneg P.q),V.extra_cost ht,
    V.cost t (by decide : 1 ≤ 4)]

lemma Zd_bound (ht : t ∈ P.I) : P.q^2*|V.Zd t| ≤ 12*V.allowance t := by
  unfold Zd
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul (P.defect ht) (V.R_le t)
      (mul_nonneg P.qpos.le (abs_nonneg _)) P.Cpos.le,
    mul_le_mul_of_nonneg_left (V.extraB_bound ht) (sq_nonneg P.q),V.extra_cost ht,
    V.cost t (by decide : 1 ≤ 4)]

end
end NewtonI.Kepler.Variation
