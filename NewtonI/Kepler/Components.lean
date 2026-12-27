import NewtonI.Kepler.Oscillator

/-! Conversion back to the physical-time variation. The weighted forms
keep the powers of the small radius needed for tidal work. -/
open MeasureTheory Set Function
open scoped RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Kepler.Variation
noncomputable section
set_option maxHeartbeats 1000000

variable {P : Arc} (V : Variation P) {t : ℝ}

lemma γ_le (ht : t ∈ P.I) : |V.γ t| ≤ ‖V.d t‖ := by
  have hr := P.rpos ht
  rw [γ,abs_div,abs_of_pos hr,div_le_iff₀ hr,mul_comm]
  exact norm_inner_le_norm (𝕜:=ℝ) (P.y t) (V.d t)

lemma d_le (t : ℝ) : ‖V.d t‖ ≤ ‖V.X t‖ + |V.θ t| * ‖P.v t‖ := by
  have h := norm_sub_le (V.X t) (V.θ t • P.v t)
  rwa [show V.X t - V.θ t • P.v t = V.d t from add_sub_cancel_right _ _,
    norm_smul,Real.norm_eq_abs] at h

lemma d_scaled (ht : t ∈ P.I) : P.q^2 * (P.a t * ‖V.d t‖) ≤ 3*P.C*V.Y t := by
  have ha := P.apos ht
  have h₁ := mul_le_mul (P.aq ht) (V.X_le t)
    (mul_nonneg P.qpos.le (norm_nonneg _)) P.Cpos.le
  have h₂ := mul_le_mul (P.speed ht) (V.θ_le t)
    (mul_nonneg (sq_nonneg _) (abs_nonneg _)) P.Cpos.le
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (V.d_le t)
    (mul_nonneg (sq_nonneg P.q) ha.le)]

lemma γ_scaled (ht : t ∈ P.I) : P.q^2 * (P.a t * |V.γ t|) ≤ 3*P.C*V.Y t :=
  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (V.γ_le ht) (P.apos ht).le)
    (sq_nonneg _)).trans (V.d_scaled ht)

lemma G_scaled (ht : t ∈ P.I) : P.q^2 * (P.a t * ‖V.G t‖) ≤ 3*P.C^2*V.Y t := by
  have h := (V.drive _ ht).trans (mul_le_mul_of_nonneg_right P.KC (norm_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg P.q) (P.apos ht).le),
    mul_le_mul_of_nonneg_left (V.d_scaled ht) P.Cpos.le]

lemma lam_mul (t : ℝ) : |V.lam t| * P.r t = |V.θ t| := by
  rw [θ,abs_mul,abs_of_nonneg (show 0 ≤ P.r t from norm_nonneg _)]
lemma β_le (t : ℝ) : |V.β t| ≤ |V.B t| + |V.lam t| * |P.m t| := by
  have h := abs_sub (V.B t) (V.lam t * P.m t)
  rwa [show V.B t - V.lam t * P.m t = V.β t from add_sub_cancel_right _ _,abs_mul] at h
lemma β_scaled (ht : t ∈ P.I) : P.q^2*(P.r t*|V.β t|) ≤ 2*P.C*V.Y t := by
  have h₁ := mul_le_mul (P.rad ht) (V.B_le t) (abs_nonneg _) P.Cpos.le
  have h₂ := mul_le_mul (P.m_bound ht) (V.θ_le t)
    (mul_nonneg (sq_nonneg _) (abs_nonneg _)) P.Cpos.le
  rw [← V.lam_mul] at h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (V.β_le t)
    (mul_nonneg (sq_nonneg P.q) (P.rpos ht).le)]

lemma e_le (ht : t ∈ P.I) :
    P.r t * ‖V.e t‖ ≤ ‖V.W t‖ + |V.lam t| * ‖P.L t‖ + |V.γ t| * ‖P.v t‖ := by
  have hw := norm_sub_le (V.W t) (V.lam t • P.L t)
  rw [show V.W t - V.lam t • P.L t = V.w t from add_sub_cancel_right _ _,
    norm_smul,Real.norm_eq_abs] at hw
  have he := norm_sub_le (V.w t) (V.γ t • P.v t)
  rw [show V.w t - V.γ t • P.v t = P.r t • V.e t from add_sub_cancel_left _ _,
    norm_smul,Real.norm_of_nonneg (P.rpos ht).le,norm_smul,Real.norm_eq_abs] at he
  exact he.trans (add_le_add hw le_rfl)

lemma e_scaled (ht : t ∈ P.I) : P.q^2*(P.r t^2*‖V.e t‖) ≤ 5*P.C^2*V.Y t := by
  have h₁ := mul_le_mul (P.rad ht) (V.W_le t) (norm_nonneg _) P.Cpos.le
  have h₂ := mul_le_mul (P.L_bound ht) (V.θ_le t)
    (mul_nonneg (sq_nonneg _) (abs_nonneg _)) P.Cpos.le
  rw [← V.lam_mul] at h₂
  have h₃ := mul_le_mul (P.speed ht) (V.γ_scaled ht)
    (mul_nonneg (sq_nonneg _) (mul_nonneg (P.apos ht).le (abs_nonneg _))) P.Cpos.le
  have he : P.q^2 * (P.r t * (|V.γ t| * ‖P.v t‖)) ≤ 3*P.C^2*V.Y t := by
    rw [← P.a2 t]; linarith only [h₃]
  linarith only [h₁,h₂,he,mul_le_mul_of_nonneg_left (V.e_le ht)
      (mul_nonneg (sq_nonneg P.q) (P.rpos ht).le),
    mul_le_mul_of_nonneg_right (le_self_pow₀ P.C1 (by decide : (2:ℕ) ≠ 0)) (V.Ynn t)]

end
end NewtonI.Kepler.Variation
