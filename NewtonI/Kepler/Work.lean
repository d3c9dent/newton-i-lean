import NewtonI.Kepler.Components

/-! Tidal work on the energy and eccentricity variations. Both rates
have size independent of the eccentricity of the comparison. -/
open Set Function MeasureTheory
open scoped RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Kepler
noncomputable section
set_option maxHeartbeats 1100000

lemma norm_six (a b c d e f : R3) : ‖a+b-c-d-e-f‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖+‖e‖+‖f‖ := by
  linarith only [norm_add_le a b,norm_sub_le (a+b) c,norm_sub_le (a+b-c) d,
    norm_sub_le (a+b-c-d) e,norm_sub_le (a+b-c-d-e) f]

lemma dot_bound (x y : R3) : |⟪x,y⟫| ≤ ‖x‖*‖y‖ := norm_inner_le_norm (𝕜:=ℝ) x y

namespace Arc
variable (P : Arc) {t : ℝ}
lemma rv (ht : t ∈ P.I) : P.r t*‖P.v t‖ ≤ P.C*P.a t := by
  rw [← P.a2 t]
  linarith only [mul_le_mul_of_nonneg_right (P.speed ht) (P.apos ht).le]
lemma vF (ht : t ∈ P.I) : |⟪P.v t,P.F t⟫| ≤ P.C^2*P.a t := by
  apply (dot_bound _ _).trans
  linarith only [mul_le_mul_of_nonneg_left (P.tidal ht) (norm_nonneg (P.v t)),
    mul_le_mul_of_nonneg_left (P.rv ht) P.Cpos.le]
lemma yF (ht : t ∈ P.I) : |⟪P.y t,P.F t⟫| ≤ P.C*P.r t^2 := by
  apply (dot_bound _ _).trans
  change P.r t*‖P.F t‖ ≤ _
  linarith only [mul_le_mul_of_nonneg_left (P.tidal ht) (P.rpos ht).le]
end Arc

namespace Variation
variable {P : Arc} (V : Variation P) {t : ℝ}
lemma mixed (ht : t ∈ P.I) :
    |⟪V.d t,P.F t⟫+⟪P.y t,V.G t⟫| ≤ P.r t*(P.C*‖V.d t‖+‖V.G t‖) := by
  apply (abs_add_le _ _).trans
  apply (add_le_add (dot_bound _ _) (dot_bound _ _)).trans
  change _ + P.r t*‖V.G t‖ ≤ _
  linarith only [mul_le_mul_of_nonneg_left (P.tidal ht) (norm_nonneg (V.d t))]

lemma ηdot_bound (ht : t ∈ P.I) : P.q^2 * |V.ηdot t| ≤ 8*P.C^3*V.Y t := by
  have hr := P.rpos ht
  have h₁ : P.q^2*P.r t*|⟪V.e t,P.F t⟫| ≤ 5*P.C^3*V.Y t := by
    have h := (dot_bound (V.e t) (P.F t)).trans (mul_le_mul_of_nonneg_left (P.tidal ht)
      (norm_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg P.q) hr.le),
      mul_le_mul_of_nonneg_left (V.e_scaled ht) P.Cpos.le]
  have h₂ : P.q^2*P.r t*|⟪P.v t,V.G t⟫| ≤ 3*P.C^3*V.Y t := by
    have h : P.q^2*P.r t*|⟪P.v t,V.G t⟫| ≤ P.q^2*(P.C*P.a t)*‖V.G t‖ := by
      linarith only [mul_le_mul_of_nonneg_left (dot_bound (P.v t) (V.G t))
          (mul_nonneg (sq_nonneg P.q) hr.le),
        mul_le_mul_of_nonneg_right (P.rv ht) (mul_nonneg (sq_nonneg P.q) (norm_nonneg (V.G t)))]
    linarith only [h,mul_le_mul_of_nonneg_left (V.G_scaled ht) P.Cpos.le]
  rw [ηdot,abs_mul,abs_of_pos hr,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans
    (by linarith only [h₁,h₂])

lemma mixed_v (ht : t ∈ P.I) :
    P.q^2*(|⟪V.d t,P.F t⟫ + ⟪P.y t,V.G t⟫| * ‖P.v t‖) ≤ 6*P.C^3*V.Y t := by
  have hc := P.Cpos
  have h : |⟪V.d t,P.F t⟫ + ⟪P.y t,V.G t⟫| * ‖P.v t‖ ≤
      (P.C*‖V.d t‖ + ‖V.G t‖)*(P.C*P.a t) := by
    apply (mul_le_mul_of_nonneg_right (V.mixed ht) (norm_nonneg _)).trans
    rw [mul_comm (P.r t),mul_assoc]
    exact mul_le_mul_of_nonneg_left (P.rv ht) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg P.q),
    mul_le_mul_of_nonneg_left (V.d_scaled ht) (sq_nonneg P.C),
    mul_le_mul_of_nonneg_left (V.G_scaled ht) hc.le]

lemma Ddot_bound (ht : t ∈ P.I) : P.q^2*‖V.Ddot t‖ ≤ 40*P.C^3*P.r t*V.Y t := by
  have hp := P.Cpos
  have hr := P.rpos ht
  have hy := V.Ynn t
  have h₁ : P.q^2*(|2*⟪V.e t,P.F t⟫+2*⟪P.v t,V.G t⟫| * P.r t) ≤ 16*P.C^3*V.Y t := by
    have h := V.ηdot_bound ht
    rw [ηdot,abs_mul,abs_of_pos hr] at h
    rw [← mul_add,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h]
  have h₂ : P.q^2*(|2*⟪P.v t,P.F t⟫| * ‖V.d t‖) ≤ 6*P.C^3*V.Y t := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [mul_le_mul_of_nonneg_right (P.vF ht)
        (mul_nonneg (sq_nonneg P.q) (norm_nonneg (V.d t))),
      mul_le_mul_of_nonneg_left (V.d_scaled ht) (sq_nonneg P.C)]
  have h₄ : P.q^2*(|⟪P.y t,P.F t⟫| * ‖V.e t‖) ≤ 5*P.C^3*V.Y t := by
    linarith only [mul_le_mul_of_nonneg_right (P.yF ht)
        (mul_nonneg (sq_nonneg P.q) (norm_nonneg (V.e t))),
      mul_le_mul_of_nonneg_left (V.e_scaled ht) hp.le]
  have h₅ : P.q^2*(|V.β t| * ‖P.F t‖) ≤ 2*P.C^3*V.Y t := by
    linarith only [mul_le_mul_of_nonneg_left (P.tidal ht)
        (mul_nonneg (sq_nonneg P.q) (abs_nonneg (V.β t))),
      mul_le_mul_of_nonneg_left (V.β_scaled ht) hp.le,
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ P.C1 (by decide : 2 ≤ 3)) hy]
  have h₆ : P.q^2*(|P.α t| * ‖V.G t‖) ≤ 3*P.C^3*V.Y t := by
    linarith only [mul_le_mul_of_nonneg_right (P.α_bound ht)
        (mul_nonneg (sq_nonneg P.q) (norm_nonneg (V.G t))),
      mul_le_mul_of_nonneg_left (V.G_scaled ht) hp.le]
  rw [Ddot,norm_smul,Real.norm_of_nonneg hr.le,mul_left_comm,
    show 40*P.C^3*P.r t*V.Y t = P.r t*(40*P.C^3*V.Y t) by ring]
  apply mul_le_mul_of_nonneg_left _ hr.le
  apply (mul_le_mul_of_nonneg_left (norm_six _ _ _ _ _ _) (sq_nonneg P.q)).trans
  simp only [norm_smul,Real.norm_eq_abs,show ‖P.y t‖ = P.r t from rfl]
  linarith only [h₁,h₂,V.mixed_v ht,h₄,h₅,h₆,mul_nonneg (pow_nonneg hp.le 3) hy]

end Variation
end
end NewtonI.Kepler
