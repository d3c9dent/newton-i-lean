import NewtonI.Kepler.Drive

/-! Two separate energy inequalities. The first retains the small
factor multiplying the input energy variation on a short time arc. -/
open Set Function MeasureTheory
open scoped RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Kepler.Variation
noncomputable section
set_option maxHeartbeats 1100000
variable {P : Arc} (V : Variation P) {t : ℝ}

lemma pair_cost {q Y M : ℝ} {x y : R3}
    (h : ‖x‖ ≤ Y) (hh : q^2*‖y‖ ≤ M) :
    q^2*|⟪x,y⟫| ≤ Y*M := by
  linarith only [mul_le_mul_of_nonneg_left (dot_bound x y) (sq_nonneg q),
    mul_le_mul h hh (mul_nonneg (sq_nonneg _) (norm_nonneg _))
      ((norm_nonneg _).trans h)]
lemma scalar_cost {q Y M x y : ℝ}
    (h : |x| ≤ Y) (hh : q^2*|y| ≤ M) :
    q^2*(|x| * |y|) ≤ Y*M := by
  linarith only [mul_le_mul h hh (mul_nonneg (sq_nonneg _) (abs_nonneg _))
    ((abs_nonneg _).trans h)]

lemma abs_six (a b c d e f : ℝ) :
    |a+b+c+d+e+f| ≤ |a|+|b|+|c|+|d|+|e|+|f| := by
  linarith only [abs_add_le a b,abs_add_le (a+b) c,abs_add_le (a+b+c) d,
    abs_add_le (a+b+c+d) e,abs_add_le (a+b+c+d+e) f]

theorem Nd_bound (ht : t ∈ P.I) :
    P.q^2*|V.Nd t| ≤ 256*P.C^4*V.Y t*V.size t := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := V.parts t
  have hξ := pair_cost h1 (V.ξd_bound ht)
  have hw := pair_cost h2 (V.Wd_bound ht)
  have hρ := scalar_cost h3 (V.ρd_bound ht)
  have hb := scalar_cost h4 (V.Zd_bound ht)
  have hz := scalar_cost h5 (V.Zd_bound ht)
  have hu := pair_cost h6 (V.Ud_bound ht)
  have hnn := mul_nonneg (V.Ynn t) (V.allowance_nn t)
  unfold allowance at *
  unfold Nd
  apply (mul_le_mul_of_nonneg_left (abs_six _ _ _ _ _ _) (sq_nonneg _)).trans
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hξ,hw,hρ,hb,hz,hu,hnn]

lemma total_eq (t : ℝ) : V.total t = V.Y t^2 + |V.η t|^2 := by
  rw [total,V.Y2,sq_abs]
lemma size_sq (t : ℝ) : V.size t^2 ≤ 2*V.total t := by
  rw [size,V.total_eq]
  linarith only [sq_nonneg (V.Y t - |V.η t|)]
lemma η_total (t : ℝ) : |V.η t|^2 ≤ V.total t := by
  rw [V.total_eq]; exact le_add_of_nonneg_left (sq_nonneg _)
lemma Y_total (t : ℝ) : V.Y t^2 ≤ V.total t := by
  rw [V.total_eq]; exact le_add_of_nonneg_right (sq_nonneg _)

theorem total_bound (ht : t ∈ P.I) :
    P.q^2 * |V.Nd t + 2*V.η t*V.ηdot t| ≤ 512*P.C^4 * V.total t := by
  have he : P.q^2 * |V.ηdot t| ≤ 8*P.C^4*V.Y t := by
    linarith only [V.ηdot_bound ht,mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ P.C1 (by decide : 3 ≤ 4)) (V.Ynn t)]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hn := V.Nd_bound ht
  unfold size at hn
  rw [V.total_eq]
  linarith only [hn,mul_le_mul_of_nonneg_left he (abs_nonneg (V.η t)),
    mul_nonneg (show 0 ≤ P.C^4 by positivity) (sq_nonneg (V.Y t - |V.η t|)),
    mul_nonneg (show 0 ≤ P.C^4 by positivity) (sq_nonneg (V.Y t)),
    mul_nonneg (show 0 ≤ P.C^4 by positivity) (sq_nonneg |V.η t|)]

end
end NewtonI.Kepler.Variation
