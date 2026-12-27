import NewtonI.Kepler.Work

/-! Residual drive of the translated oscillators. In the short-arc
estimate we retain the explicit radius multiplier. -/
open Set Function MeasureTheory
open scoped RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Kepler.Variation
noncomputable section
set_option maxHeartbeats 1000000

variable {P : Arc} (V : Variation P) {t : ℝ}

def size (t : ℝ) := V.Y t + |V.η t|
lemma size_nn (t : ℝ) : 0 ≤ V.size t := add_nonneg (V.Ynn _) (abs_nonneg _)
lemma smallY (t : ℝ) : V.Y t ≤ V.size t := le_add_of_nonneg_right (abs_nonneg _)
lemma smallη (t : ℝ) : |V.η t| ≤ V.size t := le_add_of_nonneg_left (V.Ynn _)
lemma r_mul (ht : t ∈ P.I) {x z : ℝ} (hx : 0 ≤ x)
    (h : P.q^2*(P.a t*x) ≤ z) : P.r t*x ≤ P.C*z := by
  rw [← P.a2 t,sq,mul_assoc]
  exact mul_le_mul (P.aC ht)
    ((le_mul_of_one_le_left (mul_nonneg (P.apos ht).le hx) P.q2).trans h)
    (mul_nonneg (P.apos ht).le hx) P.Cpos.le

lemma rd (ht : t ∈ P.I) : P.r t*‖V.d t‖ ≤ 3*P.C^2*V.Y t := by
  apply (r_mul ht (norm_nonneg _)
    (V.d_scaled ht)).trans_eq
  ring

lemma rG (ht : t ∈ P.I) : P.r t*‖V.G t‖ ≤ 3*P.C^3*V.Y t := by
  apply (r_mul ht (norm_nonneg _)
    (V.G_scaled ht)).trans_eq
  ring

lemma γF (ht : t ∈ P.I) : |V.γ t| * ‖P.F t‖ ≤ 3*P.C^3*V.Y t := by
  linarith only [mul_le_mul (V.γ_le ht) (P.tidal ht) (norm_nonneg _) (norm_nonneg _),
    mul_le_mul_of_nonneg_left (V.rd ht) P.Cpos.le]
lemma θa (ht : t ∈ P.I) : |V.θ t| * P.a t ≤ P.C*V.Y t := by
  rw [mul_comm]
  exact mul_le_mul (P.aC ht) ((le_mul_of_one_le_left (abs_nonneg _) P.q2).trans (V.θ_le t))
    (abs_nonneg _) P.Cpos.le

lemma extra_budget (t : ℝ) : 2*|V.η t| + 8*P.C^3*V.Y t ≤ 10*P.C^3*V.size t := by
  unfold size
  linarith only [abs_nonneg (V.η t),le_mul_of_one_le_left (abs_nonneg (V.η t)) (one_le_pow₀ (n:=3) P.C1),
    mul_nonneg (pow_nonneg P.Cpos.le 3) (V.Ynn t)]

lemma extraB_bound (ht : t ∈ P.I) :
    |V.extraB t| ≤ P.r t*(10*P.C^3*V.size t) := by
  have h₁ : |⟪V.d t,P.F t⟫ + ⟪P.y t,V.G t⟫| ≤ 6*P.C^3*V.Y t := by
    linarith only [V.mixed ht,mul_le_mul_of_nonneg_left (V.rd ht) P.Cpos.le,V.rG ht]
  have h₂ : |V.θ t| * |⟪P.v t,P.F t⟫| ≤ P.C^3*V.Y t := by
    linarith only [mul_le_mul_of_nonneg_left (P.vF ht) (abs_nonneg (V.θ t)),
      mul_le_mul_of_nonneg_left (V.θa ht) (sq_nonneg P.C)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (V.extra_budget t) (P.rpos ht).le)
  rw [extraB]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  simp only [abs_mul,abs_of_pos (P.rpos ht),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (P.rpos ht).le,
    mul_le_mul_of_nonneg_left h₂ (P.rpos ht).le]

lemma extraW_bound (ht : t ∈ P.I) :
    ‖V.extraW t‖ ≤ P.r t*(10*P.C^3*V.size t) := by
  have hr := P.rpos ht
  have hc := P.Cpos
  have h₁ : |⟪P.y t,P.F t⟫| * ‖P.v t‖ ≤ P.r t*P.C^2*P.a t := by
    linarith only [mul_le_mul_of_nonneg_right (P.yF ht) (norm_nonneg (P.v t)),
      mul_le_mul_of_nonneg_left (P.rv ht) (mul_nonneg hr.le hc.le)]
  have h₂ : |P.α t| * ‖P.F t‖ ≤ P.r t*P.C^2*P.a t := by
    linarith only [mul_le_mul (P.α_bound ht) (P.tidal ht) (norm_nonneg _)
      (mul_nonneg hc.le (P.apos ht).le)]
  have h₃ : ‖⟪P.y t,P.F t⟫ • P.v t + P.α t • P.F t‖ ≤ 2*(P.r t*P.C^2*P.a t) := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    linarith only [h₁,h₂]
  apply le_trans _ (mul_le_mul_of_nonneg_left (V.extra_budget t) hr.le)
  rw [extraW]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hr,abs_of_pos (pow_pos hr 2),
    abs_of_pos (by norm_num : (0:ℝ) < 2),show ‖P.y t‖ = P.r t from rfl]
  linarith only [mul_le_mul_of_nonneg_left (V.γF ht) hr.le,
    mul_le_mul_of_nonneg_left (V.rG ht) hr.le,
    mul_le_mul_of_nonneg_left h₃ (abs_nonneg (V.θ t)),
    mul_le_mul_of_nonneg_left (V.θa ht) (mul_nonneg hr.le (sq_nonneg P.C))]

end
end NewtonI.Kepler.Variation
