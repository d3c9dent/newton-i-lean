import NewtonI.Transfer.Product

/-! Weighted variational energy in a real Hilbert space. It applies
also to a direct sum with arbitrary bounded positional perturbations.
The estimate uses no sign or symmetry of the added coefficient. -/
open MeasureTheory Set Function Filter
open scoped Topology RealInnerProductSpace
namespace NewtonI.Transfer
noncomputable section
set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {δ τ C a b t σ : ℝ} {x v f : ℝ → E}

structure Scaled (δ τ C a b : ℝ) (x v f : ℝ → E) : Prop where
  δpos : 0 < δ
  Cnn : 0 ≤ C
  dx : ∀ t ∈ Icc a b, HasDerivWithinAt x (v t) (Icc a b) t
  dv : ∀ t ∈ Icc a b, HasDerivWithinAt v (f t) (Icc a b) t
  coeff : ∀ t ∈ Icc a b, (width δ τ t)^2 * ‖f t‖ ≤ C*‖x t‖

def shrink (δ τ : ℝ) (x : ℝ → E) (t : ℝ) := (width δ τ t)⁻¹ • x t
def sizeSq (δ τ : ℝ) (x v : ℝ → E) (t : ℝ) := ‖shrink δ τ x t‖^2 + ‖v t‖^2

lemma shrink_norm (hd : 0 < δ) (τ : ℝ) (x : ℝ → E) (t : ℝ) :
    ‖shrink δ τ x t‖ = ‖x t‖ / width δ τ t := by
  have h := width_pos hd τ t
  rw [shrink,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (width δ τ t)⁻¹),
    inv_mul_eq_div]

lemma sizeSq_nn (δ τ : ℝ) (x v : ℝ → E) (t : ℝ) : 0 ≤ sizeSq δ τ x v t :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma paired_estimate {X V Y Z : E} {w : ℝ} (hc : 0 ≤ C) (hw : 0 < w)
    (hy : w * ‖Y‖ ≤ ‖V‖ + ‖X‖) (hz : w * ‖Z‖ ≤ C*‖X‖) :
    |w*(2*⟪X,Y⟫ + 2*⟪V,Z⟫)| ≤ (C+3)*(‖X‖^2+‖V‖^2) := by
  have h1 := norm_inner_le_norm (𝕜:=ℝ) X Y
  have h2 := norm_inner_le_norm (𝕜:=ℝ) V Z
  rw [Real.norm_eq_abs] at h1 h2
  rw [abs_mul,abs_of_pos hw]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hw.le).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_left h1 hw.le,mul_le_mul_of_nonneg_left h2 hw.le,
    mul_le_mul_of_nonneg_left hy (norm_nonneg X),mul_le_mul_of_nonneg_left hz (norm_nonneg V),
    sq_nonneg (‖X‖-‖V‖),mul_nonneg hc (sq_nonneg (‖X‖-‖V‖)),sq_nonneg ‖V‖]

namespace Scaled
variable (S : Scaled δ τ C a b x v f)
include S

lemma restrict {l r : ℝ} (h : Icc l r ⊆ Icc a b) : Scaled δ τ C l r x v f :=
  ⟨S.δpos,S.Cnn,fun t ht => (S.dx t (h ht)).mono h,fun t ht => (S.dv t (h ht)).mono h,
   fun t ht => S.coeff t (h ht)⟩

lemma size_deriv (P : Piece δ τ a b σ) (ht : t ∈ Icc a b) :
    ∃ z, HasDerivWithinAt (sizeSq δ τ x v) z (Icc a b) t ∧
      |width δ τ t * z| ≤ (C+3)*sizeSq δ τ x v t := by
  let w := width δ τ t
  have hp : 0 < w := width_pos S.δpos τ t
  let Y := w⁻¹ • v t + (-σ/w^2) • x t
  have hd : HasDerivWithinAt (shrink δ τ x) Y (Icc a b) t :=
    ((P.dw t ht).inv hp.ne').smul (S.dx t ht)
  have hy : w * ‖Y‖ ≤ ‖v t‖ + ‖shrink δ τ x t‖ := by
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hp.le).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ w⁻¹),
      Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (pow_pos hp 2),shrink_norm S.δpos]
    change _ ≤ ‖v t‖ + ‖x t‖ / w
    field_simp
    linarith [mul_le_mul_of_nonneg_right P.slope (norm_nonneg (x t))]
  have hz : w * ‖f t‖ ≤ C*‖shrink δ τ x t‖ := by
    rw [shrink_norm S.δpos]
    change _ ≤ C * (‖x t‖ / w)
    rw [← mul_div_assoc,le_div_iff₀ hp]
    linarith [show w^2 * ‖f t‖ ≤ C * ‖x t‖ from S.coeff t ht]
  exact ⟨_,hd.norm_sq.add (S.dv t ht).norm_sq,paired_estimate S.Cnn hp hy hz⟩

end Scaled
end
end NewtonI.Transfer
