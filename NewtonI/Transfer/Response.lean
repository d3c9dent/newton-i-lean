import NewtonI.Transfer.Monotone

/-! Response of every solution of the scaled coefficient inequality, on
every subinterval in both time directions. The gain is paid only once. -/
open Set Function
open scoped RealInnerProductSpace
namespace NewtonI.Transfer
noncomputable section
set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {δ τ C a b l r T : ℝ} {x v f : ℝ → E}

def factor (δ τ C : ℝ) := gain (major δ τ C)

lemma factor_ge (hd : 0 < δ) (τ C l r : ℝ) : 1 ≤ factor δ τ C l r :=
  gain_ge (major_pos hd τ C) (major_mono hd τ C) _ _

lemma factor_mono (hd : 0 < δ) {s t : ℝ} (h : uIcc l r ⊆ uIcc s t) :
    factor δ τ C l r ≤ factor δ τ C s t :=
  gain_mono (major_pos hd τ C) (major_mono hd τ C) h

namespace Scaled
variable (S : Scaled δ τ C a b x v f)
include S

lemma velocity (hl : l ∈ Icc a b) (hr : r ∈ Icc a b) :
    ‖v r‖ ≤ factor δ τ C l r * (‖x l‖ / width δ τ l + ‖v l‖) := by
  have hp := width_pos S.δpos τ l
  have hd := factor_ge S.δpos τ C l r
  have hs : 0 ≤ factor δ τ C l r := zero_le_one.trans hd
  apply le_of_sq_le_sq _ (by positivity)
  have h₁ : ‖v r‖^2 ≤ sizeSq δ τ x v r := le_add_of_nonneg_left (sq_nonneg _)
  apply (h₁.trans (S.transfer_sq hl hr)).trans
  rw [mul_pow]
  refine mul_le_mul (le_self_pow₀ hd (by decide : 2 ≠ 0)) ?_ (sizeSq_nn _ _ _ _ _) (sq_nonneg _)
  rw [sizeSq,shrink_norm S.δpos]
  nlinarith [mul_nonneg (div_nonneg (norm_nonneg (x l)) hp.le) (norm_nonneg (v l))]

lemma position (hl : l ∈ Icc a b) (hr : r ∈ Icc a b) :
    ‖x r - x l‖ ≤ factor δ τ C l r * (‖x l‖ / width δ τ l + ‖v l‖) * |r-l| := by
  have h := uIcc_subset_Icc hl hr
  have hd := width_pos S.δpos τ l
  have hv (t) (ht : t ∈ uIcc l r) :
      ‖v t‖ ≤ factor δ τ C l r * (‖x l‖ / width δ τ l + ‖v l‖) :=
    (S.velocity hl (h ht)).trans (mul_le_mul_of_nonneg_right
      (factor_mono S.δpos (uIcc_subset_uIcc_left ht)) (by positivity))
  rw [← Real.norm_eq_abs]
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (S.dx t (h ht)).mono h) hv left_mem_uIcc right_mem_uIcc

theorem impulse (hl : l ∈ Icc a b) (hr : r ∈ Icc a b) (hx : x l = 0) :
    ‖x r‖ ≤ |r-l| * factor δ τ C l r * ‖v l‖ := by
  have h := S.position hl hr
  rw [hx,sub_zero,norm_zero,zero_div,zero_add] at h
  exact h.trans_eq (by ring)

theorem phase (hd : δ ≤ 1) (ht : |r-l| ≤ 1) (hl : l ∈ Icc a b) (hr : r ∈ Icc a b) :
    ‖x r‖ + ‖v r‖ ≤ (3*factor δ τ C l r/δ)*(‖x l‖+‖v l‖) := by
  have hw := width_pos S.δpos τ l
  have hδ := S.δpos
  have hfac := factor_ge S.δpos τ C l r
  have hfac' : 0 ≤ factor δ τ C l r := by linarith
  let M := (factor δ τ C l r/δ)*(‖x l‖+‖v l‖)
  have hr' : factor δ τ C l r * (‖x l‖ / width δ τ l + ‖v l‖) ≤ M := by
    unfold M
    rw [div_mul_eq_mul_div,mul_div_assoc,add_div]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (div_le_div₀ (norm_nonneg _) le_rfl hδ (le_add_of_nonneg_right (abs_nonneg _)))
      (le_div_self (norm_nonneg _) hδ hd)) hfac'
  have hx : ‖x l‖ ≤ M :=
    le_trans (le_add_of_nonneg_right (norm_nonneg _))
      (le_mul_of_one_le_left (by positivity) ((one_le_div hδ).mpr (hd.trans hfac)))
  have h₁ := (S.position hl hr).trans (mul_le_of_le_one_right (by positivity) ht)
  rw [norm_sub_rev] at h₁
  have h₂ := S.velocity hl hr
  apply le_trans (b:=3*M) _ (le_of_eq (by unfold M; ring))
  linarith [norm_le_norm_add_norm_sub (x l) (x r)]

end Scaled

theorem factor_product {ι : Type*} (hd : 0 < δ) (hd' : δ ≤ 1) (ht : τ ∈ Icc 0 T)
    (hT : T ≤ 1) (S : Finset ι) (l r : ι → ℝ)
    (hl : ∀ i ∈ S, l i ∈ Icc 0 T) (hr : ∀ i ∈ S, r i ∈ Icc 0 T)
    (h : (↑S : Set ι).PairwiseDisjoint
      (fun i => Ioo (min (l i) (r i)) (max (l i) (r i)))) :
    ∏ i ∈ S, factor δ τ C (l i) (r i) ≤ (2/δ)^(2*rate C) :=
  (gain_product (major_pos hd τ C) (major_mono hd τ C) S l r (ht.1.trans ht.2)
    hl hr h).trans (gain_span hd hd' ht hT _)

end
end NewtonI.Transfer
