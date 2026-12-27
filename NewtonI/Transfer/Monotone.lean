import NewtonI.Transfer.Scaled

/-! Control in both directions of time by two monotone scalar energies. -/
open Set Function
open scoped RealInnerProductSpace
namespace NewtonI.Transfer
noncomputable section
set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {δ τ C a b t σ l r : ℝ} {x v f : ℝ → E}

def rate (C : ℝ) := ⌈C+3⌉₊+1
def major (δ τ C : ℝ) (t : ℝ) := weight δ τ (rate C) t

lemma rate_le (C : ℝ) : C+3 ≤ (rate C : ℝ) := by
  unfold rate
  push_cast
  linarith [Nat.le_ceil (C+3)]
lemma major_pos (hd : 0 < δ) (τ C t : ℝ) : 0 < major δ τ C t := weight_pos hd _ _ _
lemma major_mono (hd : 0 < δ) (τ C : ℝ) : Monotone (major δ τ C) := weight_mono hd _ _

lemma Piece.dmajor (P : Piece δ τ a b σ) (C : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (major δ τ C) ((rate C:ℝ)*major δ τ C t / width δ τ t) (Icc a b) t := by
  refine ((P.dg t ht).pow (rate C)).congr_deriv ?_
  unfold major weight rate
  rw [Nat.add_sub_cancel,pow_succ]
  ring

lemma monotone_energy {e w d : ℝ → ℝ} {K : ℝ}
    (he : ∀ t ∈ Icc a b, ∃ z, HasDerivWithinAt e z (Icc a b) t ∧ |d t*z| ≤ K*e t)
    (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w (K*w t/d t) (Icc a b) t)
    (hp : ∀ t, 0 < w t) (hd : ∀ t, 0 < d t) :
    MonotoneOn (e*w) (Icc a b) ∧ AntitoneOn (e/w) (Icc a b) := by
  choose! z hz hb using he
  constructor
  · refine nondec (g:=fun t => z t*w t+e t*(K*w t/d t))
      (fun t ht => (hz t ht).mul (hw t ht)) ?_
    intro t ht
    have hi := hd t
    field_simp
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp (hb t ht)).1 (hp t).le]
  · refine noninc (g:=fun t => (z t*w t-e t*(K*w t/d t))/(w t)^2)
      (fun t ht => (hz t ht).div (hw t ht) (hp t).ne') ?_
    intro t ht
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have hi := hd t
    field_simp
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp (hb t ht)).2 (hp t).le]

lemma join_mono {e : ℝ → ℝ} (hc : τ ∈ Icc a b) (hl : MonotoneOn e (Icc a τ))
    (hr : MonotoneOn e (Icc τ b)) : MonotoneOn e (Icc a b) := by
  intro s hs t ht hst
  by_cases h : τ ≤ s
  · exact hr ⟨h,hs.2⟩ ⟨h.trans hst,ht.2⟩ hst
  by_cases h' : t ≤ τ
  · exact hl ⟨hs.1,hst.trans h'⟩ ⟨ht.1,h'⟩ hst
  have h1 := (not_le.mp h).le
  have h2 := (not_le.mp h').le
  exact (hl ⟨hs.1,h1⟩ (right_mem_Icc.mpr hc.1) h1).trans
    (hr (left_mem_Icc.mpr hc.2) ⟨h2,ht.2⟩ h2)

namespace Scaled
variable (S : Scaled δ τ C a b x v f)
include S
theorem mono_piece (P : Piece δ τ a b σ) :
    MonotoneOn (sizeSq δ τ x v * major δ τ C) (Icc a b) ∧
    AntitoneOn (sizeSq δ τ x v / major δ τ C) (Icc a b) := by
  apply monotone_energy (K:=↑(rate C)) (d:=width δ τ) _ (fun _ => P.dmajor C)
    (major_pos S.δpos _ _) (width_pos S.δpos _)
  intro t ht
  obtain ⟨z,hz,h⟩ := S.size_deriv P ht
  exact ⟨z,hz,h.trans (mul_le_mul_of_nonneg_right (rate_le C) (sizeSq_nn _ _ _ _ _))⟩

theorem monotone :
    MonotoneOn (sizeSq δ τ x v * major δ τ C) (Icc a b) ∧
    AntitoneOn (sizeSq δ τ x v / major δ τ C) (Icc a b) := by
  by_cases h : τ ≤ a
  · exact S.mono_piece (right_piece S.δpos h)
  by_cases h' : b ≤ τ
  · exact S.mono_piece (left_piece S.δpos h')
  have hc : τ ∈ Icc a b := ⟨(not_le.mp h).le,(not_le.mp h').le⟩
  have hl := (S.restrict (Icc_subset_Icc_right hc.2)).mono_piece (left_piece S.δpos le_rfl)
  have hr := (S.restrict (Icc_subset_Icc_left hc.1)).mono_piece (right_piece S.δpos le_rfl)
  exact ⟨join_mono hc hl.1 hr.1,(join_mono hc hl.2.neg hr.2.neg).neg.congr
    (by intro t _; simp)⟩

theorem transfer_sq (hl : l ∈ Icc a b) (hr : r ∈ Icc a b) :
    sizeSq δ τ x v r ≤ gain (major δ τ C) l r * sizeSq δ τ x v l := by
  have hp := major_pos S.δpos τ C
  rcases le_total l r with h|h
  · have hi := S.monotone.2 hl hr h
    simp only [Pi.div_apply] at hi
    rw [gain_of_le _ h,div_mul_eq_mul_div,le_div_iff₀ (hp l),mul_comm (major δ τ C r)]
    exact (div_le_div_iff₀ (hp r) (hp l)).mp hi
  · have hi := S.monotone.1 hr hl h
    simp only [Pi.mul_apply] at hi
    rw [gain_comm,gain_of_le _ h,div_mul_eq_mul_div,le_div_iff₀ (hp r),mul_comm (major δ τ C l)]
    exact hi

end Scaled
end
end NewtonI.Transfer
