import NewtonI.Kepler.Virial

/-! Two complementary duration inequalities, uniform in the energy. -/
open Set Function
open scoped RealInnerProductSpace
namespace NewtonI.Kepler.Arc
noncomputable section
set_option maxHeartbeats 940000
variable (P : Arc) {s t : ℝ}

def smallTime (K : ℝ) := 576*(16*K^2)^6
def largeTime (K : ℝ) := 64*(16*K^2)^4*scale K^3
lemma smallTime_pos : 0 < smallTime P.K := by
  change 0 < 576*P.C^6; have := P.Cpos; positivity
lemma largeTime_pos : 0 < largeTime P.K := by
  change 0 < 64*P.C^4*scale P.K^3; have := P.Cpos; have := P.scale_pos; positivity

theorem short_duration (hs : s ∈ P.I) (ht : t ∈ P.I) (h : P.Brief s t) :
    P.width s t^2 * P.elapsed s t ≤ smallTime P.K * |t-s| := by
  change _ ≤ 576*P.C^6 * |t-s|
  have hc := P.Cpos
  have he := P.elapsed_nn s t
  have hw := P.width_pos hs t
  rcases le_total (P.a s) (2*P.C*P.elapsed s t) with h'|h'
  · have h₁ : P.width s t ≤ 3*P.C*P.elapsed s t := by
      unfold width
      linarith only [h',le_mul_of_one_le_left he P.C1]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le h₁ 2) he,
      mul_le_mul_of_nonneg_left (P.cube hs ht h) (sq_nonneg P.C)]
  · have h₁ : P.width s t ≤ 2*P.a s := by
      unfold width
      linarith only [h',he,le_mul_of_one_le_left he P.C1]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le h₁ 2) he,
      P.lower_radius hs ht h',le_mul_of_one_le_left (abs_nonneg (t-s))
        (one_le_pow₀ (n:=6) P.C1),abs_nonneg (t-s)]

theorem long_duration (hs : s ∈ P.I) (ht : t ∈ P.I) (h : ¬P.Brief s t) :
    (P.q^3)⁻¹ ≤ largeTime P.K * |t-s| := by
  have hp := P.qpos
  have hc := P.Cpos
  have hk := P.scale_pos
  have h₀ : (scale P.K*P.q)⁻¹ ≤ P.elapsed s t := by
    rw [inv_le_iff_one_le_mul₀ (mul_pos hk hp)]
    unfold Brief at h
    linarith
  obtain ⟨u,hu,hu'⟩ := P.crossing hs ht (inv_pos.mpr (mul_pos hk hp)).le h₀
  have h₁ : P.Brief s u := by
    rw [Brief,hu',← mul_assoc,mul_inv_cancel₀ (mul_pos hk hp).ne']
  have h₂ := P.cube hs (uIcc_subset_Icc hs ht hu) h₁
  rw [hu'] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (abs_sub_mono hu) (by positivity))
  have h₄ := mul_le_mul_of_nonneg_left h₃ (pow_nonneg hk.le 3)
  rw [inv_pow,mul_pow,mul_inv,← mul_assoc,mul_inv_cancel₀ (pow_pos hk 3).ne',one_mul] at h₄
  change _ ≤ 64*P.C^4*scale P.K^3*_
  linarith only [h₄]

lemma short_weight (hs : s ∈ P.I) (h : P.Brief s t) :
    P.width s t ≤ P.a s*P.ω s := by
  have hp := P.qpos
  have ha := P.apos hs
  rw [width,ω,mul_add,mul_one]
  apply add_le_add_right
  rw [← div_eq_mul_inv,le_div_iff₀ (mul_pos hp ha)]
  linarith only [mul_le_mul_of_nonneg_right (P.brief_q h) ha.le]

end
end NewtonI.Kepler.Arc
