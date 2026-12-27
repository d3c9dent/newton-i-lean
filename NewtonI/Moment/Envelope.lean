import CoulombR3.Section1.FirstMomentAC

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Moment
noncomputable section
set_option maxHeartbeats 950000

open scoped Interval
variable {a b c t u E m : ℝ}

/-! A moving linear weight for the Volterra inequality. The centre c may
lie outside the interval. Its accumulated mass m is measured from a. -/
def delay (a c t : ℝ) := max 0 (t-max a c)
def ramp (a c m t : ℝ) := 1 + m*(delay a c t/(t-a))
def line (a c m t : ℝ) := (t-a)*ramp a c m t
def tax (a c m t : ℝ) := |t-c| + (t-a)/(1+m)

lemma delay_nn (a c t : ℝ) : 0 ≤ delay a c t := le_max_left _ _
lemma delay_le (c : ℝ) (h : a ≤ t) : delay a c t ≤ t-a :=
  max_le (sub_nonneg.mpr h) (sub_le_sub_left (le_max_left _ _) _)
lemma delay_abs (a c t : ℝ) : delay a c t ≤ |t-c| :=
  max_le (abs_nonneg _) ((sub_le_sub_left (le_max_right a c) t).trans (le_abs_self _))
lemma ramp_one (hm : 0 ≤ m) (ht : a ≤ t) : 1 ≤ ramp a c m t :=
  le_add_of_nonneg_right (mul_nonneg hm (div_nonneg (delay_nn ..) (sub_nonneg.mpr ht)))
lemma ramp_pos (hm : 0 ≤ m) (ht : a ≤ t) : 0 < ramp a c m t :=
  zero_lt_one.trans_le (ramp_one hm ht)
lemma ramp_cap (hm : 0 ≤ m) (ht : a ≤ t) : ramp a c m t ≤ 1+m :=
  add_le_add le_rfl (mul_le_of_le_one_right hm
    (div_le_one_of_le₀ (delay_le _ ht) (sub_nonneg.mpr ht)))

lemma ramp_le (hm : 0 ≤ m) (hu : a ≤ u) (ht : u ≤ t) : ramp a c m u ≤ ramp a c m t := by
  rcases hu.eq_or_lt with he|he
  · subst u
    simpa only [ramp,sub_self,div_zero,mul_zero,add_zero] using ramp_one (c:=c) hm ht
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hm
  by_cases hh : u ≤ max a c
  · rw [delay,max_eq_left (sub_nonpos.mpr hh),zero_div]
    exact div_nonneg (delay_nn ..) (sub_nonneg.mpr (hu.trans ht))
  have h := le_of_not_ge hh
  rw [delay,delay,max_eq_right (sub_nonneg.mpr h),max_eq_right (sub_nonneg.mpr (h.trans ht)),
    div_le_div_iff₀ (sub_pos.mpr he) (sub_pos.mpr (he.trans_le ht))]
  linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (le_max_left a c))]

lemma line_eq (c m : ℝ) (ht : a ≤ t) : line a c m t = (t-a)+m*delay a c t := by
  rcases ht.eq_or_lt with h|h
  · subst t
    simp [line,delay]
  have he := sub_pos.mpr h
  rw [line,ramp,mul_add,mul_one,mul_left_comm,mul_div_cancel₀ _ he.ne']

lemma tax_nn (c : ℝ) (hm : 0 ≤ m) (ht : a ≤ t) : 0 ≤ tax a c m t :=
  add_nonneg (abs_nonneg _) (div_nonneg (sub_nonneg.mpr ht) (by positivity))

lemma line_cap (c : ℝ) (hm : 0 ≤ m) (ht : a ≤ t) :
    line a c m t ≤ tax a c m t * (1+m) := by
  rw [line_eq c m ht,tax,add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith only [abs_nonneg (t-c),mul_le_mul_of_nonneg_left (delay_abs a c t) hm]

lemma gap (hm : 0 ≤ m) (hu : a ≤ u) (ht : u ≤ t) :
    (t-u)*line a c m u ≤ tax a c m u*line a c m t := by
  by_cases he : max a c ≤ u
  · have h : (t-u)*(1+m) ≤ line a c m t := by
      rw [line_eq _ _ (hu.trans ht),delay,max_eq_right (sub_nonneg.mpr (he.trans ht))]
      linarith only [hu,mul_le_mul_of_nonneg_left he hm]
    apply (mul_le_mul_of_nonneg_left (line_cap c hm hu) (sub_nonneg.mpr ht)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (tax_nn c hm hu)
  have hc : a ≤ c := le_of_not_ge (fun h => he (max_le hu (h.trans hu)))
  have hx : delay a c u = 0 := max_eq_left (sub_nonpos.mpr (le_of_not_ge he))
  have hd : t-u ≤ |u-c| + delay a c t := by
    rw [delay,max_eq_right hc]
    linarith only [neg_le_abs (u-c),le_max_right 0 (t-c)]
  have h₁ : u-a ≤ line a c m t := by
    rw [line_eq _ _ (hu.trans ht)]
    linarith only [ht,mul_nonneg hm (delay_nn a c t)]
  have h₂ : delay a c t * (1+m) ≤ line a c m t := by
    rw [line_eq _ _ (hu.trans ht)]
    linarith only [delay_le c (hu.trans ht)]
  rw [line_eq c m hu,hx,mul_zero,add_zero]
  apply (mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hu)).trans
  rw [add_mul,tax,add_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hu)]

end
end NewtonI.Moment
