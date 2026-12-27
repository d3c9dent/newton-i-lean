import NewtonI.Dress.Product

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Dress
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical Interval
set_option maxRecDepth 3500
variable {a b t u v r M B p c d ξ : ℝ} {ι : Type} [Fintype ι]

variable (D : ι → Charge a b)
variable {w x : ℝ → ℝ} {H : ℝ}

lemma damp (hr : 0 < r) (hu : u ≤ t) :
    (t-u)*Real.exp (r*(u-a)) ≤ Real.exp (r*(t-a))*gap r t u := by
  have ht := sub_nonneg.mpr hu
  rw [gap,mul_min_of_nonneg _ _ (Real.exp_pos _).le]
  refine le_min ?_ ?_
  · rw [mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by gcongr)) ht
  rw [← div_eq_mul_inv,le_div_iff₀ hr,show r*(t-a) = r*(t-u)+r*(u-a) by ring,Real.exp_add]
  calc
    _ = (r*(t-u)) * Real.exp (r*(u-a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le

def scale (r : ℝ) (w : ℝ → ℝ) (t : ℝ) :=
  w t * Real.exp (r*(t-a)) * weight D r t

lemma scale_ge (hr : 0 < r) (hw : ∀ u ∈ Icc a b, 1 ≤ w u) (ht : t ∈ Icc a b) :
    1 ≤ scale D r w t :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hw _ ht)
    (Real.one_le_exp (mul_nonneg hr.le (sub_nonneg.mpr ht.1)))) (weight_ge D hr ht)

lemma scale_self (hr : 0 < r) (hw : ∀ u ∈ Icc a b, 1 ≤ w u) (ht : t ∈ Icc a b) :
    w t ≤ scale D r w t := by
  have hn := zero_le_one.trans (hw _ ht)
  exact (le_mul_of_one_le_right hn
    (Real.one_le_exp (mul_nonneg hr.le (sub_nonneg.mpr ht.1)))).trans
    (le_mul_of_one_le_right (mul_nonneg hn (Real.exp_pos _).le) (weight_ge D hr ht))

lemma pointwise (hr : 0 < r) (hw : ∀ u ∈ Icc a b, 1 ≤ w u)
    (ht : t ∈ Icc a b) (hu : u ∈ Icc a t)
    (hH : 0 ≤ H) (hx : x u ≤ H * scale D r w u)
    {z : ℝ} (hz : 2*w u*z ≤ w t*(t-u)*total D u*x u) :
    z ≤ (H/2*(w t * Real.exp (r*(t-a)))) * slope D r t u := by
  have hu' := Icc_subset_Icc_right ht.2 hu
  have wu := zero_lt_one.trans_le (hw _ hu')
  have wt := zero_lt_one.trans_le (hw _ ht)
  have hp := total_nn D hu'
  have hw' := zero_le_one.trans (weight_ge D hr hu')
  have hs := sub_nonneg.mpr hu.2
  apply le_of_mul_le_mul_left _ (show 0 < 2*w u by positivity)
  calc
    _ ≤ _ := hz
    _ ≤ w t*(t-u)*total D u*(H*scale D r w u) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = (w u * H * w t * total D u * weight D r u) * ((t-u)*Real.exp (r*(u-a))) := by
      unfold scale;ring
    _ ≤ (w u * H * w t * total D u * weight D r u) * (Real.exp (r*(t-a))*gap r t u) :=
      mul_le_mul_of_nonneg_left (damp hr hu.2) (by positivity)
    _ = 2*w u*((H/2*(w t * Real.exp (r*(t-a)))) * (gap r t u * total D u * weight D r u)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (slope_lower D hr ht hu) (by positivity)) (by positivity)

end
end NewtonI.Dress
