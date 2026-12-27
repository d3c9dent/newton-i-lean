import NewtonI.Dress.Charge

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Dress
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical Interval
set_option maxRecDepth 3500
variable {a b t u v r M B p c d ξ : ℝ} {ι : Type} [Fintype ι]

namespace Charge
variable (D : Charge a b)
lemma cf (r t : ℝ) (hab : a ≤ b) : ContinuousOn (D.frozen r t) (Icc a b) :=
  continuousOn_const.add (Moment.primitive_cont hab ((D.cs _ _).intervalIntegrable_of_Icc hab))

lemma one (hr : 0 < r) (ht : t ∈ Icc a b) : 1 ≤ D.factor r t := by
  apply le_add_of_nonneg_right
  exact intervalIntegral.integral_nonneg ht.1
    (fun _ hu => D.sp hr (Icc_subset_Icc_right ht.2 hu) hu.2)

lemma dominate (h : v ≤ t) (hv : v ∈ Icc a b) : D.factor r v ≤ D.frozen r t v := by
  apply add_le_add_right
  apply intervalIntegral.integral_mono_on hv.1 (initial_int (D.cs _ _) hv) (initial_int (D.cs _ _) hv)
  intro u hu
  exact mul_le_mul_of_nonneg_right (gap_mono _ h _) (D.gp (Icc_subset_Icc_right hv.2 hu))

lemma factor_le (hr : 0 < r) (ht : t ∈ Icc a b) : D.factor r t ≤ 1 + 3*D.m/r := by
  apply add_le_add_right
  apply (intervalIntegral.integral_mono_on ht.1 (initial_int (D.cs _ _) ht)
    ((initial_int D.cg ht).const_mul r⁻¹)
    (fun _ hu => mul_le_mul_of_nonneg_right (gap_upper r _ _) (D.gp (Icc_subset_Icc_right ht.2 hu)))).trans
  rw [intervalIntegral.integral_const_mul,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (D.total ht) (inv_nonneg.mpr hr.le)

lemma left_charge (u : ℝ) (hu : u ∈ Icc a b) :
    max (D.τ-u) 0 * D.g u ≤ 2*(|u-D.τ| * D.f u) := by
  have hf := D.pos u hu
  rcases le_total u D.τ with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),
      g,q,max_eq_right (sub_nonpos.mpr h),mul_zero,add_zero]
    exact le_of_eq (by ring)
  rw [max_eq_right (sub_nonpos.mpr h),zero_mul]
  positivity

lemma bound (r : ℝ) (ht : t ∈ Icc a b) : D.factor r t ≤ D.q t := by
  let y := max (t-D.τ) 0
  have hy : 0 ≤ y := le_max_right _ _
  have hi := (initial_int D.cg ht).const_mul y
  have hj := (initial_int D.cm ht).const_mul 2
  apply (add_le_add_right
    (intervalIntegral.integral_mono_on ht.1 (initial_int (D.cs r t) ht) (hi.add hj) ?_) 1).trans
  · rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hm := (partial_mass D.cm
      (fun u hu => mul_nonneg (abs_nonneg _) (D.pos _ hu)) ht).trans D.moment
    change _ ≤ 2+4*D.m*y
    linarith [mul_le_mul_of_nonneg_left (D.total ht) hy,mul_nonneg hy D.mn]
  intro u hu
  have hi' : u ∈ Icc a b := Icc_subset_Icc_right ht.2 hu
  have h : gap r t u ≤ y + max (D.τ-u) 0 :=
    (gap_le ..).trans ((show t-u = (t-D.τ)+(D.τ-u) by ring).le.trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
  refine (mul_le_mul_of_nonneg_right h (D.gp hi')).trans ?_
  rw [add_mul]
  exact add_le_add_right (D.left_charge u hi') _

lemma tangent (r t : ℝ) (hv : v ∈ Ioo a b) :
    HasDerivAt (D.frozen r t) (D.slope r t v) v := by
  have c := (D.cs r t).continuousAt (Icc_mem_nhds hv.1 hv.2)
  have h := initial_int (D.cs r t) (Ioo_subset_Icc_self hv)
  exact (intervalIntegral.integral_hasDerivAt_right h
    (((D.cs r t).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo v hv) c).const_add 1
end Charge

end
end NewtonI.Dress
