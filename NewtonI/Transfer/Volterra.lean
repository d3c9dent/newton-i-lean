import NewtonI.Transfer.Convex

/-! Scalar integral comparison without dividing by the dependent
variable. Integrals over a segment use positive measure in either
direction. -/
open MeasureTheory Set Filter Function
open scoped Topology
namespace NewtonI.Transfer
noncomputable section
set_option maxHeartbeats 900000
variable {f g : ℝ → ℝ} {s t A : ℝ}

def accum (s : ℝ) (f : ℝ → ℝ) (u : ℝ) := ∫ v in uIcc s u, f v

lemma accum_start (s : ℝ) (f : ℝ → ℝ) : accum s f s = 0 := by
  simp [accum]

lemma accum_deriv (hf : ContinuousOn f (uIcc s t)) {u : ℝ} (hu : u ∈ uIcc s t) :
    HasDerivWithinAt (accum s f) (if s ≤ t then f u else -f u) (uIcc s t) u := by
  have : Fact (u ∈ Icc (min s t) (max s t)) := ⟨hu⟩
  have hd : HasDerivWithinAt (fun x => ∫ v in s..x, f v) (f u) (uIcc s t) u :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (s:=Icc (min s t) (max s t))
      ((hf.mono (uIcc_subset_uIcc_left hu)).intervalIntegrable)
      (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u) (hf u hu)
  split
  next h =>
    refine hd.congr (fun v hv => ?_) ?_
    · have he : s ≤ v := ((uIcc_of_le h ▸ hv : v ∈ Icc s t)).1
      rw [accum,uIcc_of_le he,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le he]
    · have he : s ≤ u := ((uIcc_of_le h ▸ hu : u ∈ Icc s t)).1
      rw [accum,uIcc_of_le he,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le he]
  next h =>
    have he (v) (hv : v ∈ uIcc s t) : accum s f v = -(∫ x in s..v, f x) := by
      have h' : v ≤ s := ((uIcc_of_ge (not_le.mp h).le ▸ hv : v ∈ Icc t s)).2
      rw [accum,uIcc_of_ge h',integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le h',intervalIntegral.integral_symm s v]
    exact hd.neg.congr he (he u hu)

theorem integral_compare (hf : ContinuousOn f (uIcc s t)) (hg : ContinuousOn g (uIcc s t))
    (hle : ∀ u ∈ uIcc s t, f u ≤ g u*(A+accum s f u)) :
    A+accum s f t ≤ A*Real.exp (accum s g t) := by
  let B (u : ℝ) := A+accum s f u
  let W (u : ℝ) := Real.exp (accum s g u)
  let H (u : ℝ) := B u/W u
  let h (u : ℝ) := (f u*W u-B u*(W u*g u))/(W u)^2
  have hp (u) : 0 < W u := Real.exp_pos _
  have dh (u) (hu : u ∈ uIcc s t) :
      HasDerivWithinAt H (if s ≤ t then h u else -h u) (uIcc s t) u := by
    refine (((accum_deriv hf hu).const_add A).div (accum_deriv hg hu).exp (hp u).ne').congr_deriv ?_
    unfold h B W
    split <;> ring
  have hh (u) (hu : u ∈ uIcc s t) : h u ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    unfold B
    linarith only [mul_le_mul_of_nonneg_right (hle u hu) (hp u).le]
  have hab : H t ≤ H s := by
    by_cases hst : s ≤ t
    · exact noninc dh (fun u hu => by simpa only [hst,ite_true] using hh u hu)
        left_mem_uIcc right_mem_uIcc hst
    · exact nondec dh (fun u hu => by simp only [hst,ite_false,neg_nonneg]; exact hh u hu)
        right_mem_uIcc left_mem_uIcc (not_le.mp hst).le
  unfold H B W at hab
  rw [accum_start,accum_start,Real.exp_zero,add_zero,div_one] at hab
  exact (div_le_iff₀ (hp t)).mp hab

end
end NewtonI.Transfer
