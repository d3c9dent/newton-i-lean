import NewtonI.Single.Displacement

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 Interval
open CoulombR3.Section1
namespace NewtonI.Slow
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 1600
set_option synthInstance.maxHeartbeats 90000

variable {N m q M a b c K B d : ℝ}
variable {J z u t E : ℝ} {X V F : ℝ → ℝ}
open Moment
variable {s : ℝ}
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  {x v f : ℝ → U}
lemma response_zero (L : Cost (min s t) (max s t) M B J)
    (i : Input s t x v f E) (zero : x s = 0) (pin : L.z = s) (hk : B ≤ K)
    (h : ∀ u ∈ uIcc s t, ‖f u‖ ≤ L.f u * ‖x u‖) :
    ‖x t‖ ≤ price K B J * E := by
  have p (u) (hu : u ∈ uIcc s t) : ‖x u‖ ≤ E+‖∫ r in s..u, v r‖ := by
    rw [← i.position _ hu]
    rw [add_comm E]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add le_rfl i.seed)
  have q (u) (hu : u ∈ uIcc s t) : ‖v u‖ ≤ E+‖∫ r in s..u, f r‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add (i.primitive _ hu) le_rfl)
  have cx := i.cx.norm
  have cv := i.cv.norm
  have cf := i.cf.norm
  have x₀ (u) (hu : u ∈ uIcc s t) : ‖x u‖ ≤ ‖∫ r in s..u, v r‖ := by
    rw [← i.position _ hu,zero,sub_zero]
  revert L
  rcases le_total s t with w|w
  · rw [min_eq_left w,max_eq_right w]
    intro L pin h
    rw [uIcc_of_le w] at p q cx cv cf
    rw [uIcc_of_le w] at h
    refine L.endpoint_zero (X:=fun u => ‖x u‖) (V:=fun u => ‖v u‖) (F:=fun u => ‖f u‖) ?_ ?_ pin hk
    swap
    · intro u hu
      rw [uIcc_of_le w] at x₀
      exact (x₀ u hu).trans (intervalIntegral.norm_integral_le_integral_norm hu.1)
    refine ⟨i.nn,cf.intervalIntegrable_of_Icc w,cv.intervalIntegrable_of_Icc w,cx,
      fun _ _ => norm_nonneg _,fun _ _ => norm_nonneg _,h,?_,?_⟩
    · exact fun _ hu => (p _ hu).trans
        (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hu.1))
    exact fun _ hu => (q _ hu).trans
        (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hu.1))
  rw [min_eq_right w,max_eq_left w]
  intro L pin h
  rw [uIcc_of_ge w] at p q cx cv cf x₀
  rw [uIcc_of_ge w] at h
  have d : March L.reverse (fun u => ‖x (reflect t s u)‖) (fun u => ‖v (reflect t s u)‖)
      (fun u => ‖f (reflect t s u)‖) E := by
    refine ⟨i.nn,reflect_int (cf.intervalIntegrable_of_Icc w),
      reflect_int (cv.intervalIntegrable_of_Icc w),
      cx.comp (show ContinuousOn (reflect t s) (Icc t s) by unfold reflect; fun_prop)
        (fun _ => Moment.back),fun _ _ => norm_nonneg _,fun _ _ => norm_nonneg _,fun _ hu =>
          h _ (Moment.back hu),?_,?_⟩
    · intro u hu
      apply (p _ (Moment.back hu)).trans
      rw [intervalIntegral.integral_symm,norm_neg,reflect_eq (fun r => ‖v r‖) t s u]
      exact add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm (Moment.back hu).2)
    intro u hu
    apply (q _ (Moment.back hu)).trans
    rw [intervalIntegral.integral_symm,norm_neg,reflect_eq (fun r => ‖f r‖) t s u]
    exact add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm (Moment.back hu).2)
  have j := L.reverse.endpoint_zero d (by
    intro u hu
    apply (x₀ _ (Moment.back hu)).trans
    rw [intervalIntegral.integral_symm,norm_neg,reflect_eq (fun r => ‖v r‖) t s u]
    exact intervalIntegral.norm_integral_le_integral_norm (Moment.back hu).2)
    (by simp [Cost.reverse,pin,reflect]) hk
  rwa [show reflect t s s = t by unfold reflect; ring] at j

end
end NewtonI.Slow
