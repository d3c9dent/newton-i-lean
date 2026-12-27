import NewtonI.Predict.Launch
import NewtonI.Slow.Response

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical RealInnerProductSpace
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Predict
open Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 85000
variable {m ρ R S T a b c d s t u v w k r q p N X Y Z D W M : ℝ} {x y : R3}

open scoped Interval
open Moment
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  {x v f : ℝ → U} {E : ℝ}
lemma one_centre (L : Load (min s t) (max s t))
    (i : Slow.Input s t x v f E)
    (hx : x s = 0)
    (h : ∀ u ∈ uIcc s t, ‖f u‖ ≤ (L.f u + L.f u) * ‖x u‖) :
    ‖v t‖ + (∫ u in uIcc s t, ‖f u‖) ≤
      3*((1+L.M s)*(1+L.M s))*E * Real.exp (2*(2+L.M L.c+L.M L.c)) := by
  have p (u) (hu : u ∈ uIcc s t) : ‖x u‖ ≤ ‖∫ r in s..u, v r‖ := by
    rw [← i.position _ hu,hx,sub_zero]
  have q (u) (hu : u ∈ uIcc s t) : ‖v u‖ ≤ E+‖∫ r in s..u, f r‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add (i.primitive _ hu) le_rfl)
  have cx := i.cx.norm
  have cv := i.cv.norm
  have cf := i.cf.norm
  revert L
  rcases le_total s t with w|w
  · rw [min_eq_left w,max_eq_right w]
    intro L h
    rw [uIcc_of_le w] at p q cx cv cf
    rw [uIcc_of_le w] at h
    have d : Motion L L E (fun u => ‖x u‖) (fun u => ‖v u‖) (fun u => ‖f u‖) := by
      refine ⟨i.nn,cf.intervalIntegrable_of_Icc w,cv.intervalIntegrable_of_Icc w,cx,
      fun _ _ => norm_nonneg _,fun _ _ => norm_nonneg _,h,?_,?_⟩
      · exact fun _ hu => (p _ hu).trans (intervalIntegral.norm_integral_le_integral_norm hu.1)
      exact fun _ hu => (q _ hu).trans
        (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hu.1))
    rw [uIcc_of_le w,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le w]
    exact d.estimate (right_mem_Icc.mpr w)
  rw [min_eq_right w,max_eq_left w]
  intro L h
  rw [uIcc_of_ge w] at p q cx cv cf
  rw [uIcc_of_ge w] at h
  have d : Motion L.reverse L.reverse E (fun u => ‖x (reflect t s u)‖) (fun u => ‖v (reflect t s u)‖)
      (fun u => ‖f (reflect t s u)‖) := by
    refine ⟨i.nn,reflect_int (cf.intervalIntegrable_of_Icc w),
      reflect_int (cv.intervalIntegrable_of_Icc w),
      cx.comp (show ContinuousOn (reflect t s) (Icc t s) by unfold reflect; fun_prop)
        (fun _ => Moment.back),fun _ _ => norm_nonneg _,fun _ _ => norm_nonneg _,fun _ hu =>
          h _ (Moment.back hu),?_,?_⟩
    · intro u hu
      apply (p _ (Moment.back hu)).trans
      rw [intervalIntegral.integral_symm,norm_neg,reflect_eq (fun r => ‖v r‖) t s u]
      exact intervalIntegral.norm_integral_le_integral_norm (Moment.back hu).2
    intro u hu
    apply (q _ (Moment.back hu)).trans
    rw [intervalIntegral.integral_symm,norm_neg,reflect_eq (fun r => ‖f r‖) t s u]
    exact add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm (Moment.back hu).2)
  have j := d.estimate (right_mem_Icc.mpr w)
  rw [reflect_eq (fun r => ‖f r‖) t s s,
    show reflect t s s = t by unfold reflect;ring,Load.loss,Load.P,Load.size,
    L.reverse_initial,L.reverse_c] at j
  rw [uIcc_of_ge w,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le w]
  exact j

end
end NewtonI.Predict

