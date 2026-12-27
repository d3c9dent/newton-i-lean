import NewtonI.Linear.Frame

/-! A two-sided variation-of-constants formula, valid on any subinterval
with derivatives relative to that subinterval. This distinction permits
using a perturbed trajectory defined only until a first exit time. -/
open MeasureTheory Set Filter Function
open scoped Topology
namespace NewtonI.Linear
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b s t l r : ℝ} {A : ℝ → Endo E} {x g : ℝ → E}

theorem segment_ftc (h : ∀ u ∈ uIcc s t, HasDerivWithinAt x (g u) (uIcc s t) u)
    (hc : ContinuousOn g (uIcc s t)) : (∫ u in s..t, g u) = x t - x s := by
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (fun _ hu => (h _ hu).continuousWithinAt) ?_ hc.intervalIntegrable
  exact fun u hu => ((h u (Ioo_subset_Icc_self hu)).hasDerivAt
    (Icc_mem_nhds hu.1 hu.2)).hasDerivWithinAt

omit [CompleteSpace E] in
theorem norm_segment {f : ℝ → ℝ} (hg : ContinuousOn g (uIcc s t))
    (hf : ContinuousOn f (uIcc s t)) (hle : ∀ u ∈ uIcc s t, ‖g u‖ ≤ f u) :
    ‖∫ u in s..t, g u‖ ≤ ∫ u in uIcc s t, f u := by
  have h : ‖∫ u in s..t, g u‖ ≤ ∫ u in uIcc s t, ‖g u‖ := by
    unfold uIcc
    rw [integral_Icc_eq_integral_Ioc]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc
  exact h.trans (setIntegral_mono_on hg.norm.integrableOn_Icc hf.integrableOn_Icc
    measurableSet_Icc hle)

theorem segment_change {f : ℝ → ℝ}
    (h : ∀ u ∈ uIcc s t, HasDerivWithinAt x (g u) (uIcc s t) u)
    (hg : ContinuousOn g (uIcc s t)) (hf : ContinuousOn f (uIcc s t))
    (hle : ∀ u ∈ uIcc s t, ‖g u‖ ≤ f u) :
    ‖x t - x s‖ ≤ ∫ u in uIcc s t, f u := by
  rw [← segment_ftc h hg]
  exact norm_segment hg hf hle

namespace Frame
variable (P : Frame a b A)

omit [CompleteSpace E] in
lemma pullback_deriv (h : uIcc s t ⊆ Icc a b) {u : ℝ} (hu : u ∈ uIcc s t)
    (dx : HasDerivWithinAt x (A u (x u) + g u) (uIcc s t) u) :
    HasDerivWithinAt (fun v => P.Y v (x v)) (P.Y u (g u)) (uIcc s t) u := by
  refine (((P.dy u (h hu)).mono h).clm_apply dx).congr_deriv ?_
  change -(P.Y u (A u (x u))) + (P.Y u) _ = _
  rw [map_add,neg_add_cancel_left]

omit [CompleteSpace E] in
lemma cdrive (t : ℝ) (h : uIcc l r ⊆ Icc a b) (hg : ContinuousOn g (uIcc l r)) :
    ContinuousOn (fun u => P.map t u (g u)) (uIcc l r) :=
  (P.X t).continuous.comp_continuousOn ((P.cy.mono h).clm_apply hg)

variable [FiniteDimensional ℝ E]

theorem duhamel (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (dx : ∀ u ∈ uIcc s t, HasDerivWithinAt x (A u (x u) + g u) (uIcc s t) u)
    (hg : ContinuousOn g (uIcc s t)) :
    x t = P.map t s (x s) + ∫ u in s..t, P.map t u (g u) := by
  have hi := uIcc_subset_Icc hs ht
  have h := segment_ftc (x:=fun v => P.Y v (x v))
    (g:=fun v => P.Y v (g v))
    (fun u hu => P.pullback_deriv (g:=g) hi hu (dx u hu)) ((P.cy.mono hi).clm_apply hg)
  have he := (P.X t).intervalIntegral_comp_comm
    (μ:=volume) (a:=s) (b:=t) ((P.cy.mono hi).clm_apply hg).intervalIntegrable
  rw [h,map_sub,P.right ht] at he
  change x t = P.X t (P.Y s (x s)) + ∫ u in s..t, P.X t (P.Y u (g u))
  rw [he,add_sub_cancel]

theorem unique (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (dx : ∀ u ∈ uIcc s t, HasDerivWithinAt x (A u (x u)) (uIcc s t) u) :
    x t = P.map t s (x s) := by
  have h := P.duhamel (x:=x) (g:=fun _ => 0) hs ht (fun u hu => by simpa using dx u hu)
    continuousOn_const
  simpa using h

end Frame
end
end NewtonI.Linear
