import NewtonI.Pair.Prefix
import CoulombR3.Section2.RoughIntegralFlow

/-! A fundamental matrix and its inverse on a closed interval. The
construction uses the sign-independent Coulomb integral-flow theorem
on spaces of continuous linear maps. -/
open MeasureTheory Set Filter Function
open scoped Topology
open CoulombR3.Section2
namespace NewtonI.Linear
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b s t K : ℝ}

abbrev Endo (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

theorem solve [CompleteSpace E] (hs : s ∈ Icc a b) (hK : 0 ≤ K) (F : ℝ → E → E)
    (hc : ∀ x : ℝ → E, ContinuousOn x (Icc a b) → ContinuousOn (fun t => F t (x t)) (Icc a b))
    (hl : ∀ t ∈ Icc a b, ∀ x y, ‖F t x - F t y‖ ≤ K*‖x-y‖) (z : E) :
    ∃ x : ℝ → E, x s = z ∧ ∀ t ∈ Icc a b, HasDerivWithinAt x (F t (x t)) (Icc a b) t := by
  obtain ⟨x,hx,he⟩ := rough_integral_flow_exists hs hK F
    (fun y hy => (hc y hy).integrableOn_Icc) hl z
  refine ⟨x,by simpa using he s hs,?_⟩
  intro v hv
  have : Fact (v ∈ Icc a b) := ⟨hv⟩
  have h := hc x hx
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (a:=s) (s:=Icc a b)
    (h.mono (uIcc_subset_Icc hs hv) |>.intervalIntegrable)
    (h.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc v) (h v hv)
  exact (hd.const_add z).congr he (he v hv)

structure Frame (a b : ℝ) (A : ℝ → Endo E) where
  time : a ≤ b
  cont : ContinuousOn A (Icc a b)
  X : ℝ → Endo E
  Y : ℝ → Endo E
  x₀ : X a = ContinuousLinearMap.id ℝ E
  y₀ : Y a = ContinuousLinearMap.id ℝ E
  dx : ∀ t ∈ Icc a b, HasDerivWithinAt X ((A t).comp (X t)) (Icc a b) t
  dy : ∀ t ∈ Icc a b, HasDerivWithinAt Y (-((Y t).comp (A t))) (Icc a b) t

namespace Frame
variable {A : ℝ → Endo E}

theorem exists_frame [CompleteSpace E] (hab : a ≤ b) (hc : ContinuousOn A (Icc a b)) :
    Nonempty (Frame a b A) := by
  have ha := left_mem_Icc.mpr hab
  obtain ⟨K,hk⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hK := (norm_nonneg _).trans (hk _ ha)
  obtain ⟨X,hx,hd⟩ := solve ha hK (fun t (x : Endo E) => (A t).comp x)
    (fun _ h => hc.clm_comp h) (by
      intro t ht x y
      rw [← ContinuousLinearMap.comp_sub]
      exact ((A t).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right (hk t ht) (norm_nonneg _)))
    (ContinuousLinearMap.id ℝ E)
  obtain ⟨Y,hy,he⟩ := solve ha hK (fun t (x : Endo E) => -(x.comp (A t)))
    (fun _ h => (h.clm_comp hc).neg) (by
      intro t ht x y
      rw [neg_sub_neg,← ContinuousLinearMap.sub_comp,mul_comm K,norm_sub_rev x y]
      exact (ContinuousLinearMap.opNorm_comp_le _ (A t)).trans
        (mul_le_mul_of_nonneg_left (hk t ht) (norm_nonneg _)))
    (ContinuousLinearMap.id ℝ E)
  exact ⟨hab,hc,X,Y,hx,hy,hd,he⟩

def build [CompleteSpace E] (hab : a ≤ b) (hc : ContinuousOn A (Icc a b)) : Frame a b A :=
  (exists_frame hab hc).some

variable (P : Frame a b A)

lemma cx : ContinuousOn P.X (Icc a b) := fun t ht => (P.dx t ht).continuousWithinAt
lemma cy : ContinuousOn P.Y (Icc a b) := fun t ht => (P.dy t ht).continuousWithinAt

theorem left (ht : t ∈ Icc a b) (x : E) : P.Y t (P.X t x) = x := by
  have d (v) (hv : v ∈ Icc a b) :
      HasDerivWithinAt (fun w => (P.Y w).comp (P.X w)) (0 : Endo E) (Icc a b) v := by
    refine ((P.dy v hv).clm_comp (P.dx v hv)).congr_deriv ?_
    rw [ContinuousLinearMap.neg_comp,ContinuousLinearMap.comp_assoc,neg_add_cancel]
  have h := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=fun _ => (0:Endo E)) d (fun _ _ => le_of_eq norm_zero)
    (left_mem_Icc.mpr P.time) ht
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero,P.y₀,P.x₀,ContinuousLinearMap.id_comp] at h
  exact DFunLike.congr_fun h x

theorem right [FiniteDimensional ℝ E] (ht : t ∈ Icc a b) (x : E) :
    P.X t (P.Y t x) = x := by
  have h : LeftInverse (P.Y t) (P.X t) := P.left ht
  exact h.rightInverse_of_surjective
    (LinearMap.surjective_of_injective (f:=(P.X t).toLinearMap) h.injective) x

def map (t s : ℝ) := (P.X t).comp (P.Y s)

lemma map_start [FiniteDimensional ℝ E] (hs : s ∈ Icc a b) (x : E) : P.map s s x = x :=
  P.right hs x
lemma compose (hs : s ∈ Icc a b) (u t : ℝ) (x : E) :
    P.map t s (P.map s u x) = P.map t u x := by
  simp only [map,ContinuousLinearMap.comp_apply,P.left hs]
lemma dmap (s : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun v => P.map v s) ((A t).comp (P.map t s)) (Icc a b) t := by
  refine ((P.dx t ht).clm_comp (hasDerivWithinAt_const _ _ (P.Y s))).congr_deriv ?_
  rw [ContinuousLinearMap.comp_zero,add_zero]
  rfl
lemma dmap_apply (s : ℝ) (ht : t ∈ Icc a b) (x : E) :
    HasDerivWithinAt (fun v => P.map v s x) (A t (P.map t s x)) (Icc a b) t := by
  refine ((P.dmap s ht).clm_apply (hasDerivWithinAt_const _ _ x)).congr_deriv ?_
  rw [map_zero,add_zero]
  rfl

end Frame
end
end NewtonI.Linear
