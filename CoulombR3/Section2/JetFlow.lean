import CoulombR3.Section2.JetIntegral
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

open Box Jet
variable {T R L s M : ℝ} {f : ℝ → PhasePoint → ℝ}

def approx (f : ℝ → PhasePoint → ℝ) (s : ℝ) : ℕ → ℝ → PhasePoint → PhasePoint
  | 0 => fun _ x => x
  | n+1 => primitive (fun t => vector f t ∘ approx f s n t) s

theorem flow_good (h : Box R L T f) (hs : s ∈ Icc 0 T)
    (hk : K R L*T ≤ 1/2) (hm : cost 2 M*T ≤ 1)
    (hf : ∀ t ∈ Icc 0 T, Good M (vector f t)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Good 2 (fun x => (h.flow hs).atPhase x t) := by
  have hi := hs.1.trans hs.2
  have H (n : ℕ) : (∀ r ∈ Icc 0 T, Good 2 (approx f s n r)) ∧
      ∀ x, ContinuousOn (fun r => approx f s n r x) (Icc 0 T) := by
    induction n with
    | zero => exact ⟨fun _ _ => Jet.identity,fun _ => continuousOn_const⟩
    | succ n ih =>
      have cj (x) := h.vc _ (ih.2 x)
      constructor
      · intro r hr
        apply integrate (f := fun u => vector f u ∘ approx f s n u) _ hs cj hm hr
        intro u hu
        exact good (Jet.compose (ih.1 u hu) (hf u hu))
      · intro x
        have ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hi).mpr (h.vi _ (ih.2 x))
        have e := intervalIntegral.continuousOn_primitive_interval' ii
          (uIcc_of_le hi ▸ hs : s ∈ [[(0:ℝ),T]])
        rw [uIcc_of_le hi] at e
        exact continuousOn_const.add e
  apply Jet.closed (u := fun n => approx f s n t) (fun n => (H n).1 t ht)
  intro x
  let u := (h.flow hs).atPhase x
  have cu : ContinuousOn u (Icc 0 T) := (h.flow hs).continuousOn _
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_const (c := x)).sub cu)
  have hn : 0 ≤ B := (norm_nonneg _).trans (hB s hs)
  have eq (n : ℕ) (r) (hr : r ∈ Icc 0 T) :
      ‖approx f s n r x-u r‖ ≤ B*(1/2:ℝ)^n := by
    induction n generalizing r with
    | zero => rw [pow_zero,mul_one]; exact hB r hr
    | succ n ih =>
      have sub := uIcc_subset_Icc hs hr
      have ix := ((h.vi _ ((H n).2 x)).mono_set sub).intervalIntegrable (a := s) (b := r)
      have iy := ((h.vi _ cu).mono_set sub).intervalIntegrable (a := s) (b := r)
      change ‖(x + ∫ v in s..r, vector f v (approx f s n v x)) - (h.flow hs).atPhase x r‖ ≤ _
      rw [(h.flow hs).equation x r hr,add_sub_add_left_eq_sub,← intervalIntegral.integral_sub ix iy]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K R L*(B*(1/2:ℝ)^n)) ?_).trans ?_
      · intro v hv
        have hv' := sub (uIoc_subset_uIcc hv)
        exact (h.vlip v hv' _ _).trans (mul_le_mul_of_nonneg_left (ih v hv') (kp R L).le)
      · have hv := (mul_le_mul_of_nonneg_left
          (show |r-s| ≤ T from abs_le.mpr ⟨by linarith [hr.1,hs.2],by linarith [hr.2,hs.1]⟩)
          (kp R L).le).trans hk
        rw [pow_succ,mul_right_comm,mul_comm (K R L * _),← mul_assoc B]
        exact mul_le_mul_of_nonneg_left hv (by positivity)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have e : Tendsto (fun n : ℕ => B*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul B
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [dist_eq_norm]; exact eq n t ht) e
end
end CoulombR3.Section2.Background.Picard
