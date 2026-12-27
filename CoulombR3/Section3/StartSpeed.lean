import CoulombR3.Section3.StartRadial
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Start
open Section1 Section2 SimpleGraph Counting
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : ExtendedBackground}


lemma large_speed (hR : 1 ≤ R) (ha : 0 < A) (ht : 0 < t)
    {x v : R3} (hx : x ≠ 0) (hv : ‖v‖ ≤ R) (ne : v ≠ 0)
    (large : t^2 ≤ Y N A (x,v)) :
    ‖v‖ ≤ (K A R + 1) / (t * ‖x‖) := by
  have xp := norm_pos_iff.mpr hx
  have vp := norm_pos_iff.mpr ne
  have mk := large.trans (majorant hR ha hv ne)
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_div] at mk
  have d : (‖v‖ * (t*‖x‖))^2 ≤ K A R := by
    field_simp at mk
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖v‖ * (t*‖x‖) - 1 / 2)]

lemma slice {f : R3 → ℝ≥0∞} (ht : 0 < t) (hc : 0 ≤ C)
    (bound : ∀ v : R3, ‖v‖ ≤ R → v ≠ 0 → f v ≠ 0 →
      ‖v‖ ≤ t ∧ f v ≤ ENNReal.ofReal (C * (‖v‖^2)⁻¹)) :
    (∫⁻ v in FreePin.ball R, f v) ≤ ENNReal.ofReal (C * (vK * t)) := by
  let g := fun v : R3 => ENNReal.ofReal ((‖v‖^2)⁻¹)
  have e : (∫⁻ v in FreePin.ball R, f v) ≤
      ∫⁻ v, ENNReal.ofReal C * (FreePin.ball t).indicator g v := by
    rw [←lintegral_indicator (show MeasurableSet (FreePin.ball R) from
      Metric.isClosed_closedBall.measurableSet)]
    apply lintegral_mono_ae
    filter_upwards [show ∀ᵐ v : R3 ∂volume, v ≠ 0 by simp [ae_iff]] with v ne
    by_cases hv : v ∈ FreePin.ball R
    · rw [indicator_of_mem hv]
      by_cases h : f v = 0
      · simp [h]
      obtain ⟨u,b⟩ := bound v (by simpa [FreePin.ball] using hv) ne h
      rw [indicator_of_mem (show v ∈ FreePin.ball t by simpa [FreePin.ball] using u)]
      rw [ENNReal.ofReal_mul hc] at b
      exact b
    · simp [hv]
  refine e.trans ?_
  have mt : MeasurableSet (FreePin.ball t) := Metric.isClosed_closedBall.measurableSet
  rw [lintegral_const_mul _ ((show Measurable g by unfold g; fun_prop).indicator mt),
    lintegral_indicator mt,ENNReal.ofReal_mul hc]
  exact mul_le_mul_right (inverse_square ht) _

lemma full_slice (hR : 1 ≤ R) (ha : 0 < A) (N : ℝ) (x : R3) :
    (∫⁻ v in FreePin.ball R, ENNReal.ofReal (Y N A (x,v))) ≤
    ENNReal.ofReal (K A R * (vK*R) * (‖x‖^2)⁻¹) := by
  have hk : 0 ≤ K A R := by unfold K; positivity
  rw [mul_right_comm]
  refine slice (by linarith) (by positivity) ?_
  intro v hv ne _
  exact ⟨hv, ENNReal.ofReal_le_ofReal (majorant hR ha hv ne)⟩

lemma tail_slice (hR : 1 ≤ R) (ha : 0 < A) (ht : 0 < t)
    (N : ℝ) {x : R3} (hx : x ≠ 0) :
    (∫⁻ v in FreePin.ball R, tail N A t (x,v)) ≤
    ENNReal.ofReal (K A R * vK * (K A R+1) / t * (‖x‖^3)⁻¹) := by
  have xp := norm_pos_iff.mpr hx
  have hk : 0 ≤ K A R := by unfold K; positivity
  have eq : K A R * vK * (K A R+1) / t * (‖x‖^3)⁻¹ =
      K A R * (‖x‖^2)⁻¹ * (vK * ((K A R + 1)/(t*‖x‖))) := by field_simp
  rw [eq]
  refine slice (by positivity) (by positivity) ?_
  intro v hv ne h
  simp only [tail] at h ⊢
  split
  next d => exact ⟨large_speed hR ha ht hx hv ne d,ENNReal.ofReal_le_ofReal (majorant hR ha hv ne)⟩
  next d => simp [d] at h

end
end CoulombR3.Section3.Start
