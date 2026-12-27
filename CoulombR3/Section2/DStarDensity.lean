import CoulombR3.Section2.LocalTests
open MeasureTheory Set Filter
open scoped ENNReal
namespace CoulombR3.Section2.LocalEdge
open CoulombR3.Section1
variable {k : ℕ} {P : GroupSystem k}

noncomputable def hatQ (e : LocalEdge P) (t : ℝ) :=
  P.qScale e.left e.right (min P.t₁ (max t 0))

theorem dStar_dom (e : LocalEdge P) {T a A : ℝ} (h0 : P.t₀ = 0)
    (ht : 0 < T) (ha : 0 < a) (hA : 0 < A) (hn : 3 ≤ P.N) :
    e.dStar a ≤ ENNReal.ofReal (A * Real.log P.N) •
      (e.omega T a A).withDensity (fun t => ENNReal.ofReal (e.hatQ t)) := by
  have hs : 0 ≤ P.t₁ := h0 ▸ P.ht
  have hN := P.hN
  have hL := log_pos_of_three_le hn
  have hr (t : ℝ) (h : t ∈ Icc 0 P.t₁) : 0 < P.r e.left e.right t :=
    P.hsep _ _ e.property.2.1 e.property.2.2 t (by simpa only [h0] using h)
  have hr0 := hr 0 ⟨le_rfl,hs⟩
  have hq0 := P.qScale_pos_of_r_pos hr0
  have hb : 0 < P.pulseInitialWindow e.left e.right a := lt_min ha (div_pos hr0 hq0)
  have hc : Continuous e.hatQ := by
    apply continuousOn_univ.mp
    apply (P.qScale_continuousOn e.property.2).comp
      (show Continuous (fun t : ℝ => min P.t₁ (max t 0)) by fun_prop).continuousOn
    intro t _
    rw [GroupSystem.J,h0]
    exact ⟨le_min hs (le_max_right ..),min_le_left ..⟩
  have hm := hc.measurable.ennreal_ofReal
  have hf := P.pulseWeightDensity_continuousOn e.left e.right h0 e.property.2 hr T
  have hf' := (hf.mono Ioc_subset_Icc_self).aemeasurable (μ:=volume) measurableSet_Ioc
  rw [omega,GroupSystem.pulseWeightMeasure,withDensity_smul_measure,smul_smul,
      ← ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (by positivity),ENNReal.ofReal_one,one_smul,
      dStar,GroupSystem.pulseDStarMeasure,pulseTimeMeasure,pulseTimeMeasure,withDensity_add_measure]
  apply add_le_add
  · rw [← withDensity_const,← withDensity_const,← withDensity_mul _ measurable_const hm]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
    simp only [Pi.mul_apply,hatQ,max_eq_right h.2,min_eq_right hs]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    field_simp
    exact le_rfl
  rw [← withDensity_mul₀ hf'.ennreal_ofReal hm.aemeasurable]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
  have hrt := hr t (Ioc_subset_Icc_self h)
  have hqt := P.qScale_pos_of_r_pos hrt
  have hw := P.pulseWeightDensity_nonneg e.left e.right (Ioc_subset_Icc_self h) hr ht hn
  simp only [Pi.mul_apply,hatQ,max_eq_left h.1.le,min_eq_right h.2]
  rw [← ENNReal.ofReal_mul hw]
  apply ENNReal.ofReal_le_ofReal
  unfold GroupSystem.pulseWeightDensity
  rw [add_mul]
  have hl := blockLen_pos ht hn
  apply le_add_of_nonneg_of_le (by positivity)
  field_simp
  nlinarith [abs_nonneg (Real.log (P.qScale e.left e.right t))]
end CoulombR3.Section2.LocalEdge



