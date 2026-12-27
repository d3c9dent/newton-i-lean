import CoulombR3.Section2.RoughMain
import CoulombR3.Section1.ProbeConcentration
import CoulombR3.Section1.RadialIntegral

/-! Ball cost for the ordinary velocity pins in the short-cycle argument. -/

open Set MeasureTheory

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- Every velocity ball of radius `r` has mass at most a constant times
`r²` under the ordinary pin measure `du / ‖u‖`. -/
theorem rough_ordinary_velocity_ball (c : R3) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y : R3 => ‖y‖⁻¹) (Metric.closedBall c r) volume ∧
      (∫ y in Metric.closedBall c r, ‖y‖⁻¹) ≤ 257 * unitBallVolumeR3 * r ^ 2 := by
  let S := Metric.closedBall c r
  let μ := volume.restrict S
  have hSm : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hfin : volume S < ⊤ := measure_closedBall_lt_top
  have : IsFiniteMeasure μ := ⟨by simpa only [μ, Measure.restrict_apply_univ] using hfin⟩
  have hvol : μ.real univ = r ^ 3 * unitBallVolumeR3 := by
    rw [Measure.real, Measure.restrict_apply_univ, ← Measure.real]
    exact volume_real_closedBall_R3 c hr.le
  have hV : 0 ≤ unitBallVolumeR3 := unitBallVolumeR3_nonneg
  have hmeas : AEStronglyMeasurable (fun y : R3 => ‖y‖⁻¹) μ :=
    (continuous_norm.measurable.inv).aestronglyMeasurable
  have hconst : Integrable (fun _ : R3 => r⁻¹) μ :=
    integrable_const _
  have hconstIntegral : (∫ _ : R3, r⁻¹ ∂μ) = unitBallVolumeR3 * r ^ 2 := by
    rw [integral_const, smul_eq_mul, hvol]
    field_simp
  have htri (y : R3) (hy : y ∈ S) : ‖y - c‖ ≤ r := by
    simpa [S, Metric.mem_closedBall, dist_eq_norm] using hy
  by_cases hnear : ‖c‖ ≤ 2 * r
  · let T := {y : R3 | ‖(0 : R3) - y‖ < 4 * r}
    have hsub : S ⊆ T := by
      intro y hy
      have hh := norm_add_le (y - c) c
      simp only [sub_add_cancel] at hh
      change ‖(0 : R3) - y‖ < 4 * r
      rw [zero_sub, norm_neg]
      linarith [htri y hy]
    obtain ⟨hiT, hIT⟩ := setIntegral_inv_norm_sq_ball_zero_le (0 : R3)
      (show 0 < 4 * r by positivity)
    have hi : Integrable (fun y : R3 => (‖y‖ ^ 2)⁻¹) μ := by
      change IntegrableOn (fun y : R3 => (‖y‖ ^ 2)⁻¹) S volume
      simpa only [zero_sub, norm_neg] using hiT.mono_set hsub
    have hIi : (∫ y : R3, (‖y‖ ^ 2)⁻¹ ∂μ) ≤ 256 * unitBallVolumeR3 * r := by
      have ht := setIntegral_mono_set hiT
        (Filter.Eventually.of_forall fun _ => inv_nonneg.mpr (sq_nonneg _)) hsub.eventuallySubset
      simp only [zero_sub, norm_neg] at hIT ht
      exact ht.trans (hIT.trans_eq (by ring))
    have hbound (y : R3) : ‖y‖⁻¹ ≤ r⁻¹ + r * (‖y‖ ^ 2)⁻¹ := by
      by_cases hn : r ≤ ‖y‖
      · exact (inv_anti₀ hr hn).trans (le_add_of_nonneg_right (by positivity))
      · rcases (norm_nonneg y).eq_or_lt with h0 | h0
        · simp [← h0, hr.le]
        · rw [← inv_pow]
          have hh : 1 ≤ r * ‖y‖⁻¹ := by
            rw [← div_eq_mul_inv, one_le_div h0]
            exact le_of_not_ge hn
          exact (by
            have := mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr h0.le)
            nlinarith only [this] : ‖y‖⁻¹ ≤ r * ‖y‖⁻¹ ^ 2).trans
              (le_add_of_nonneg_left (inv_nonneg.mpr hr.le))
    have hg := hconst.add (hi.const_mul r)
    have hI : Integrable (fun y : R3 => ‖y‖⁻¹) μ :=
      hg.mono' hmeas (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        exact hbound y)
    refine ⟨hI, ?_⟩
    have hh := integral_mono hI hg hbound
    change (∫ y : R3, ‖y‖⁻¹ ∂μ) ≤ ∫ y : R3, r⁻¹ + r * (‖y‖ ^ 2)⁻¹ ∂μ at hh
    rw [integral_add hconst (hi.const_mul r), hconstIntegral, integral_const_mul] at hh
    exact hh.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hIi hr.le)).trans_eq (by ring))
  · have hbound : ∀ᵐ y ∂μ, ‖y‖⁻¹ ≤ r⁻¹ :=
      (ae_restrict_mem hSm).mono fun y hy => by
        apply inv_anti₀ hr
        have hh := norm_add_le (c - y) y
        simp only [sub_add_cancel] at hh
        rw [norm_sub_rev] at hh
        linarith [htri y hy, lt_of_not_ge hnear]
    have hi : Integrable (fun y : R3 => ‖y‖⁻¹) μ :=
      hconst.mono' hmeas (hbound.mono fun y hy => by
        simpa only [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] using hy)
    refine ⟨hi, ?_⟩
    have hh := integral_mono_ae hi hconst hbound
    rw [hconstIntegral] at hh
    exact hh.trans (by nlinarith [mul_nonneg hV (sq_nonneg r)])

end CoulombR3.Section2
