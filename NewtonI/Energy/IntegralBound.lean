import NewtonI.Energy.Fubini

/-! A common-integral budget for all prefixes and a moment estimate
for averages of bounded independent observations. -/
open Set Function MeasureTheory
open scoped Classical
namespace NewtonI.Energy
open Concentration
noncomputable section
set_option maxHeartbeats 750000

theorem prefix_control {g : ℝ → ℝ} {T t η : ℝ} (hT : T ≤ 1) (ht : t ∈ Icc 0 T)
    (hp : 0 < η) (hi : IntegrableOn (fun u => g u^2) (Icc 0 T))
    (hb : (∫ u in Icc 0 T, g u^2) ≤ η^2) :
    |∫ u in Icc 0 t, g u| ≤ η := by
  have ha : IntegrableOn (fun u => g u^2) (Icc 0 t) := hi.mono_set (Icc_subset_Icc_right ht.2)
  have hs : (∫ u in Icc 0 t, g u^2) ≤ η^2 :=
    (setIntegral_mono_set hi (ae_of_all _ (fun _ => sq_nonneg _))
      (ae_of_all _ (fun _ h => Icc_subset_Icc_right ht.2 h))).trans hb
  apply abs_integral_le_integral_abs.trans
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*η)
  rw [← integral_const_mul]
  apply (integral_mono_of_nonneg (ae_of_all _ (fun u => mul_nonneg (by positivity) (abs_nonneg (g u))))
    ((show Integrable _ _ from ha).add (integrable_const (η^2))) (ae_of_all _ ?_)).trans
  · simp only [Pi.add_apply,integral_add ha (integrable_const _),setIntegral_const,smul_eq_mul,
      Real.volume_real_Icc_of_le ht.1,sub_zero]
    nlinarith [mul_le_mul_of_nonneg_right (ht.2.trans hT) (sq_nonneg η)]
  intro u
  change 2*η*|g u| ≤ g u^2 + η^2
  nlinarith only [sq_nonneg (|g u|-η),sq_abs (g u)]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {n : ℕ} {f : X → ℝ} {C : ℝ}

theorem moment (hn : 0 < n) (hm : Measurable f) (hb : ∀ᵐ x ∂μ, |f x| ≤ C) :
    (∫ x, (avg f x - ∫ z, f z ∂μ)^2 ∂product μ n) ≤ C^2/n := by
  have hi : MemLp f 2 μ := MemLp.of_bound hm.aestronglyMeasurable C hb
  apply (avg_centered hn hm hi).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : ∀ᵐ x ∂μ, f x^2 ≤ C^2 := by
    filter_upwards [hb] with x hx
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono_ae hi.integrable_sq (integrable_const (C^2)) h

end
end NewtonI.Energy
