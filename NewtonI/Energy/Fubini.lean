import NewtonI.Energy.Work

/-! Time integration and pathwise work on a probability space. -/
open Set Function MeasureTheory
open scoped Classical RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Energy
noncomputable section
set_option maxHeartbeats 750000
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {t C : ℝ} {g : ℝ → X → ℝ} {a b : X → ℝ}

def spaceTime (μ : Measure X) (t : ℝ) (g : ℝ → X → ℝ) :=
  Integrable (uncurry g) ((volume.restrict (Icc 0 t)).prod μ)

lemma spaceTime_of_moments (hg : Measurable (uncurry g))
    (hi : ∀ u ∈ Icc 0 t, Integrable (g u) μ)
    (hn : ∀ u ∈ Icc 0 t, (∫ x, ‖g u x‖ ∂μ) ≤ C) : spaceTime μ t g := by
  refine (integrable_prod_iff hg.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu using hi u hu
  apply Integrable.of_bound hg.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hn u hu

lemma mean_increment (ha : Integrable a μ) (hb : Integrable b μ)
    (hi : spaceTime μ t g)
    (he : ∀ᵐ x ∂μ, IntegrableOn (fun u => g u x) (Icc 0 t) →
      b x-a x = ∫ u in Icc 0 t, g u x) :
    (∫ x, b x ∂μ) - (∫ x, a x ∂μ) = ∫ u in Icc 0 t, ∫ x, g u x ∂μ := by
  rw [← integral_sub hb ha,integral_integral_swap hi]
  apply integral_congr_ae
  unfold spaceTime at hi
  filter_upwards [he,hi.prod_left_ae] with x hx hh using hx hh

lemma ftc {f f' : ℝ → ℝ} (ht : 0 ≤ t) (hc : ContinuousOn f (Icc 0 t))
    (hd : ∀ u ∈ Ioo 0 t, HasDerivAt f (f' u) u) (hi : IntegrableOn f' (Icc 0 t)) :
    f t - f 0 = ∫ u in Icc 0 t, f' u := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hi)).symm

end
end NewtonI.Energy
