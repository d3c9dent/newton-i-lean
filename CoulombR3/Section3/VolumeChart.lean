import CoulombR3.Section3.CoordinatesLayout
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Push a nonnegative observable through the injective restriction, extending
by zero off its image. No choice of measurable witnesses for a history is
needed. -/
theorem chart (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E} {f : E → E}
    {p : E → ℝ≥0∞} (hS : MeasurableSet S) (hp : Measurable p) (inj : InjOn f S)
    (det : ∀ x ∈ S, ContDiffAt ℝ ∞ f x ∧ 1/2 ≤ |(fderiv ℝ f x).det|) :
    ∃ g : E → ℝ≥0∞, Measurable g ∧
      (∀ z, g z ≠ 0 → ∃ x ∈ S, f x = z ∧ p x = g z) ∧
      (∫⁻ x in S, p x ∂μ) ≤ 2 * ∫⁻ z, g z ∂μ := by
  have diff : ∀ x ∈ S, HasFDerivWithinAt f (fderiv ℝ f x) S x := fun x a =>
    ((det x a).1.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have e := measurableEmbedding_of_fderivWithin hS diff inj
  let g := Function.extend (S.domRestrict f) (S.domRestrict p) (fun _ => 0)
  have eq (x) (a : x ∈ S) : g (f x) = p x :=
    e.injective.extend_apply _ _ (⟨x,a⟩ : S)
  refine ⟨g,e.measurable_extend (hp.comp measurable_subtypeVal) measurable_const,?_,?_⟩
  · intro z h
    by_cases b : ∃ x : S, S.domRestrict f x = z
    · obtain ⟨⟨x,a⟩,rfl⟩ := b
      exact ⟨x,a,rfl,(eq x a).symm⟩
    exact (h (Function.extend_apply' _ _ _ b)).elim
  have bd : (∫⁻ z in f '' S, g z ∂μ) ≤ ∫⁻ z, g z ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
  refine le_trans ?_ (mul_le_mul_right bd 2)
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hS diff inj,
      ← lintegral_const_mul' _ _ (by norm_num)]
  apply setLIntegral_mono' hS
  intro x a
  rw [eq x a,← mul_assoc]
  apply le_mul_of_one_le_left' 
  have m := ENNReal.ofReal_le_ofReal (det x a).2
  have b := mul_le_mul_right m (2:ℝ≥0∞)
  refine le_trans ?_ b
  rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

end
end CoulombR3.Section3.TreeVolume
