import NewtonI.Concentration.Average

/-! The empirical measure as a pushforward of the uniform label law.
Repeated atoms retain their multiplicities. -/
open Set Function MeasureTheory
open scoped ENNReal Classical
namespace NewtonI.Transport
open Concentration
noncomputable section
set_option maxHeartbeats 500000
variable {n : ℕ} (hn : 0 < n) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def labels (_hn : 0 < n) : Measure (Fin n) := (n:ℝ≥0∞)⁻¹ • Measure.count
instance label_prob : IsProbabilityMeasure (labels hn) := by
  constructor
  have h : Measure.count (univ : Set (Fin n)) = (n:ℝ≥0∞) := by
    simp
  rw [labels,smul_apply,smul_eq_mul,h,ENNReal.inv_mul_cancel (by positivity) (by finiteness)]

lemma label_average (f : Fin n → ℝ) : (∫ i, f i ∂labels hn) = (∑ i, f i)/n := by
  rw [labels,integral_smul_measure,integral_count,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    smul_eq_mul,div_eq_mul_inv,mul_comm]

def empirical (x : Fin n → X) := (labels hn).map x
instance empirical_prob (x : Fin n → X) : IsProbabilityMeasure (empirical hn x) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable x).aemeasurable).mpr inferInstance

lemma empirical_map (x : Fin n → X) {f : X → Y} (hf : Measurable f) :
    (empirical hn x).map f = empirical hn (f ∘ x) :=
  Measure.map_map hf (measurable_of_countable x)

lemma empirical_avg (x : Fin n → X) {f : X → ℝ} (hf : Measurable f) :
    (∫ y, f y ∂empirical hn x) = avg f x := by
  rw [empirical,integral_map (measurable_of_countable x).aemeasurable hf.aestronglyMeasurable]
  exact label_average hn _

lemma empirical_ae [MeasurableSingletonClass X] (x : Fin n → X) : ∀ᵐ z ∂empirical hn x, z ∈ range x := by
  exact (ae_map_iff (measurable_of_countable x).aemeasurable
    (Set.finite_range x).measurableSet).mpr (ae_of_all _ (fun i => mem_range_self i))

end
end NewtonI.Transport
