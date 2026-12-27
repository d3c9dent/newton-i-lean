import NewtonI.Laws.Errors
import NewtonI.Volume.Reversal

/-! Newton-I, §9.3. Probability densities and their products with respect
to the actual Lebesgue volumes on the phase and configuration spaces. -/
open MeasureTheory Set Filter Function
open scoped ENNReal Classical
open CoulombR3.Section1
namespace NewtonI
open Particles
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192

structure Density where
  f : PhasePoint → ℝ
  meas : Measurable f
  nn : ∀ x, 0 ≤ f x
  prob : IsProbabilityMeasure (phaseDensity f)

namespace Density
variable (D : Density)
def law := phaseDensity D.f
instance law_prob : IsProbabilityMeasure D.law := D.prob

lemma integral_eq_one : ∫ z, D.f z = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall D.nn) D.meas.aestronglyMeasurable]
  have h := @measure_univ _ _ D.law D.law_prob
  rw [law,phaseDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  rw [h,ENNReal.toReal_one]

lemma integrable : Integrable D.f volume := by
  by_contra h
  have hz := D.integral_eq_one
  rw [integral_undef h] at hz
  exact zero_ne_one hz

lemma prob_of_integral {f : PhasePoint → ℝ} (hn : ∀ z, 0 ≤ f z)
    (hi : Integrable f volume) (h : (∫ z, f z) = 1) :
    IsProbabilityMeasure (phaseDensity f) := by
  constructor
  rw [phaseDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn),h,ENNReal.ofReal_one]

def tensor {n : ℕ} (x : State n) := ∏ i, D.f (x i)
lemma tensor_meas (n : ℕ) : Measurable (D.tensor (n:=n)) :=
  Finset.measurable_fun_prod _ fun i _ => D.meas.comp (measurable_pi_apply i)
lemma tensor_nn {n : ℕ} (x : State n) : 0 ≤ D.tensor x :=
  Finset.prod_nonneg (fun i _ => D.nn (x i))
lemma tensor_integrable (n : ℕ) : Integrable (D.tensor (n:=n)) volume :=
  Integrable.fintype_prod_dep (μ:=fun _ : Fin n => (volume : Measure PhasePoint))
    (f:=fun _ => D.f) (fun _ => D.integrable)

theorem product_density (n : ℕ) :
    product D.law n = volume.withDensity (fun x => ENNReal.ofReal (D.tensor x)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),← ofReal_integral_eq_lintegral_ofReal
    (D.tensor_integrable n |>.integrableOn) (Eventually.of_forall D.tensor_nn)]
  change ENNReal.ofReal
    (∫ x in univ.pi s, ∏ i, D.f (x i) ∂(Measure.pi (fun _ : Fin n => volume))) = _
  rw [Measure.restrict_pi_pi,integral_fintype_prod_eq_prod (fun _ : Fin n => D.f),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg D.nn)]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [law,phaseDensity,withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal D.integrable.integrableOn (Eventually.of_forall D.nn)

theorem product_real {n : ℕ} {A : Set (State n)} (ha : MeasurableSet A) :
    (product D.law n).real A = ∫ x in A, D.tensor x := by
  rw [measureReal_def,product_density,withDensity_apply _ ha,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall D.tensor_nn)
      (D.tensor_meas n).aestronglyMeasurable]

def mix (G : Density) {η : ℝ} (h : 0 ≤ η) : Density where
  f z := (D.f z + η * G.f z) / (1 + η)
  meas := (D.meas.add (measurable_const.mul G.meas)).div_const _
  nn z := div_nonneg (add_nonneg (D.nn z) (mul_nonneg h (G.nn z))) (by positivity)
  prob := by
    have hi := G.integrable.const_mul η
    refine prob_of_integral (fun z => div_nonneg (add_nonneg (D.nn z)
      (mul_nonneg h (G.nn z))) (by positivity)) ((D.integrable.add hi).div_const _) ?_
    rw [integral_div,integral_add D.integrable hi,integral_const_mul,
      D.integral_eq_one,G.integral_eq_one,mul_one,div_self (by positivity)]

end Density

namespace VP.Picard.Initial
variable (I : Initial) {T t : ℝ}

def initialDensity : Density := ⟨I.p,I.smooth.continuous.measurable,I.nn,I.prob⟩
def atTime (ht : 0 < T) (hT : T ≤ I.T₀) (h : t ∈ Icc 0 T) : Density where
  f := I.full.f t
  meas := by rw [← I.background_eq ht hT t h]; exact (I.background ht hT).hf_meas t
  nn := I.full.nonneg t (Icc_subset_Icc_right hT h)
  prob := by
    rw [← I.background_eq ht hT t h]
    exact (I.background ht hT).hf_prob t h

theorem conserved (ht : 0 < T) (hT : T ≤ I.T₀) (h : t ∈ Icc 0 T) (z : PhasePoint) :
    (I.atTime ht hT h).f ((I.ref ht hT).Φ t z) = I.p z := by
  have he := (I.positiveData ht hT).solution.conserved z h
  exact he.trans (congrFun I.full_initial z)

end VP.Picard.Initial
end
end NewtonI
