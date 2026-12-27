import CoulombR3.Section3.StartTrunc
import NewtonI.Background
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartLaw.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


abbrev Pt := PhasePoint
def radius (F : NewtonBackground) := 2 * F.C0
def law (F : NewtonBackground) := phaseDensity (F.f 0)
scoped instance law_probability (F : NewtonBackground) : IsProbabilityMeasure (law F) :=
  F.hf_prob 0 ⟨le_rfl,F.hT.le⟩
lemma radius_one (F : NewtonBackground) : 1 ≤ radius F := by unfold radius; linarith [F.hC0]
def supported (F : NewtonBackground) (x : Pt) := ‖x.1‖ + ‖x.2‖ ≤ F.C0

lemma supported_ae (F : NewtonBackground) : ∀ᵐ x ∂law F, supported F x := by
  rw [ae_iff,law,phaseDensity,withDensity_apply _ (by unfold supported; measurability)]
  apply setLIntegral_eq_zero (by unfold supported; measurability)
  intro x hx
  have e : F.f 0 x = 0 := by
    by_contra h
    exact hx (F.hf_support 0 ⟨le_rfl,F.hT.le⟩ x h)
  simp [e]

lemma box_meas (R : ℝ) : MeasurableSet (box R) :=
  Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet

lemma difference {x y : Pt} (hx : supported F x) (hy : supported F y) :
    x - y ∈ box (radius F) := by
  unfold supported at hx hy
  simp [box,FreePin.ball,radius]
  constructor
  · linarith [norm_sub_le x.1 y.1,norm_nonneg x.2,norm_nonneg y.2]
  · linarith [norm_sub_le x.2 y.2,norm_nonneg x.1,norm_nonneg y.1]

def energy (F : NewtonBackground) (N A : ℝ) := (box (radius F)).indicator (Y N A)

lemma energy_meas (F : NewtonBackground) (N A : ℝ) : Measurable (energy F N A) :=
  (y_meas N A).indicator (box_meas _)

lemma energy_nn (F : NewtonBackground) (N : ℝ) (ha : 0 < A) (x : Pt) :
    0 ≤ energy F N A x := indicator_nonneg (fun z _ => y_nn ha N z) _

lemma energy_neg (F : NewtonBackground) (N A : ℝ) (z : Pt) :
    energy F N A (-z) = energy F N A z := by
  simp [energy,Set.indicator,box,FreePin.ball,Y]

lemma with_law (F : NewtonBackground) (x : Pt)
    (f : Pt → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ y, f (x-y) ∂law F) ≤ ENNReal.ofReal F.Cf * ∫⁻ u, f u := by
  have : (volume : Measure Pt).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure Pt).IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  have me : Measurable (fun y => f (x-y)) := mf.comp (measurable_const.sub measurable_id)
  rw [law,phaseDensity,lintegral_withDensity_eq_lintegral_mul _ (F.hf_meas _).ennreal_ofReal me,
    ←lintegral_sub_left_eq_self f x,←lintegral_const_mul _ me]
  exact lintegral_mono fun y => mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (F.hf_bound _ ⟨le_rfl,F.hT.le⟩ y)) _

end
end NewtonI.Start
