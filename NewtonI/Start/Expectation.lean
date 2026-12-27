import NewtonI.Start.Law
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartExpectation.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


def payMean (F : NewtonBackground) (A : ℝ) :=
  F.Cf * (nearFee A (radius F) * radius F)
def payTail (F : NewtonBackground) (A : ℝ) :=
  F.Cf * truncFee A (radius F)
lemma pay_nn (F : NewtonBackground) (ha : 0 < A) : 0 ≤ payMean F A ∧ 0 ≤ payTail F A := by
  obtain ⟨h,_,g⟩ := fees (radius_one F) ha
  exact ⟨mul_nonneg F.hCf.le (mul_nonneg h (by linarith [radius_one F])), mul_nonneg F.hCf.le g⟩

def truncated (F : NewtonBackground) (N A t : ℝ) (z : Pt) :=
  if t^2 ≤ energy F N A z then ENNReal.ofReal (energy F N A z) else 0

lemma truncated_meas (F : NewtonBackground) (N A t : ℝ) :
    Measurable (truncated F N A t) := Measurable.ite
  (measurableSet_le measurable_const (energy_meas F N A)) (energy_meas F N A).ennreal_ofReal
  measurable_const

theorem mean_law (F : NewtonBackground) (N : ℝ) (ha : 0 < A) (x : Pt) :
    (∫⁻ y, ENNReal.ofReal (energy F N A (x-y)) ∂law F) ≤ ENNReal.ofReal (payMean F A) := by
  refine (with_law F x _ (energy_meas F N A).ennreal_ofReal).trans ?_
  have eq : (fun z => ENNReal.ofReal (energy F N A z)) =
      (box (radius F)).indicator (fun z => ENNReal.ofReal (Y N A z)) := by
    ext z : 1
    by_cases h : z ∈ box (radius F) <;> simp [energy,h]
  rw [eq,lintegral_indicator (box_meas _),payMean,ENNReal.ofReal_mul F.hCf.le]
  exact mul_le_mul_right (mean_vol N (radius_one F) ha) _

theorem tail_law (F : NewtonBackground) (N : ℝ) (ha : 0 < A) (ht : 1 ≤ t) (x : Pt) :
    (∫⁻ y, truncated F N A t (x-y) ∂law F) ≤
      ENNReal.ofReal (payTail F A * (1+Real.log t) / t) := by
  refine (with_law F x _ (truncated_meas F N A t)).trans ?_
  have eq : truncated F N A t = (box (radius F)).indicator (tail N A t) := by
    funext z
    by_cases h : z ∈ box (radius F) <;> simp [energy,truncated,tail,h]
  rw [eq,lintegral_indicator (box_meas _),payTail,mul_assoc,mul_div_assoc,
    ENNReal.ofReal_mul F.hCf.le]
  exact mul_le_mul_right (truncated_vol N (radius_one F) ha ht) _

def exceed (F : NewtonBackground) (N A d : ℝ) (z : Pt) : ℝ≥0∞ :=
  if d ≤ energy F N A z then 1 else 0
lemma exceed_meas (F : NewtonBackground) (N A d : ℝ) :
    Measurable (exceed F N A d) :=
  Measurable.ite (measurableSet_le measurable_const (energy_meas F N A))
    measurable_const measurable_const

theorem probability_law (F : NewtonBackground) (N : ℝ) (ha : 0 < A) (ht : 1 ≤ t) (x : Pt) :
    (∫⁻ y, exceed F N A (t^2) (x-y) ∂law F) ≤
      ENNReal.ofReal (payTail F A * (1+Real.log t) / t^3) := by
  have hp : 0 < t := by linarith
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr
    (by positivity : 0 < t^2)) ENNReal.ofReal_ne_top).mp
  have me : Measurable (fun y => exceed F N A (t^2) (x-y)) :=
    (exceed_meas F N A (t^2)).comp (measurable_const.sub measurable_id)
  rw [←lintegral_const_mul _ me,←ENNReal.ofReal_mul (by positivity)]
  have eq : t^2 * (payTail F A * (1+Real.log t) / t^3) =
      payTail F A * (1+Real.log t) / t := by field_simp
  rw [eq]
  refine le_trans ?_ (tail_law F N ha ht x)
  apply lintegral_mono
  intro y
  simp only [exceed,truncated]
  split
  next h => rw [mul_one]; exact ENNReal.ofReal_le_ofReal h
  next => simp

end
end NewtonI.Start
