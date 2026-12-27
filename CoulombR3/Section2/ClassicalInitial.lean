import CoulombR3.Section2.ClassicalContinuation
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure Initial where
  p : PhasePoint → ℝ
  compact : HasCompactSupport p
  smooth : ContDiff ℝ ∞ p
  nn : ∀ z, 0 ≤ p z
  prob : IsProbabilityMeasure (phaseDensity p)

namespace Initial
variable (I : Initial)
theorem exists_data :
    ∃ s : ℝ, 0 < s ∧ ∃ B : PositiveData s s, B.f 0 = I.p ∧ B.E = selfField B.f ∧
      ∃ P : ClassicalDensity s, P.f = B.f ∧ P.f 0 = I.p := by
  obtain ⟨T,_,P,hp,s,hs,hle,B,hf,he⟩ := local_classical I.compact I.smooth I.nn I.prob
  exact ⟨s,hs,B,(congrFun hf 0).trans hp,by rw [he,hf],P.shorten hle,hf.symm,hp⟩

def time := I.exists_data.choose
theorem positive : 0 < I.time := I.exists_data.choose_spec.1
def data : PositiveData I.time I.time := I.exists_data.choose_spec.2.choose
theorem at_zero : I.data.f 0 = I.p := I.exists_data.choose_spec.2.choose_spec.1
def extended := I.data.extended
theorem density {t : ℝ} (ht : t ∈ Icc 0 I.time) :
    I.extended.f t = I.data.f t := I.data.solution.f_eq ht
theorem initial : I.extended.f 0 = I.p := (I.density ⟨le_rfl,I.positive.le⟩).trans I.at_zero
def solution : ClassicalDensity I.time := I.exists_data.choose_spec.2.choose_spec.2.2.choose
theorem solution_initial : I.solution.f 0 = I.p :=
  I.exists_data.choose_spec.2.choose_spec.2.2.choose_spec.2
theorem agree {T : ℝ} (Q : ClassicalDensity T) (h : Q.f 0 = I.p) :
    ∀ t ∈ Icc 0 (min I.time T), I.solution.f t = Q.f t :=
  overlap I.solution Q (I.solution_initial.trans h.symm)
theorem field_budget :
    (∫ t in Icc 0 I.time, (t+I.time)*I.solution.D₀ t) ≤ 1/16 := by
  have he : I.solution.f = I.data.f := I.exists_data.choose_spec.2.choose_spec.2.2.choose_spec.1
  have hh : ∀ t ∈ Icc 0 I.time, I.solution.D₀ t ≤ I.data.D t := by
    intro t ht
    apply ciSup_le
    intro x
    rw [he,← show I.data.E = selfField I.data.f from I.exists_data.choose_spec.2.choose_spec.2.1,
      (I.data.de _ ht x).fderiv]
    exact I.data.bd _ ht x
  have hi : IntegrableOn I.solution.D₀ (Icc 0 I.time) :=
    (sup_integrable I.positive.le I.solution.cj I.solution.bj).congr_fun
      (fun t h => (I.solution.d_eq t h).symm) measurableSet_Icc
  have hc : ContinuousOn (fun t : ℝ => t+I.time) (Icc 0 I.time) := by fun_prop
  exact (setIntegral_mono_on (hi.continuousOn_mul hc isCompact_Icc)
    (I.data.integrable.continuousOn_mul hc isCompact_Icc) measurableSet_Icc
    (fun t ht => mul_le_mul_of_nonneg_left (hh _ ht) (add_nonneg ht.1 I.positive.le))).trans I.data.budget
end Initial
end
end CoulombR3.Section2.Background.Picard
