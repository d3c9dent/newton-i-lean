import CoulombR3.Section2.RoughCutArray
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


variable {I X : Type} [Fintype I] [DecidableEq I] [MeasurableSpace X] {K : ℝ≥0∞}

theorem replace_fee (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (i : I) (h : K ≠ ⊤) :
    Measure.pi (update μ i (K • μ i)) = K • Measure.pi μ := by
  let f : I → ℝ≥0∞ := fun j => if j=i then K else 1
  have e : update μ i (K • μ i) = fun j => f j • μ j := by
    funext j; by_cases y : j = i
    · subst j; simp [f]
    simp [f,y]
  rw [e]
  have sf (j : I) : IsFiniteMeasure (f j • μ j) := Measure.smul_finite _ (by
    unfold f; split <;> simp [h])
  refine Measure.pi_eq fun s _ => ?_
  rw [smul_apply,smul_eq_mul,Measure.pi_pi]
  simp only [smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
  simp [f]

theorem replace_bound (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (i : I) (h : K ≠ ⊤) (ν : Measure X) [IsFiniteMeasure ν] (b : ν ≤ K • μ i) :
    Measure.pi (update μ i ν) ≤ K • Measure.pi μ := by
  rw [←replace_fee μ i h]
  have l (j : I) : IsFiniteMeasure (update μ i ν j) := by
    by_cases a : j = i
    · subst j; rw [update_self]; infer_instance
    rw [update_of_ne a]; infer_instance
  apply rough_pi_mono
  intro j
  by_cases a : j = i
  · subst j; rw [update_self,update_self]; exact b
  rw [update_of_ne a,update_of_ne a]

end
end CoulombR3.Section3.TreeVolume
