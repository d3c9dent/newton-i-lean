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


variable {X Y I : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p : X → ℝ≥0∞} {g : Y → ℝ≥0∞}
    {C : ℝ≥0∞} {Q : I → Set Y}

/-- A disjoint grid on the new variables. Sections of the inverse problem
need not be measurable. Only their measurable covers are integrated. -/
lemma spread [Countable I] (qm : ∀ i, MeasurableSet (Q i))
    (qd : Pairwise (Disjoint on Q))
    (U : I → Set X) (hm : ∀ i, MeasurableSet (U i))
    (bound : ∀ i, μ (U i) ≤ C * ν (Q i))
    (link : ∀ x, p x ≠ 0 → ∃ i, x ∈ U i ∧ ∀ y ∈ Q i, p x ≤ g y) :
    (∫⁻ x, p x ∂μ) ≤ C * ∫⁻ y, g y ∂ν := by
  let r := fun i => ⨅ y ∈ Q i, g y
  let b : I → X → ℝ≥0∞ := fun i => (U i).indicator (fun _ => r i)
  have h : p ≤ fun x => ∑' i, b i x := by
    intro x
    by_cases z : p x = 0
    · exact z.le.trans bot_le
    obtain ⟨i,m,a⟩ := link x z
    apply le_trans _ (le_tsum (fun i => b i x) i)
    rw [show b i x = r i from indicator_of_mem m _]
    exact le_iInf₂ a
  apply (lintegral_mono h).trans
  rw [lintegral_tsum (f:=b) (fun i => (measurable_const.indicator (hm i)).aemeasurable)]
  have sub : (∫⁻ y in ⋃ i, Q i, g y ∂ν) ≤ ∫⁻ y, g y ∂ν :=
    lintegral_mono' Measure.restrict_le_self le_rfl
  apply le_trans _ (mul_le_mul_right sub C)
  rw [lintegral_iUnion qm qd,← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro i
  have m : (∫⁻ _ in Q i, r i ∂ν) ≤ (∫⁻ y in Q i, g y ∂ν) :=
    setLIntegral_mono' (qm i) fun y a => iInf₂_le y a
  apply le_trans _ (mul_le_mul_right m C)
  dsimp only [b]
  rw [lintegral_indicator (hm i),setLIntegral_const,setLIntegral_const,mul_left_comm C]
  exact mul_le_mul_right (bound i) _

end
end CoulombR3.Section3.TreeVolume
