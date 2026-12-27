import CoulombR3.Section3.SeedSummation
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}


variable {X Y : Type} [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]


/-- Borel lower envelope on coded fibres. It dominates any bound valid on the
entire fibre, and stays below the original integrand almost everywhere. -/
theorem envelope (μ : Measure X) [SFinite μ] {π : X → Y} (p : Measurable π)
    {f : X → ℝ≥0∞} (h : Measurable f) :
    ∃ g : Y → ℝ≥0∞, Measurable g ∧ (∀ᵐ x ∂μ, g (π x) ≤ f x) ∧
      ∀ y b, (∀ x, π x = y → b ≤ f x) → b ≤ g y := by
  let t : ℚ → ℝ≥0∞ := fun q => (Real.toNNReal (q:ℝ) : ℝ≥0∞)
  choose T m u e using fun q : ℚ => project_core μ (measurableSet_lt h (measurable_const (a:=t q))) p
  let v (q : ℚ) (y : Y) := if y ∈ T q then t q else ⊤
  refine ⟨fun y => ⨅ q, v q y,Measurable.iInf fun q =>
    Measurable.ite (m q) measurable_const measurable_const,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr e] with x a
    by_contra! z
    obtain ⟨q,_,l,r⟩ := ENNReal.lt_iff_exists_rat_btwn.mp z
    exact r.not_ge ((iInf_le (fun q => v q (π x)) q).trans (by simp [v,a q l,t]))
  intro y b k
  refine le_iInf fun q => ?_
  by_cases hy : y ∈ T q
  · obtain ⟨x,hx,eq⟩ := u q hy
    exact (k x eq).trans ((show f x < t q from hx).le.trans (by simp [v,hy]))
  simp [v,hy]

end
end CoulombR3.Section3.Specification
