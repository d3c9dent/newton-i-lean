import ColdMeanField.Section2.EquilibriumTransport

/-! # The coupling formulation of the transport cost -/

open MeasureTheory Set

namespace ColdMeanField

/-- The transportation plans with prescribed marginals. -/
def transportCouplings {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    Set (Measure (X × X)) :=
  {γ | Measure.map Prod.fst γ = μ ∧ Measure.map Prod.snd γ = ν}

/-- The infimum of the integrated distance over transportation plans. -/
noncomputable def wasserstein1Transport {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : ℝ :=
  sInf ((fun γ : Measure (X × X) => ∫ p, dist p.1 p.2 ∂γ) '' transportCouplings μ ν)

/-- The elementary direction of Kantorovich–Rubinstein duality. -/
theorem wasserstein1_le_transport {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (z : X) (hμ : Integrable (fun x => dist x z) μ) (hν : Integrable (fun x => dist x z) ν) :
    wasserstein1 μ ν ≤ wasserstein1Transport μ ν := by
  let C : Measure (X × X) → ℝ := fun γ => ∫ p, dist p.1 p.2 ∂γ
  change wasserstein1 μ ν ≤ sInf (C '' transportCouplings μ ν)
  apply le_csInf
  · refine ⟨C (μ.prod ν), μ.prod ν, ?_, rfl⟩
    exact ⟨by simp, by simp⟩
  rintro _ ⟨γ, ⟨hleft, hright⟩, rfl⟩
  have hleftI : Integrable (fun p : X × X => dist p.1 z) γ := by
    rw [← hleft] at hμ
    exact hμ.comp_measurable measurable_fst
  have hrightI : Integrable (fun p : X × X => dist p.2 z) γ := by
    rw [← hright] at hν
    exact hν.comp_measurable measurable_snd
  have hcost : Integrable (fun p : X × X => dist p.1 p.2) γ := by
    refine (hleftI.add hrightI).mono' (measurable_fst.dist measurable_snd).aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, Pi.add_apply, dist_comm z p.2]
        using dist_triangle p.1 z p.2
  apply csSup_le (wasserstein1_set_nonempty μ ν)
  rintro _ ⟨φ, hφ, hφμ, hφν, rfl⟩
  rw [← hleft] at hφμ
  rw [← hright] at hφν
  rw [← hleft, ← hright]
  rw [integral_map measurable_fst.aemeasurable hφμ.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hφν.aestronglyMeasurable]
  have h₁ : Integrable (fun p : X × X => φ p.1) γ := hφμ.comp_measurable measurable_fst
  have h₂ : Integrable (fun p : X × X => φ p.2) γ := hφν.comp_measurable measurable_snd
  rw [← integral_sub h₁ h₂]
  refine integral_mono ((hφμ.comp_measurable measurable_fst).sub
    (hφν.comp_measurable measurable_snd)) hcost fun p => ?_
  exact (le_abs_self _).trans (by simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hφ.dist_le_mul p.1 p.2)

end ColdMeanField
