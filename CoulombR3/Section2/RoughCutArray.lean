import CoulombR3.Section2.RoughCutStage

/-! Split the original pin array into ordinary velocity pairs, their
time/position metadata, and the remaining pins. -/

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CoulombR3.Section2
open CoulombR3.Section1

abbrev RoughCutCell := PhasePoint × RoughPinParameters

/-- Finite reference product comparison without normalizing its factors. -/
theorem rough_pi_mono {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ ν : ∀ i, Measure (X i))
    [∀ i, SigmaFinite (μ i)] (h : ∀ i, μ i ≤ ν i) : Measure.pi μ ≤ Measure.pi ν := by
  have houter : (Measure.pi μ).toOuterMeasure ≤ OuterMeasure.pi fun i => (ν i).toOuterMeasure := by
    rw [OuterMeasure.le_pi]
    intro s _
    rw [Measure.coe_toOuterMeasure, Measure.pi_pi]
    exact Finset.prod_le_prod' (fun i _ => Measure.le_iff'.mp (h i) _)
  refine Measure.le_iff.mpr fun s hs => ?_
  exact (houter s).trans_eq (by rw [Measure.pi, toMeasure_apply _ _ hs])

def roughReadPinPairs {ι κ Rest : Type*} (e : (κ ⊕ κ) ⊕ Rest ≃ ι)
    (p : ι → RoughPin) : (κ → RoughCutCell) × (Rest → RoughPin) :=
  (fun i => roughCutCoordinates (p (e (.inl (.inl i))), p (e (.inl (.inr i)))),
    fun j => p (e (.inr j)))

/-- This is the exact reindexing law of the original array. In
particular the coordinates of pins not selected for cutting retain
their original laws. -/
theorem roughReadPinPairs_preserves {ι κ Rest : Type*} [Fintype ι] [Fintype κ] [Fintype Rest]
    (e : (κ ⊕ κ) ⊕ Rest ≃ ι) (ν : ι → Measure RoughPin) [∀ i, IsFiniteMeasure (ν i)] :
    MeasurePreserving (roughReadPinPairs e) (Measure.pi ν)
      ((Measure.pi fun i => Measure.map roughCutCoordinates
        ((ν (e (.inl (.inl i)))).prod (ν (e (.inl (.inr i)))))).prod
        (Measure.pi fun j => ν (e (.inr j)))) := by
  let τ₁ (i : κ) := ν (e (.inl (.inl i)))
  let τ₂ (i : κ) := ν (e (.inl (.inr i)))
  let τr (j : Rest) := ν (e (.inr j))
  have hre := MeasurePreserving.symm
    (MeasurableEquiv.piCongrLeft (fun _ => RoughPin) e)
      (measurePreserving_piCongrLeft ν e)

  have hsplit := measurePreserving_sumPiEquivProdPi (fun k => ν (e k))
  have hpair := measurePreserving_sumPiEquivProdPi (fun k : κ ⊕ κ => ν (e (.inl k)))
  have hprod := MeasurePreserving.symm
    (MeasurableEquiv.arrowProdEquivProdArrow RoughPin RoughPin κ)
      (measurePreserving_arrowProdEquivProdArrow RoughPin RoughPin κ τ₁ τ₂)

  have hcoord := measurePreserving_pi (fun i => (τ₁ i).prod (τ₂ i))
    (fun i => Measure.map roughCutCoordinates ((τ₁ i).prod (τ₂ i)))
    (fun i => ⟨roughCutCoordinates_measurable,rfl⟩)
  exact ((hcoord.comp (hprod.comp hpair)).prod (MeasurePreserving.id (Measure.pi τr))).comp
    (hsplit.comp hre)

/-- Initial reference comparison with finite time metadata. The
two velocity costs enter the factor for their own cut only. -/
theorem roughReadPinPairs_domination {ι κ Rest : Type*} [Fintype ι] [Fintype κ] [Fintype Rest]
    (e : (κ ⊕ κ) ⊕ Rest ≃ ι) (ν : ι → Measure RoughPin) [∀ i, IsFiniteMeasure (ν i)]
    (m₁ m₂ : κ → Measure R3) [∀ i, IsProbabilityMeasure (m₁ i)]
    [∀ i, IsProbabilityMeasure (m₂ i)]
    {a b R : ℝ} (hR : 0 < R) (A₁ A₂ : κ → ℝ)
    (hA₁ : ∀ i, 0 ≤ A₁ i)
    (hν₁ : ∀ i, ν (e (.inl (.inl i))) ≤ ENNReal.ofReal (A₁ i) •
      (((volume : Measure ℝ).restrict (Icc a b)).prod ((m₁ i).prod (roughPinVelocityLaw R))))
    (hν₂ : ∀ i, ν (e (.inl (.inr i))) ≤ ENNReal.ofReal (A₂ i) •
      (((volume : Measure ℝ).restrict (Icc a b)).prod ((m₂ i).prod (roughPinVelocityLaw R)))) :
    let τ := (volume : Measure ℝ).restrict (Icc a b)
    let velocity i := ENNReal.ofReal (A₁ i * A₂ i) •
      ((roughPinVelocityLaw R).prod (roughPinVelocityLaw R))
    let metadata i := (τ.prod (m₁ i)).prod (τ.prod (m₂ i))
    Measure.map (roughReadPinPairs e) (Measure.pi ν) ≤
      ((Measure.pi fun i => (velocity i).prod (metadata i)).prod
        (Measure.pi fun j => ν (e (.inr j)))) := by
  dsimp only
  let τ := (volume : Measure ℝ).restrict (Icc a b)
  let v := roughPinVelocityLaw R
  let : IsFiniteMeasure v := ⟨(roughPinVelocityLaw_total hR).trans_lt ENNReal.ofReal_lt_top⟩
  rw [(roughReadPinPairs_preserves e ν).map_eq]
  refine Measure.prod_mono (rough_pi_mono _ _ (fun i => ?_)) le_rfl
  have hm := Measure.map_mono (Measure.prod_mono (hν₁ i) (hν₂ i)) roughCutCoordinates_measurable
  refine hm.trans_eq ?_
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    Measure.map_smul _ roughCutCoordinates_measurable.aemeasurable,
    (roughCutCoordinates_reference_times τ τ v v (m₁ i) (m₂ i)).map_eq,
    ← Measure.prod_smul_left, ENNReal.ofReal_mul (hA₁ i)]

end CoulombR3.Section2
