import CoulombR3.Section2.RoughActualBranches
import CoulombR3.Section2.RoughPinSections

open Set SimpleGraph MeasureTheory
open scoped ENNReal BigOperators RealInnerProductSpace

namespace CoulombR3.Section2
open CoulombR3.Section1

namespace RoughCutLayout

variable {V : Type*} [Fintype V] [DecidableEq V] {Rest : Type*} [Fintype Rest]
variable {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}
variable {a b : ℝ} (B : RoughSpatialField) (g : RoughVertexForces V a b)
variable (h0 : 0 ∈ Icc a b) (z : PhasePoint)

set_option maxHeartbeats 1000000 in
/-- For an exterior cut whose two varying pins are free, the actual
single-cut estimate holds at each prescribed configuration of fixed
pins, with every remaining original marginal unchanged. -/
theorem originalSingleLong_fixed_bound
    (L : RoughCutLayout 0 Rest U hU root)
    {R δ T η C W : ℝ}
    (hSym : ∀ t ∈ Icc a b, ∀ z x y, ⟪B.spatial t z x, y⟫ = ⟪x, B.spatial t z y⟫)
    (hSpatialNeg : ∀ t ∈ interior (Icc a 0), ∀ x,
      ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hSpatialPos : ∀ t ∈ interior (Icc 0 b), ∀ x,
      ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hTb : T ≤ b) (hT : 0 ≤ T) (hη : 0 < η) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (ν : V → Measure RoughPin) [∀ v, IsFiniteMeasure (ν v)]
    (free : V → Prop) [DecidablePred free] (fixed : {v // ¬ free v} → RoughPin)
    (hf₁ : free (L.index (.inl (.inl 0)))) (hf₂ : free (L.index (.inl (.inr 0))))
    (m₁ m₂ : Measure R3) [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    (A₁ A₂ : ℝ) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hν₁ : ν (L.index (.inl (.inl 0))) ≤ ENNReal.ofReal A₁ •
      (((volume : Measure ℝ).restrict (Icc a b)).prod (m₁.prod (roughPinVelocityLaw R))))
    (hν₂ : ν (L.index (.inl (.inr 0))) ≤ ENNReal.ofReal A₂ •
      (((volume : Measure ℝ).restrict (Icc a b)).prod (m₂.prod (roughPinVelocityLaw R))))
    {Q : Set PhasePoint} (hQ : MeasurableSet Q) (hQfin : (volume : Measure PhasePoint) Q < ⊤)
    (centre opp : Fin 1 → V) (r : Fin 1 ⊕ Fin 0 ≃ Fin 1)
    (hroot : ∀ y i, (L.finalForest g h0 r y).root (centre i) =
      L.index (.inl (.inr (r (.inl i)))))
    (hopp : ∀ y i j, (L.finalForest g h0 r y).root (centre i) ≠
      (L.finalForest g h0 r y).root (opp j))
    (hv : ∀ i j, centre i ∉ (L.cut j).segment.discarded (L.cut j).first (L.cut j).second)
    (hw : ∀ i j, opp i ∉ (L.cut j).segment.discarded (L.cut j).first (L.cut j).second)
    {E : Set (V → RoughPin)} (hE : MeasurableSet E)
    (hHit : ∀ p ∈ E, roughReadPinPairs L.index p ∈
      L.EndpointTests B g h0 z (η := η) (C := C) (W := W) hTb centre opp ∅)
    (hSupport : ∀ p ∈ E,
      let s := roughReadRawPairs L.index p
      (s.1 0).2.1 ∈ Icc a b ∧ ‖(s.1 0).1.2.2‖ ≤ R ∧
      (L.originalCut B g h0 z (cells s) 0).cut
        (projIcc a b (h0.1.trans h0.2) (s.1 0).2.1).property
        ((s.1 0).1.2.2,(s.1 0).2.2.2) ∈ Q) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ K = (rough_bad_cut_frame_bound B h0 hR hSym hSpatialNeg hSpatialPos).choose ∧
      let w := RoughGoodCutData.phaseWeight B (a := a) (b := b) R δ (A₁ * A₂)
      let G := ENNReal.ofReal ((T + η) * (1 + 2 * W) ^ 3 * C ^ 3 * unitBallVolumeR3 ^ 2 * η ^ 2)
      Measure.pi (fun v : Subtype free => ν v) (roughPinSection free fixed E) ≤
        (ENNReal.ofReal A₁ * ENNReal.ofReal A₂ * K * ENNReal.ofReal δ +
          w * G * ENNReal.ofReal (b-a) ^ 2) * ∏ v : Rest, if free (L.index (.inr v)) then ν (L.index (.inr v)) univ else 1 := by
  let μ (v : V) : Measure RoughPin :=
    if h : free v then ν v else Measure.dirac (fixed ⟨v, h⟩)
  let : ∀ v, IsFiniteMeasure (μ v) := fun v => by
    by_cases hv : free v
    · simp only [μ, dite_eq_left hv]
      infer_instance
    · simp only [μ, dite_eq_right hv]
      infer_instance
  have hm₁ : μ (L.index (.inl (.inl 0))) = ν (L.index (.inl (.inl 0))) := dite_eq_left hf₁
  have hm₂ : μ (L.index (.inl (.inr 0))) = ν (L.index (.inl (.inr 0))) := dite_eq_left hf₂
  obtain ⟨K, hK, hEq, hbound⟩ := L.originalSingleLong_bound B g h0 z hSym hSpatialNeg
    hSpatialPos hR hδ hδ1 hTb hT hη hC hW μ m₁ m₂ A₁ A₂ hA₁ hA₂
    (by simpa only [hm₁] using hν₁) (by simpa only [hm₂] using hν₂) hQ hQfin
    centre opp r hroot hopp hv hw hHit hSupport
  have hmass (v : V) : μ v univ = if free v then ν v univ else 1 := by
    by_cases h : free v <;> simp [μ, h]
  have heq : Measure.pi μ E =
      Measure.pi (fun v : Subtype free => ν v) (roughPinSection free fixed E) :=
    roughPi_apply_fixed ν free fixed hE
  exact ⟨K, hK, hEq, by simpa only [heq, hmass] using hbound⟩

end RoughCutLayout
end CoulombR3.Section2
