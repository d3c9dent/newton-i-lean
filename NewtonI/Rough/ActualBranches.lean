import NewtonI.Rough.ActualBad

open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal NNReal Interval Topology Sym2 RealInnerProductSpace Classical
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Rough
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

open CoulombR3.Section2.RoughCutLayout

variable {V : Type*} [Fintype V] [DecidableEq V] {Rest : Type*} [Fintype Rest] {n : ℕ}
variable {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}
variable (L : RoughCutLayout n Rest U hU root)
variable {a b : ℝ} (B : RoughSpatialField) (g : RoughVertexForces V a b)
variable (h0 : 0 ∈ Icc a b) (z : PhasePoint)


theorem cut_one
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
    {E : Set (V → RoughPin)}
    (hHit : ∀ p ∈ E, roughReadPinPairs L.index p ∈
      L.EndpointTests B g h0 z (η := η) (C := C) (W := W) hTb centre opp ∅)
    (hSupport : ∀ p ∈ E,
      let s := roughReadRawPairs L.index p
      (s.1 0).2.1 ∈ Icc a b ∧ ‖(s.1 0).1.2.2‖ ≤ R ∧
      (L.originalCut B g h0 z (cells s) 0).cut
        (projIcc a b (h0.1.trans h0.2) (s.1 0).2.1).property
        ((s.1 0).1.2.2,(s.1 0).2.2.2) ∈ Q) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ K = (bad_frame B h0 hR hSym hSpatialNeg hSpatialPos).choose ∧
      let w := RoughGoodCutData.phaseWeight B (a := a) (b := b) R δ (A₁ * A₂)
      let G := ENNReal.ofReal ((T + η) * (1 + 2 * W) ^ 3 * C ^ 3 * unitBallVolumeR3 ^ 2 * η ^ 2)
      Measure.pi ν E ≤
        (ENNReal.ofReal A₁ * ENNReal.ofReal A₂ * K * ENNReal.ofReal δ +
          w * G * ENNReal.ofReal (b-a) ^ 2) * ∏ v : Rest, ν (L.index (.inr v)) univ := by
  classical
  let K := Classical.choose (bad_frame B h0 hR hSym hSpatialNeg hSpatialPos)
  have hK : K < ⊤ := (bad_frame B h0 hR hSym hSpatialNeg hSpatialPos).choose_spec.1
  have hbad := cut_bad L B g h0 z hR hSym hSpatialNeg hSpatialPos
  have h₁ (i : Fin 1) : ν (L.index (.inl (.inl i))) ≤ ENNReal.ofReal A₁ •
      (((volume : Measure ℝ).restrict (Icc a b)).prod (m₁.prod (roughPinVelocityLaw R))) := by
    rwa [Subsingleton.elim i (0 : Fin 1)]
  have h₂ (i : Fin 1) : ν (L.index (.inl (.inr i))) ≤ ENNReal.ofReal A₂ •
      (((volume : Measure ℝ).restrict (Icc a b)).prod (m₂.prod (roughPinVelocityLaw R))) := by
    rwa [Subsingleton.elim i (0 : Fin 1)]
  have hb := hbad ν (fun _ => m₁) (fun _ => m₂) (fun _ => ENNReal.ofReal A₁)
    (fun _ => ENNReal.ofReal A₂) hδ hδ1 h₁ h₂
  have hg := L.originalGood_bound B g h0 z r hSym hR hδ hδ1 hTb hT hη hC hW
    ν (fun _ => m₁) (fun _ => m₂) (fun _ => A₁) (fun _ => A₂) (fun _ => hA₁) (fun _ => hA₂)
    h₁ h₂ hQ hQfin centre opp hroot hopp hv hw
  have hcover := L.originalSingleLong_cover B h0 g z (δ := δ) hTb centre opp hHit hSupport
  refine ⟨K,hK,rfl,(measure_mono hcover).trans ((measure_union_le _ _).trans ?_)⟩
  dsimp only at hb hg ⊢
  rw [add_mul]
  simpa [RoughCutLayout.Slot, Fin.prod_univ_one, mul_assoc, K] using add_le_add hb hg


end
end NewtonI.Rough
