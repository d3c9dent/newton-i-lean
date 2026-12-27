import CoulombR3.Section2.RoughActualBad
import CoulombR3.Section2.RoughActualGoodBound
import CoulombR3.Section2.RoughBranchMerge

open Set SimpleGraph MeasureTheory
open scoped ENNReal BigOperators RealInnerProductSpace

namespace CoulombR3.Section2
open CoulombR3.Section1

namespace RoughCutLayout

variable {V : Type*} [Fintype V] [DecidableEq V] {Rest : Type*} [Fintype Rest] {n : ℕ}
variable {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}
variable (L : RoughCutLayout n Rest U hU root)
variable {a b : ℝ} (B : RoughSpatialField) (g : RoughVertexForces V a b)
variable (h0 : 0 ∈ Icc a b) (z : PhasePoint)

theorem raw_cells (p : V → RoughPin) :
    cells (roughReadRawPairs L.index p) = roughReadPinPairs L.index p := rfl

set_option maxHeartbeats 2200000 in
/-- Failure of the Jacobian condition at the second ordinary pin is
exactly the actual bad-time event tested in the original array. -/
theorem mem_badTest_iff (s : RawState (n := n) (Rest := Rest)) (i : Fin (n+1)) (δ : ℝ) :
    s ∈ L.badTest B g h0 z δ i ↔
      let c := s.1 i
      let C := L.originalCut B g h0 z (cells s) i
      let t₂ := projIcc a b (h0.1.trans h0.2) c.2.1
      (c.2.1 ∈ Icc a b ∧ ∃ x : R3, x ≠ 0 ∧
        ‖fderiv ℝ (fun u => (C.parent u t₂).1) c.1.2.2 x‖ ≤ δ * ‖x‖) ∨
      ‖c.1.2.2‖ ≤ δ ∨ ‖c.2.2.2‖ ≤ δ := Iff.rfl

/-- Within the physical support restrictions, avoiding a bad cut
supplies exactly the restrictions required by the good-cut pushforward. -/
theorem originalGoodAt_of_not_bad {R δ : ℝ} {Q : Set PhasePoint}
    (s : RawState (n := n) (Rest := Rest)) (i : Fin (n+1))
    (ht : (s.1 i).2.1 ∈ Icc a b) (hR : ‖(s.1 i).1.2.2‖ ≤ R)
    (hQ : (L.originalCut B g h0 z (cells s) i).cut
      (projIcc a b (h0.1.trans h0.2) (s.1 i).2.1).property
      ((s.1 i).1.2.2,(s.1 i).2.2.2) ∈ Q)
    (hbad : s ∉ L.badTest B g h0 z δ i) :
    L.originalGoodAt B g h0 z R δ Q (cells s) i := by
  have hb h := hbad ((L.mem_badTest_iff B g h0 z s i δ).mpr h)
  exact ⟨(lt_of_not_ge (fun h => hb (Or.inr (Or.inl h)))).le,
    (lt_of_not_ge (fun h => hb (Or.inr (Or.inr h)))).le, hR,
    fun h => hb (Or.inl ⟨ht,h⟩), hQ⟩

/-- For a single retained long cut, the physical event is covered by
the actual good-cut pushforward event and the actual bad-time test. -/
theorem originalSingleLong_cover
    {V : Type*} [Fintype V] [DecidableEq V] {U : SimpleGraph V}
    {hU : U.IsTree} [DecidableRel U.Adj] {root : V}
    (L : RoughCutLayout 0 Rest U hU root) (g : RoughVertexForces V a b) (z : PhasePoint)
    {T η C W R δ : ℝ} (hT : T ≤ b) {Q : Set PhasePoint} (centre opp : Fin 1 → V)
    {E : Set (V → RoughPin)}
    (hHit : ∀ p ∈ E, roughReadPinPairs L.index p ∈
      L.EndpointTests B g h0 z (η := η) (C := C) (W := W) hT centre opp ∅)
    (hSupport : ∀ p ∈ E,
      let s := roughReadRawPairs L.index p
      (s.1 0).2.1 ∈ Icc a b ∧ ‖(s.1 0).1.2.2‖ ≤ R ∧
      (L.originalCut B g h0 z (cells s) 0).cut
        (projIcc a b (h0.1.trans h0.2) (s.1 0).2.1).property
        ((s.1 0).1.2.2,(s.1 0).2.2.2) ∈ Q) :
    E ⊆ (roughReadRawPairs L.index ⁻¹' (⋂ i, L.badTest B g h0 z δ i)) ∪
      L.originalGood B g h0 z (η := η) (C := C) (W := W) hT centre opp R δ Q := by
  intro p hp
  let s := roughReadRawPairs L.index p
  by_cases h : s ∈ L.badTest B g h0 z δ 0
  · exact Or.inl (mem_iInter.mpr (fun i => Subsingleton.elim (0 : Fin 1) i ▸ h))
  · right
    apply (L.mem_originalGood B g h0 z).mpr
    refine ⟨hHit p hp, fun i => ?_⟩
    have hi : i = (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst i
    obtain ⟨ht,hR,hQ⟩ := hSupport p hp
    exact L.originalGoodAt_of_not_bad B g h0 z s 0 ht hR hQ h

/-- For one actual long cut the original event pays the sum of the
bad-time factor and the good-cut joint endpoint factor. -/
theorem originalSingleLong_bound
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
    ∃ K : ℝ≥0∞, K < ⊤ ∧ K = (rough_bad_cut_frame_bound B h0 hR hSym hSpatialNeg hSpatialPos).choose ∧
      let w := RoughGoodCutData.phaseWeight B (a := a) (b := b) R δ (A₁ * A₂)
      let G := ENNReal.ofReal ((T + η) * (1 + 2 * W) ^ 3 * C ^ 3 * unitBallVolumeR3 ^ 2 * η ^ 2)
      Measure.pi ν E ≤
        (ENNReal.ofReal A₁ * ENNReal.ofReal A₂ * K * ENNReal.ofReal δ +
          w * G * ENNReal.ofReal (b-a) ^ 2) * ∏ v : Rest, ν (L.index (.inr v)) univ := by
  classical
  let K := Classical.choose (rough_bad_cut_frame_bound B h0 hR hSym hSpatialNeg hSpatialPos)
  have hK : K < ⊤ := (rough_bad_cut_frame_bound B h0 hR hSym hSpatialNeg hSpatialPos).choose_spec.1
  have hbad := L.originalBad_bound B g h0 z hR hSym hSpatialNeg hSpatialPos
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

end RoughCutLayout
end CoulombR3.Section2
