import CoulombR3.Section2.RoughActualGood

/-! The good-branch bound for the actual pin trajectories of a cut
layout, from the original pin array to retained endpoint hits. -/

open Set SimpleGraph MeasureTheory
open scoped ENNReal BigOperators RealInnerProductSpace

namespace CoulombR3.Section2
open CoulombR3.Section1
open RoughGoodCutData

namespace RoughCutLayout

variable {V Rest : Type*} [Fintype V] [DecidableEq V] [Fintype Rest] {n k : ℕ}
variable {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}
variable (L : RoughCutLayout n Rest U hU root)
variable {a b : ℝ} (B : RoughSpatialField) (g : RoughVertexForces V a b)
variable (h0 : 0 ∈ Icc a b) (z : PhasePoint)

/-- Original pin arrays with the endpoint hits and speed bounds, and
whose selected cuts pass the good restrictions when processed. -/
noncomputable def originalGood {T η C W : ℝ} (hT : T ≤ b) (centre opp : Fin k → V)
    (R δ : ℝ) (Q : Set PhasePoint) : Set (V → RoughPin) :=
  roughReadPinPairs L.index ⁻¹'
    (L.EndpointTests B g h0 z (η := η) (C := C) (W := W) hT centre opp ∅ ∩
      pullback B (L.stage B g h0 z) R δ Q (List.finRange (n + 1)) univ)

/-- The pullback event is precisely the original hits together with
the original good-cut tests, all in the original pin coordinates. -/
theorem mem_originalGood {T η C W R δ : ℝ} {Q : Set PhasePoint}
    {hT : T ≤ b} {centre opp : Fin k → V} {p : V → RoughPin} :
    let s := roughReadPinPairs L.index p
    p ∈ L.originalGood B g h0 z (η := η) (C := C) (W := W) hT centre opp R δ Q ↔
      s ∈ L.EndpointTests B g h0 z (η := η) (C := C) (W := W) hT centre opp ∅ ∧
        ∀ i, L.originalGoodAt B g h0 z R δ Q s i := by
  simp only [originalGood, Set.mem_preimage, Set.mem_inter_iff]
  rw [RoughGoodCutData.mem_good_prefixes]
  apply and_congr_right'
  constructor
  · intro h i
    apply (L.prefixState_retained_iff B g h0 z R δ Q _ i).mp
    have hh := h i.val (by simpa only [List.length_finRange] using i.isLt)
    simpa only [List.getElem_finRange, Fin.cast_mk, prefixState] using hh
  · intro h j hj
    let i : Fin (n + 1) := ⟨j, by simpa only [List.length_finRange] using hj⟩
    have hh := (L.prefixState_retained_iff B g h0 z R δ Q _ i).mpr (h i)
    simpa only [List.getElem_finRange, Fin.cast_mk, prefixState] using hh

set_option maxHeartbeats 3500000 in
/-- The actual long-cut event receives one time-grid factor per
designated root, and only total phase-volume factors from other new
roots. -/
theorem originalGood_bound {Extra : Type*} [Fintype Extra]
    (r : Fin k ⊕ Extra ≃ Fin (n + 1))
    {R δ T η C W : ℝ}
    (hSym : ∀ t ∈ Icc a b, ∀ z x y, ⟪B.spatial t z x, y⟫ = ⟪x, B.spatial t z y⟫)
    (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hTb : T ≤ b) (hT : 0 ≤ T) (hη : 0 < η) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (ν : V → Measure RoughPin) [∀ v, IsFiniteMeasure (ν v)]
    (m₁ m₂ : Fin (n + 1) → Measure R3) [∀ i, IsProbabilityMeasure (m₁ i)]
    [∀ i, IsProbabilityMeasure (m₂ i)]
    (A₁ A₂ : Fin (n + 1) → ℝ) (hA₁ : ∀ i, 0 ≤ A₁ i) (hA₂ : ∀ i, 0 ≤ A₂ i)
    (hν₁ : ∀ i, ν (L.index (.inl (.inl i))) ≤ ENNReal.ofReal (A₁ i) •
      (((volume : Measure ℝ).restrict (Icc a b)).prod ((m₁ i).prod (roughPinVelocityLaw R))))
    (hν₂ : ∀ i, ν (L.index (.inl (.inr i))) ≤ ENNReal.ofReal (A₂ i) •
      (((volume : Measure ℝ).restrict (Icc a b)).prod ((m₂ i).prod (roughPinVelocityLaw R))))
    {Q : Set PhasePoint} (hQ : MeasurableSet Q) (hQfin : (volume : Measure PhasePoint) Q < ⊤)
    (centre opp : Fin k → V)
    (hroot : ∀ y i, (L.finalForest g h0 r y).root (centre i) =
      L.index (.inl (.inr (r (.inl i)))))
    (hopp : ∀ y i j, (L.finalForest g h0 r y).root (centre i) ≠
      (L.finalForest g h0 r y).root (opp j))
    (hv : ∀ i j, centre i ∉ (L.cut j).segment.discarded (L.cut j).first (L.cut j).second)
    (hw : ∀ i j, opp i ∉ (L.cut j).segment.discarded (L.cut j).first (L.cut j).second) :
    let w (i : Fin (n + 1)) := phaseWeight B (a := a) (b := b) R δ (A₁ i * A₂ i)
    let K := ENNReal.ofReal ((T + η) * (1 + 2 * W) ^ 3 * C ^ 3 * unitBallVolumeR3 ^ 2 * η ^ 2)
    let timeMass := ENNReal.ofReal (b - a)
    Measure.pi ν (L.originalGood B g h0 z (η := η) (C := C) (W := W) hTb centre opp R δ Q) ≤
      (∏ i : Fin k, w (r (.inl i)) * K) *
        ((∏ j : Extra, w (r (.inr j)) * (volume : Measure PhasePoint) Q) *
          (∏ _i : Fin (n + 1), timeMass ^ 2) * ∏ v : Rest, ν (L.index (.inr v)) univ) := by
  let E := assembleFinal r ⁻¹'
    L.EndpointTests B g h0 z (η := η) (C := C) (W := W) hTb centre opp Finset.univ
  have hE : MeasurableSet E :=
    (assembleFinal_measurable r) (L.endpointTests_measurable B g h0 z hTb hT hη.le hW centre opp _)
  have hi : ∀ y, Function.Injective ((L.finalForest g h0 r y).root ∘ centre) := by
    intro y i j h
    change (L.finalForest g h0 r y).root (centre i) = (L.finalForest g h0 r y).root (centre j) at h
    rw [hroot y i, hroot y j] at h
    exact Sum.inl.inj (r.injective (Sum.inr.inj (Sum.inl.inj (L.index.injective h))))
  have hcover : L.originalGood B g h0 z (η := η) (C := C) (W := W) hTb centre opp R δ Q ⊆
      roughReadPinPairs L.index ⁻¹' pullback B (L.stage B g h0 z) R δ Q (List.finRange (n + 1))
        (roughReadFinal r ⁻¹' E) := by
    intro p hp
    change roughReadPinPairs L.index p ∈ pullback B (L.stage B g h0 z) R δ Q (List.finRange (n + 1)) (roughReadFinal r ⁻¹' E)
    apply (mem_pullback_iff B (L.stage B g h0 z) R δ Q _ _ _).mpr
    refine ⟨hp.2,?_⟩
    change assembleFinal r (roughReadFinal r _) ∈
      L.EndpointTests B g h0 z (η := η) (C := C) (W := W) hTb centre opp Finset.univ
    rw [assembleFinal_read]
    exact (L.finalState_endpointTests B g h0 z hTb centre opp hv hw _).mpr hp.1
  apply rough_good_branch_from_pins L.index r B h0 hSym hR hδ hδ1 hTb hT hη hC hW
    ν m₁ m₂ A₁ A₂ hA₁ hA₂ hν₁ hν₂ (L.stage B g h0 z) (List.finRange (n + 1))
    (List.nodup_finRange _) (by ext j; simp) hQ hQfin
    (L.finalForest g h0 r) centre opp hi hopp (L.finalFixed z r)
    (fun i => g.force (centre i)) (fun i => g.force (opp i))
    (fun _ => g.integrable _) (fun _ => g.integrable _) hE ?_ hcover
  intro q y he
  have hp : assembleFinal r (q,y) ∈
      L.EndpointTests B g h0 z (η := η) (C := C) (W := W) hTb centre opp Finset.univ := he
  dsimp only
  intro i
  have hh := hp i
  simp only [Function.comp_apply, L.finalTrajectory_eq B g h0 z r centre hroot q y] at hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun t ht => hh.1 ⟨t,ht⟩
  · exact fun u hu t ht => hh.2.1 ⟨u,hu⟩ ⟨t,ht⟩
  · exact fun u hu t ht => hh.2.2.1 ⟨u,hu⟩ ⟨t,ht⟩
  · obtain ⟨t,ht⟩ := hh.2.2.2
    exact ⟨t,t.property,ht⟩

end RoughCutLayout
end CoulombR3.Section2
