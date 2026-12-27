import NewtonI.Rough.BadGroups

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
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}


variable {Rest Rest' : Type*} [Fintype Rest] [Fintype Rest']
variable {n m k : ℕ} (L : RoughCutLayout n Rest U hU root)
variable {a b : ℝ} (B : RoughSpatialField) (g : RoughVertexForces V a b)
variable (h0 : 0 ∈ Icc a b) (z : PhasePoint)

noncomputable def originalEndpointHit {T η C W : ℝ} (hT : T ≤ b) (v w : V) : Set (V → RoughPin) :=
  roughReadPinPairs L.index ⁻¹' L.EndpointTests B g h0 z
    (η := η) (C := C) (W := W) hT (fun _ : Fin 1 => v) (fun _ : Fin 1 => w) ∅


set_option maxHeartbeats 2000000 in
/-- Combine the actual good and bad branches on any packed family of
long groups. The common event and all pin laws are the original ones. -/
theorem cut_packed {G : Type*} [DecidableEq G]
    (group : Fin (n+1) → G) (hsurj : Function.Surjective group) (groups : Finset G)
    {r : ℕ} (hr : 0 < r) (hr2 : 2 * r ≤ groups.card)
    (hfive : ∀ j ∈ groups, Fintype.card {i : Fin (n+1) // group i = j} ≤ 5)
    (centre opp : G → V) (level : G → ℕ)
    (hpos : ∀ j, 0 < level j) (hlevel : ∀ j, level j + 4 ≤ 32)
    (hrt : ∀ j, 32 < U.dist (centre j) root)
    (hc : ∀ i j, i ≠ j → 64 < U.dist (centre i) (centre j))
    (ho : ∀ i j, 32 < U.dist (centre i) (opp j))
    (hband : ∀ i v, v ∈ (L.cut i).segment.walk.support →
      level (group i) ≤ U.dist (centre (group i)) v ∧
      U.dist (centre (group i)) v ≤ level (group i) + 4)
    (hsep : ∀ (D : SimpleGraph V), D ≤ U → ∀ j,
      (∀ i, group i = j → ∃ e ∈ (L.cut i).segment.walk.edges, e ∉ D.edgeSet) →
      ∀ v, level j + 4 ≤ U.dist (centre j) v → ¬ D.Reachable (centre j) v)
    {R δ T η C W : ℝ}
    (hSym : ∀ t ∈ Icc a b, ∀ z x y, ⟪B.spatial t z x, y⟫ = ⟪x, B.spatial t z y⟫)
    (hSpatialNeg : ∀ t ∈ interior (Icc a 0), ∀ x,
      ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hSpatialPos : ∀ t ∈ interior (Icc 0 b), ∀ x,
      ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hTb : T ≤ b) (hT : 0 ≤ T) (hη : 0 < η) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (ν : V → Measure RoughPin) [∀ v, IsFiniteMeasure (ν v)]
    (m₁ m₂ : Fin (n+1) → Measure R3) [∀ i, IsProbabilityMeasure (m₁ i)]
    [∀ i, IsProbabilityMeasure (m₂ i)]
    (A₁ A₂ : ℝ) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (M : ℝ≥0∞) (hM : 1 ≤ M) (hν : ∀ v, ν v univ ≤ M)
    (hν₁ : ∀ i, ν (L.index (.inl (.inl i))) ≤ ENNReal.ofReal A₁ •
      (((volume : Measure ℝ).restrict (Icc a b)).prod ((m₁ i).prod (roughPinVelocityLaw R))))
    (hν₂ : ∀ i, ν (L.index (.inl (.inr i))) ≤ ENNReal.ofReal A₂ •
      (((volume : Measure ℝ).restrict (Icc a b)).prod ((m₂ i).prod (roughPinVelocityLaw R))))
    {Q : Set PhasePoint} (hQ : MeasurableSet Q) (hQfin : (volume : Measure PhasePoint) Q < ⊤)
    {E : Set (V → RoughPin)}
    (hHit : ∀ p ∈ E, ∀ j ∈ groups, p ∈
      L.originalEndpointHit B g h0 z (η := η) (C := C) (W := W) hTb (centre j) (opp j))
    (hSupport : ∀ p ∈ E, ∀ i,
      let s := roughReadRawPairs L.index p
      (s.1 i).2.1 ∈ Icc a b ∧ ‖(s.1 i).1.2.2‖ ≤ R ∧
      (L.originalCut B g h0 z (cells s) i).cut
        (projIcc a b (h0.1.trans h0.2) (s.1 i).2.1).property
        ((s.1 i).1.2.2,(s.1 i).2.2.2) ∈ Q) :
    let Kbad := Classical.choose (bad_frame B h0 hR hSym hSpatialNeg hSpatialPos)
    let w := RoughGoodCutData.phaseWeight B (a := a) (b := b) R δ (A₁ * A₂)
    let K := ENNReal.ofReal ((T + η) * (1 + 2 * W) ^ 3 * C ^ 3 * unitBallVolumeR3 ^ 2 * η ^ 2)
    let μQ := (volume : Measure PhasePoint) Q
    let τ := ENNReal.ofReal (b-a) ^ 2
    let bad := (5 : ℝ≥0∞) ^ r *
      ((ENNReal.ofReal A₁ * ENNReal.ofReal A₂ * Kbad * ENNReal.ofReal δ) ^ r * M ^ Fintype.card V)
    let good := K ^ r * (max 1 w * max 1 μQ * max 1 τ) ^ (5 * r) * M ^ Fintype.card V
    Measure.pi ν E ≤ (2 : ℝ≥0∞) ^ groups.card * (bad + good) := by
  intro Kbad w K μQ τ bad good
  let hit (j : G) := E ∩
    L.originalEndpointHit B g h0 z (η := η) (C := C) (W := W) hTb (centre j) (opp j)
  apply rough_groups_branch_union (Measure.pi ν) groups r hr2
    (L.badGroup B g h0 z group δ) hit (fun p hp j hj => ⟨hp,hHit p hp j hj⟩) bad good
  · intro J hJ hn
    have hb := cut_groups L B g h0 z group J (hn.symm ▸ hr)
      (fun j hj => hfive j (hJ hj)) hR hSym hSpatialNeg hSpatialPos ν m₁ m₂
      (ENNReal.ofReal A₁) (ENNReal.ofReal A₂) M hM hν hδ hδ1 hν₁ hν₂
    simpa only [hn,bad] using hb
  · intro J hJ hn
    have hJne : J.Nonempty := Finset.card_pos.mp (hn.symm ▸ hr)
    have hh := L.originalGoodGroups_bound B g h0 z group hsurj J (hn.symm ▸ hr)
      (fun j hj => hfive j (hJ hj)) centre opp level hpos hlevel hrt hc ho hband hsep hSym
      hR hδ hδ1 hTb hT hη hC hW ν m₁ m₂ A₁ A₂ hA₁ hA₂ M hM hν hν₁ hν₂ hQ hQfin
      (η := η) (C := C) (W := W) hSupport
    refine (measure_mono (fun p hp => ?_)).trans (by simpa only [good,hn] using hh)
    obtain ⟨j,hj⟩ := hJne
    exact ⟨(hp j hj).2.1,fun j hj => ⟨(hp j hj).1,(hp j hj).2.2⟩⟩


end
end NewtonI.Rough
