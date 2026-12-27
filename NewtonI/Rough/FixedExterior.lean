import NewtonI.Rough.FixedCut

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
open RoughGoodCutData RoughCutLayout

universe u

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Apply the single-chord estimate to the chosen exterior pair in the
original fixed-subtree pin section. The terminal endpoint is retained
on the cut side, and the hit is measured on the uncut trajectories. -/
theorem exterior_section
    {V : Type u} [Fintype V] [DecidableEq V] {U : SimpleGraph V} {hU : U.IsTree}
    [DecidableRel U.Adj] {root w : V}
    (S : RoughOutwardFour U hU root) (i j : Fin 4)
    (hChord : S.walk.edges ⊆ (treePath U hU S.last w).edges)
    (hFar : 4 < U.dist w S.last) (hij : i.val < j.val) (hgap : j.val ≤ i.val + 2)
    (hdeg : ∀ k, i.val < k → k ≤ j.val → U.degree (S.walk.getVert k) = 2)
    {a b : ℝ} (B : RoughSpatialField) (g : RoughVertexForces V a b)
    (h0 : 0 ∈ Icc a b) (z : PhasePoint)
    {R δ T η C : ℝ}
    (hSym : ∀ t ∈ Icc a b, ∀ z x y, ⟪B.spatial t z x, y⟫ = ⟪x, B.spatial t z y⟫)
    (hSpatialNeg : ∀ t ∈ interior (Icc a 0), ∀ x,
      ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hSpatialPos : ∀ t ∈ interior (Icc 0 b), ∀ x,
      ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hTb : T ≤ b) (hT : 0 ≤ T) (hη : 0 < η) (hC : 0 ≤ C)
    (ν : V → Measure RoughPin) [∀ v, IsFiniteMeasure (ν v)]
    (free : V → Prop) [DecidablePred free] (fixed : {v // ¬ free v} → RoughPin)
    (hf₁ : free (S.child i)) (hf₂ : free (S.child j))
    (m₁ m₂ : Measure R3) [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    (A₁ A₂ : ℝ) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hν₁ : ν (S.child i) ≤ ENNReal.ofReal A₁ •
      (((volume : Measure ℝ).restrict (Icc a b)).prod (m₁.prod (roughPinVelocityLaw R))))
    (hν₂ : ν (S.child j) ≤ ENNReal.ofReal A₂ •
      (((volume : Measure ℝ).restrict (Icc a b)).prod (m₂.prod (roughPinVelocityLaw R))))
    {Q : Set PhasePoint} (hQ : MeasurableSet Q) (hQfin : (volume : Measure PhasePoint) Q < ⊤)
    {E : Set (V → RoughPin)} (hE : MeasurableSet E)
    (hSupport : ∀ p ∈ E, (p (S.child j)).1 ∈ Icc a b ∧ ‖(p (S.child i)).2.2‖ ≤ R ∧
      (roughArrayForest U hU root g h0 ∅ p).vertexPhase B h0 (fun _ => z) (S.child j) ∈ Q)
    (hDynamics : ∀ p ∈ E,
      let trajectory := fun v (t : Icc a b) => B.transport (g.integrable v) ⟨0,h0⟩
        ((roughArrayForest U hU root g h0 ∅ p).vertexPhase B h0 (fun _ => z) v) t
      (∀ v t, ‖(trajectory v t).2‖ ≤ C) ∧
      ∃ t : Icc 0 T, let t' : Icc a b := ⟨t,h0.1.trans t.property.1,t.property.2.trans hTb⟩
        ‖(trajectory S.last t').1 - (trajectory w t').1‖ ≤ η) :
    ∃ (Rest : Type u) (_ : Fintype Rest) (L : RoughCutLayout 0 Rest U hU root) (K : ℝ≥0∞),
      K < ⊤ ∧ K = (bad_frame B h0 hR hSym hSpatialNeg hSpatialPos).choose ∧ L.index (.inl (.inl 0)) = S.child i ∧ L.index (.inl (.inr 0)) = S.child j ∧
      let W := RoughGoodCutData.phaseWeight B (a := a) (b := b) R δ (A₁ * A₂)
      let G := ENNReal.ofReal ((T + η) * (1 + 2 * C) ^ 3 * C ^ 3 * unitBallVolumeR3 ^ 2 * η ^ 2)
      Measure.pi (fun v : Subtype free => ν v) (roughPinSection free fixed E) ≤
        (ENNReal.ofReal A₁ * ENNReal.ofReal A₂ * K * ENNReal.ofReal δ +
          W * G * ENNReal.ofReal (b-a) ^ 2) *
        ∏ v : Rest, if free (L.index (.inr v)) then ν (L.index (.inr v)) univ else 1 := by
  classical
  obtain ⟨Rest, hRest, L, hL, hidx₁, hidx₂⟩ := rough_exterior_single_layout S i j hij hgap hdeg
  letI := hRest
  obtain ⟨edge, hEdge, hMissing⟩ := L.remainingGraph_missing 0
  rw [hL] at hEdge
  obtain ⟨hr, ho⟩ := rough_exterior_cut_disconnects S rfl hChord L.remainingGraph
    L.remainingGraph_le hEdge hMissing
  obtain ⟨hroot, hopp⟩ := RoughCutLayout.singleFinalRoots g h0 L S.last w hr ho
  obtain ⟨hv, hw⟩ := rough_exterior_cut_keeps_endpoints S w hFar i j
  let centre : Fin 1 → V := fun _ => S.last
  let opp : Fin 1 → V := fun _ => w
  let r := Equiv.sumEmpty (Fin 1) (Fin 0)
  have hv' : ∀ x l, centre x ∉ (L.cut l).segment.discarded (L.cut l).first (L.cut l).second := by
    intro x l
    rw [show l = 0 from Fin.ext (by have := l.isLt; omega),hL]
    exact hv
  have hw' : ∀ x l, opp x ∉ (L.cut l).segment.discarded (L.cut l).first (L.cut l).second := by
    intro x l
    rw [show l = 0 from Fin.ext (by have := l.isLt; omega),hL]
    exact hw
  have hhit p (hp : p ∈ E) : roughReadPinPairs L.index p ∈
      L.EndpointTests B g h0 z (η := η) (C := C) (W := C) hTb centre opp ∅ := by
    have he v t : L.trajectory B g h0 z ∅ (roughReadPinPairs L.index p) v t =
        B.transport (g.integrable v) ⟨0,h0⟩
          ((roughArrayForest U hU root g h0 ∅ p).vertexPhase B h0 (fun _ => z) v) t := by
      unfold RoughCutLayout.trajectory
      rw [L.original_vertexPhase B g h0 z]
    apply L.endpointTests_of_actual_hits B g h0 z hTb centre opp _ (fun v t => ?_) (fun x => ?_)
    · rw [he]
      exact (hDynamics p hp).1 v t
    · simpa only [he,centre,opp] using (hDynamics p hp).2
  have hs p (hp : p ∈ E) :
      let s := roughReadRawPairs L.index p
      (s.1 0).2.1 ∈ Icc a b ∧ ‖(s.1 0).1.2.2‖ ≤ R ∧
      (L.originalCut B g h0 z (cells s) 0).cut
        (projIcc a b (h0.1.trans h0.2) (s.1 0).2.1).property
        ((s.1 0).1.2.2,(s.1 0).2.2.2) ∈ Q := by
    obtain ⟨ht,hu,hq⟩ := hSupport p hp
    have hq' : L.vertexPhase B g h0 z ∅ (roughReadPinPairs L.index p)
        (L.index (.inl (.inr 0))) ∈ Q := by
      rw [L.original_vertexPhase B g h0 z,hidx₂]
      exact hq
    exact L.cut_support_of_original B g h0 z p 0 (hidx₂.symm ▸ ht) (hidx₁.symm ▸ hu) hq'
  obtain ⟨K,hK,hEq,hBound⟩ := cut_fixed B g h0 z L hSym hSpatialNeg hSpatialPos
    hR hδ hδ1 hTb hT hη hC hC ν free fixed (hidx₁.symm ▸ hf₁) (hidx₂.symm ▸ hf₂)
    m₁ m₂ A₁ A₂ hA₁ hA₂ (hidx₁.symm ▸ hν₁) (hidx₂.symm ▸ hν₂) hQ hQfin
    centre opp r (fun y x => by simpa [r,centre,show x = 0 from Subsingleton.elim _ _] using hroot y)
    (fun y _ _ => hopp y) hv' hw' hE hhit hs
  exact ⟨Rest,hRest,L,K,hK,hEq,hidx₁,hidx₂,hBound⟩
end
end NewtonI.Rough
