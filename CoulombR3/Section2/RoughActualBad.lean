import CoulombR3.Section2.RoughBadCutFrame

open Set SimpleGraph MeasureTheory
open scoped ENNReal BigOperators RealInnerProductSpace

namespace CoulombR3.Section2
open CoulombR3.Section1

def roughReadRawPairs {K V Rest : Type*} (e : (K ⊕ K) ⊕ Rest ≃ V) (p : V → RoughPin) :
    (K → RoughPin × RoughPin) × (Rest → RoughPin) :=
  (fun i => (p (e (.inl (.inl i))),p (e (.inl (.inr i)))), fun j => p (e (.inr j)))

theorem roughReadRawPairs_preserves {K V Rest : Type*} [Fintype K] [Fintype V] [Fintype Rest]
    (e : (K ⊕ K) ⊕ Rest ≃ V) (ν : V → Measure RoughPin) [∀ i, IsFiniteMeasure (ν i)] :
    MeasurePreserving (roughReadRawPairs e) (Measure.pi ν)
      ((Measure.pi fun i => (ν (e (.inl (.inl i)))).prod (ν (e (.inl (.inr i))))).prod
        (Measure.pi fun j => ν (e (.inr j)))) := by
  let τ₁ (i : K) := ν (e (.inl (.inl i)))
  let τ₂ (i : K) := ν (e (.inl (.inr i)))
  let τr (j : Rest) := ν (e (.inr j))
  have hre := MeasurePreserving.symm
    (MeasurableEquiv.piCongrLeft (fun _ => RoughPin) e) (measurePreserving_piCongrLeft ν e)
  have hsplit := measurePreserving_sumPiEquivProdPi (fun j => ν (e j))
  have hpair := measurePreserving_sumPiEquivProdPi (fun j : K ⊕ K => ν (e (.inl j)))
  have hprod := MeasurePreserving.symm
    (MeasurableEquiv.arrowProdEquivProdArrow RoughPin RoughPin K)
    (measurePreserving_arrowProdEquivProdArrow RoughPin RoughPin K τ₁ τ₂)
  exact ((hprod.comp hpair).prod (MeasurePreserving.id (Measure.pi τr))).comp (hsplit.comp hre)

namespace RoughCutLayout

variable {V : Type*} [Fintype V] [DecidableEq V] {Rest : Type*} [Fintype Rest] {n : ℕ}
variable {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}
variable (L : RoughCutLayout n Rest U hU root)
variable {a b : ℝ} (B : RoughSpatialField) (g : RoughVertexForces V a b)
variable (h0 : 0 ∈ Icc a b) (z : PhasePoint)

abbrev RawState := (Fin (n+1) → RoughPin × RoughPin) × (Rest → RoughPin)

def cells (s : RawState (n := n) (Rest := Rest)) : RoughArrayState n (Rest → RoughPin) :=
  (fun i => roughCutCoordinates (s.1 i),s.2)

private theorem cells_measurable : Measurable (cells (n := n) (Rest := Rest)) :=
  (Measurable.of_eval (fun i => roughCutCoordinates_measurable.comp
    ((measurable_pi_apply i).comp measurable_fst))).prodMk measurable_snd

noncomputable def badFrame (i : Fin (n+1)) (s : RawState (n := n) (Rest := Rest)) :
    PhasePoint × RoughPin :=
  (L.vertexPhase B g h0 z ∅ (cells s) (L.source i),L.originalBridgePin (cells s) i)

private theorem badFrame_measurable (i : Fin (n+1)) :
    Measurable (L.badFrame B g h0 z i) := by
  apply ((L.vertexPhase_measurable B g h0 z ∅ (L.source i)).comp cells_measurable).prodMk
  by_cases he : (L.cut i).second.val = (L.cut i).first.val + 1
  · simpa [originalBridgePin, he] using (measurable_const (a := ((0,0,0) : RoughPin))
      (α := RawState (n := n) (Rest := Rest)))
  · unfold originalBridgePin
    simp only [he, if_false]
    exact (roughDecodePins_measurable L.index ∅ _).comp cells_measurable

private theorem badFrame_agrees (i : Fin (n+1))
    (x y : Fin (n+1) → RoughPin × RoughPin) (p : Rest → RoughPin)
    (hx : ∀ j, (L.index (.inl (.inl j)) ∈ (treePath U hU root (L.source i)).support ∨
      L.index (.inl (.inr j)) ∈ (treePath U hU root (L.source i)).support) → x j = y j) :
    L.badFrame B g h0 z i (x,p) = L.badFrame B g h0 z i (y,p) := by
  apply Prod.ext
  · change L.vertexPhase B g h0 z ∅ (cells (x,p)) (L.source i) = _
    unfold vertexPhase
    apply roughArrayForest_ancestor
    · intro v hv
      unfold roughDecodePins
      generalize he : L.index.symm v = j
      have h : L.index j = v := L.index.apply_eq_iff_eq_symm_apply.mpr he.symm
      cases j with
      | inr j => rfl
      | inl j =>
        cases j with
        | inl j =>
          have hh := hx j (Or.inl (h.symm ▸ hv))
          simp [cells,hh]
        | inr j =>
          have hh := hx j (Or.inr (h.symm ▸ hv))
          simp [cells,hh]
    · intro v _
      simp [placed]
  · change L.originalBridgePin (cells (x,p)) i = L.originalBridgePin (cells (y,p)) i
    by_cases h : (L.cut i).second.val = (L.cut i).first.val + 1
    · simp [originalBridgePin,h]
    · obtain ⟨j,hj⟩ := L.middlePin_index i h
      simp [originalBridgePin,h,roughDecodePins,hj,cells]

noncomputable def badData (i : Fin (n+1)) :=
  roughBadCutData B h0 (g.force (L.source i))
    (g.force (L.index (.inl (.inl i)))) (g.force (L.bridgeVertex i)) (g.force (L.index (.inl (.inr i))))
    (g.integrable _) (g.integrable _) (g.integrable _) (g.integrable _)

noncomputable def badTest (δ : ℝ) (i : Fin (n+1)) : Set (RawState (n := n) (Rest := Rest)) :=
  (fun s => (L.badFrame B g h0 z i s, roughBadCutCoordinates (s.1 i))) ⁻¹'
    (L.badData B g h0 i).badCut B δ

theorem badTest_measurable (δ : ℝ) (i : Fin (n+1)) :
    MeasurableSet (L.badTest B g h0 z δ i) := by
  have hm : Measurable roughBadCutCoordinates := by unfold roughBadCutCoordinates; fun_prop
  exact ((L.badFrame_measurable B g h0 z i).prodMk
    (hm.comp ((measurable_pi_apply i).comp measurable_fst)))
    ((L.badData B g h0 i).badCut_measurable B δ)

set_option maxHeartbeats 3000000 in
/-- Simultaneous original bad cuts pay one bad-time factor per cut,
with all unselected pins integrated against their original laws. -/
theorem originalBad_bound
    {R : ℝ} (hR : 0 < R)
    (hSym : ∀ t ∈ Icc a b, ∀ z x y, ⟪B.spatial t z x,y⟫ = ⟪x,B.spatial t z y⟫)
    (hSpatialNeg : ∀ t ∈ interior (Icc a 0), ∀ x,
      ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hSpatialPos : ∀ t ∈ interior (Icc 0 b), ∀ x,
      ContinuousAt (Function.uncurry B.spatial) (t,x)) :
    let K := Classical.choose (rough_bad_cut_frame_bound B h0 hR hSym hSpatialNeg hSpatialPos)
    ∀ (ν : V → Measure RoughPin) [∀ v, IsFiniteMeasure (ν v)]
      (m₁ m₂ : Fin (n+1) → Measure R3) [∀ i, IsProbabilityMeasure (m₁ i)]
      [∀ i, IsProbabilityMeasure (m₂ i)] (A₁ A₂ : Fin (n+1) → ℝ≥0∞)
      {δ : ℝ}, 0 < δ → δ ≤ 1 →
      let τ := (volume : Measure ℝ).restrict (Icc a b)
      (∀ i, ν (L.index (.inl (.inl i))) ≤ A₁ i • (τ.prod ((m₁ i).prod (roughPinVelocityLaw R)))) →
      (∀ i, ν (L.index (.inl (.inr i))) ≤ A₂ i • (τ.prod ((m₂ i).prod (roughPinVelocityLaw R)))) →
      Measure.pi ν (roughReadRawPairs L.index ⁻¹' (⋂ i, L.badTest B g h0 z δ i)) ≤
        (∏ i, A₁ i * A₂ i * K * ENNReal.ofReal δ) * ∏ j : Rest, ν (L.index (.inr j)) univ := by
  classical
  intro K
  have huse := (rough_bad_cut_frame_bound B h0 hR hSym hSpatialNeg hSpatialPos).choose_spec.2
  intro ν _ m₁ m₂ _ _ A₁ A₂ δ hδ hδ1 τ hν₁ hν₂
  let μ (i : Fin (n+1)) := (ν (L.index (.inl (.inl i)))).prod (ν (L.index (.inl (.inr i))))
  let ξ := Measure.pi fun j : Rest => ν (L.index (.inr j))
  let cost (i : Fin (n+1)) := A₁ i * A₂ i * K * ENNReal.ofReal δ
  let E := ⋂ i, L.badTest B g h0 z δ i
  have hm : MeasurableSet E := MeasurableSet.iInter (L.badTest_measurable B g h0 z δ)
  change Measure.pi ν (roughReadRawPairs L.index ⁻¹' E) ≤ (∏ i, cost i) * ∏ j : Rest, ν _ univ
  rw [(roughReadRawPairs_preserves L.index ν).measure_preimage hm.nullMeasurableSet]
  change ((Measure.pi μ).prod ξ) E ≤ _
  have hslice (p : Rest → RoughPin) : Measure.pi μ ((fun x => (x,p)) ⁻¹' E) ≤ ∏ i, cost i := by
    let T (i : Fin (n+1)) := (fun x => (x,p)) ⁻¹' L.badTest B g h0 z δ i
    simp only [E, Set.preimage_iInter]
    change Measure.pi μ (⋂ i, T i) ≤ _
    apply roughTree_measure_le_fiber_product μ cost
    apply roughTree_fiber_order_of_independence μ cost T
    · exact fun i => (measurable_id.prodMk measurable_const) (L.badTest_measurable B g h0 z δ i)
    · intro i x y h
      have he := L.badFrame_agrees B g h0 z i x y p (fun j hj => h j (by
        by_contra! hlt
        have hp₀ := (L.cut i).segment.walk.getVert_mem_support (L.cut i).first
        rcases hj with hj | hj
        · rw [L.first_eq] at hj
          exact L.ordered j i hlt _ ((L.cut j).segment.child_mem _) _ hp₀ hj
        · rw [L.second_eq] at hj
          exact L.ordered j i hlt _ ((L.cut j).segment.child_mem _) _ hp₀ hj))
      change (L.badFrame B g h0 z i (x,p),roughBadCutCoordinates (x i)) ∈
        (L.badData B g h0 i).badCut B δ ↔
        (L.badFrame B g h0 z i (y,p),roughBadCutCoordinates (y i)) ∈
          (L.badData B g h0 i).badCut B δ
      rw [he, h i le_rfl]
    · intro i x
      have he (u : RoughPin × RoughPin) := L.badFrame_agrees B g h0 z i (Function.update x i u) x p
        (fun j hj => by
          apply Function.update_of_ne
          intro hij
          subst j
          rcases hj with hj | hj
          · rw [L.first_eq] at hj
            exact L.source_excludes i le_rfl hj
          · rw [L.second_eq] at hj
            exact L.source_excludes i (Nat.le_of_lt (L.cut i).ordered) hj)
      have Hfiber := huse _ _ _ _ (g.integrable (L.source i))
        (g.integrable (L.index (.inl (.inl i)))) (g.integrable (L.bridgeVertex i))
        (g.integrable (L.index (.inl (.inr i)))) (L.badFrame B g h0 z i (x,p))
        _ _ (m₁ i) (m₂ i) hδ hδ1 (hν₁ i) (hν₂ i)
      refine (measure_mono (fun u hu => ?_)).trans Hfiber
      change (L.badFrame B g h0 z i (Function.update x i u,p),
        roughBadCutCoordinates (Function.update x i u i)) ∈ (L.badData B g h0 i).badCut B δ at hu
      rwa [he, Function.update_self] at hu
  rw [Measure.prod_apply_symm hm]
  refine (lintegral_mono (fun p => hslice p)).trans_eq ?_
  rw [lintegral_const, show ξ univ = ∏ j : Rest, ν (L.index (.inr j)) univ from
    Measure.pi_univ _]

end RoughCutLayout
end CoulombR3.Section2
