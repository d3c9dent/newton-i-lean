import NewtonI.Rough.LongPhysical

open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal NNReal Interval Topology Sym2 RealInnerProductSpace Classical
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Rough
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

universe u
open CoulombR3.Section2.RoughCutLayout
set_option maxHeartbeats 2800000 in
theorem from_pack {a b T R C A q : ℝ} (B : RoughSpatialField)
    (h0 : 0 ∈ Icc a b) (hTb : T ≤ b) (hT : 0 ≤ T) (hR : 0 < R)
    (hC : 0 < C) (hA : 1 ≤ A) (hq : 0 ≤ q)
    (hSym : ∀ t ∈ Icc a b, ∀ z x y, ⟪B.spatial t z x, y⟫ = ⟪x, B.spatial t z y⟫)
    (hNeg : ∀ t ∈ interior (Icc a 0), ∀ x, ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hPos : ∀ t ∈ interior (Icc 0 b), ∀ x, ContinuousAt (Function.uncurry B.spatial) (t,x))
    {Q : Set PhasePoint} (hQ : MeasurableSet Q) (hQfin : (volume : Measure PhasePoint) Q < ⊤) 
    {N Λ : ℝ} (room : Room N Λ B a b) (rΛ : R ≤ Λ) (cΛ : C ≤ Λ)
    (dΛ : A * Real.log N ^ q ≤ Λ) (qΛ : (volume Q).toReal ≤ Λ^30)
    (hhΛ : (rough_actual_bad_time_fiber h0 hSym).choose ≤ Λ) :
    let δ := roughDelta N
    let η := C * δ ^ (150 : ℝ)
    let D := A * Real.log N ^ q
    ∀ {X : Type u} [Fintype X] [DecidableEq X] (Dtree : SimpleGraph X) (htree : Dtree.IsTree)
      (root₀ : X) (P : SimpleGraph X) {r M₀ : ℕ}, 0 < r → FanPathBound P M₀ →
    ∀ chords : Finset (Sym2 X), (∀ e ∈ chords, IsPresentChord Dtree htree P e) →
    packK (2*r) M₀ ≤ chords.card →
    (∃ L : List (Sym2 X), L.Nodup ∧ L.length = 2*r ∧
      (∀ e ∈ L, e ∈ chords ∧ chordCycleLen Dtree e ≤ 300) ∧
      L.Pairwise fun e f => ∀ a ∈ chordCycleVerts Dtree htree e,
        ∀ v ∈ chordCycleVerts Dtree htree f, a ∉ (treePath Dtree htree root₀ v).support) ∨
    (∃ (I : Finset X) (w : X → X) (J : Finset X), J ⊆ I ∧ 2*r ≤ J.card ∧
      (∀ x ∈ J, s(x,w x) ∈ chords) ∧
      let S := insert root₀ (I ∪ I.image w)
      let U := spanTree Dtree htree root₀ S
      let V := {x // x ∈ spanVerts Dtree htree root₀ S}
      let hU := spanTree_isTree Dtree htree root₀ S (Finset.mem_insert_self _ _)
      let root : V := ⟨root₀,subset_spanVerts Dtree htree root₀ S (Finset.mem_insert_self _ _)⟩
      let G := ↥J
      letI := Classical.decRel U.Adj
      ∃ (centre opp : G → V), (∀ j, (centre j).val = j.val ∧ (opp j).val = w j.val) ∧
    ∀ (H : SimpleGraph V), (∀ {v x y}, H.Adj v x → H.Adj v y → x = y) →
    ∀ (g : (V → RoughPin) → RoughVertexForces V a b) (z : PhasePoint)
      (ν : V → Measure RoughPin) [∀ v, IsFiniteMeasure (ν v)]
      (m : V → Measure R3) [∀ v, IsProbabilityMeasure (m v)] (M : ℝ≥0∞),
    1 ≤ M → (∀ x, ν x univ ≤ M) →
    (∀ x (hx : 0 < U.dist root x), ¬ H.Adj (treeParent U hU root x hx) x →
      ν x ≤ ENNReal.ofReal D •
        (((volume : Measure ℝ).restrict (Icc a b)).prod ((m x).prod (roughPinVelocityLaw R)))) →
    (∀ p q, (∀ x (hx : 0 < U.dist root x), H.Adj (treeParent U hU root x hx) x → p x = q x) →
      g p = g q) →
    ∀ E : Set (V → RoughPin), MeasurableSet E →
    (∀ p ∈ E, ∀ x, (p x).1 ∈ Icc a b ∧ ‖(p x).2.2‖ ≤ R ∧
      (roughArrayForest U hU root (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x ∈ Q) →
    (∀ p ∈ E,
      let X := fun x (t : Icc a b) => B.transport ((g p).integrable x) ⟨0,h0⟩
        ((roughArrayForest U hU root (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x) t
      (∀ x t, ‖(X x t).2‖ ≤ C) ∧
      ∀ j, ∃ t : Icc 0 T, let t' : Icc a b := ⟨t,h0.1.trans t.property.1,t.property.2.trans hTb⟩
        ‖(X (centre j) t').1 - (X (opp j) t').1‖ ≤ η) →
    Measure.pi ν E ≤ (2 : ℝ≥0∞)^Fintype.card G *
      (2 * ENNReal.ofReal (N ^ (-double * r)) * M ^ Fintype.card V) * M ^ Fintype.card V) := by
  classical
  intro δ η D X _ _ Dtree htree root₀ P r M₀ hr hfan chords hch hK
  rcases rough_short_order_of_pack Dtree htree root₀ P (show 1 ≤ 2*r by omega) hfan chords hch hK
    with h | ⟨I,w,_,hw,hsep,hroot,hop,hbands⟩
  · exact Or.inl h
  right
  let S := insert root₀ (I ∪ I.image w)
  let U := spanTree Dtree htree root₀ S
  let V := {x // x ∈ spanVerts Dtree htree root₀ S}
  let hU := spanTree_isTree Dtree htree root₀ S (Finset.mem_insert_self _ _)
  let root : V := ⟨root₀,subset_spanVerts Dtree htree root₀ S (Finset.mem_insert_self _ _)⟩
  letI := Classical.decRel U.Adj
  obtain ⟨J,hJ,hcard,hband⟩ := hbands
  refine ⟨I,w,J,hJ,hcard,fun x hx => hw x (hJ hx),?_⟩
  let centre (j : ↥J) : V := ⟨j.val,subset_spanVerts Dtree htree root₀ S
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hJ j.property)))⟩
  let opp (j : ↥J) : V := ⟨w j.val,subset_spanVerts Dtree htree root₀ S
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem w (hJ j.property))))⟩
  have hne : Nonempty (↥J) := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
    exact ⟨⟨v,hv⟩⟩
  have hlevels (j : ↥J) : ∃ l ∈ packBands,
      1 ≤ (treeLevel U (centre j) l).card ∧ (treeLevel U (centre j) l).card ≤ 5 ∧
      (∀ v, l ≤ U.dist (centre j) v → U.dist (centre j) v ≤ l+4 → U.degree v = 2) ∧
      (∀ v, U.dist (centre j) v = l →
        ∃ u, U.dist (centre j) u = l+4 ∧ ∃ p : U.Walk v u, p.length = 4) := by
    obtain ⟨_,hh⟩ := hband j j.property
    exact hh
  choose level hmem hdata using hlevels
  have hbounds (j : ↥J) : 0 < level j ∧ level j + 4 ≤ 32 := by
    have hh := hmem j
    simp only [packBands,Finset.mem_insert,Finset.mem_singleton] at hh
    omega
  have hc (i j : ↥J) (hij : i ≠ j) : 64 < U.dist (centre i) (centre j) := by
    rw [spanTree_dist]
    exact hsep (hJ i.property) (hJ j.property) (fun h => hij (Subtype.ext h))
  have ht (j : ↥J) : 32 < U.dist (centre j) root := by
    rw [spanTree_dist]
    exact hroot j (hJ j.property)
  have ho (i j : ↥J) : 32 < U.dist (centre i) (opp j) := by
    rw [spanTree_dist,SimpleGraph.dist_comm]
    exact hop j (hJ j.property) i (hJ i.property)
  refine ⟨centre,opp,fun _ => ⟨rfl,rfl⟩,?_⟩
  exact long_many.{u} B h0 hTb hT hR hC hA hq hSym hNeg hPos hQ hQfin
      room rΛ cΛ dΛ qΛ hhΛ U hU root centre opp level hr (by simpa using hcard)
    (fun i => (hbounds i).1) (fun i => (hbounds i).2) hc ht ho
    (fun i => (hdata i).1) (fun i => (hdata i).2.1)
    (fun i => (hdata i).2.2.1) (fun i => (hdata i).2.2.2)
end
end NewtonI.Rough
