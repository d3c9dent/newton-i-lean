import CoulombR3.Section2.RoughCutRetention
import CoulombR3.Section2.RoughPinProduct

/-! Ancestor dependence for the actual ordinary pin coordinates. -/

open Set SimpleGraph MeasureTheory
open scoped ENNReal BigOperators RealInnerProductSpace

namespace CoulombR3.Section2
open CoulombR3.Section1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The entering pin of each non-root vertex gives the actual rooted
parent recursion, with fixed vertex forces in its frozen pin record. -/
noncomputable def roughForestOfPins (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    {a b : ℝ} (pin : V → RoughFrozenPin a b) : RoughRootedForest V a b where
  parent v := if h : 0 < U.dist root v then some (treeParent U hU root v h, pin v) else none
  depth := U.dist root
  parent_lt := by
    intro v p ep h
    split at h
    · next hp =>
      have he := (Prod.mk.inj (Option.some.inj h)).1
      subst p
      exact Nat.lt_of_succ_le (treeParent_spec U hU root v hp).2.le
    · contradiction

theorem rough_parent_path_subset (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] {root v : V}
    (h : 0 < U.dist root v) :
    (treePath U hU root (treeParent U hU root v h)).support ⊆ (treePath U hU root v).support := by
  let p := treeParent U hU root v h
  have hk := treeParent_spec U hU root v h
  let q := (treePath U hU root p).concat hk.1.symm
  have hl : q.length = U.dist root v := by
    rw [Walk.length_concat, treePath_length]
    exact hk.2
  have he := eq_treePath_of_isPath U hU (q.isPath_of_length_eq_dist hl)
  rw [← he]
  intro z hz
  simp only [q, Walk.support_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
  exact Or.inl hz

/-- Agreement of the entering pins along the root path implies
agreement of the current vertex phase. This includes upstream phases
used to initialize cut maps. -/
theorem rough_vertexPhase_ancestor_congr (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    {a b : ℝ} (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (p q : V → RoughFrozenPin a b) (α : V → PhasePoint) (v : V)
    (h : ∀ w ∈ (treePath U hU root v).support, p w = q w) :
    (roughForestOfPins U hU root p).vertexPhase B h0 α v =
      (roughForestOfPins U hU root q).vertexPhase B h0 α v := by
  rw [RoughRootedForest.vertexPhase_parent, RoughRootedForest.vertexPhase_parent]
  by_cases hp : 0 < U.dist root v
  · let par := treeParent U hU root v hp
    have he := h v (treePath U hU root v).end_mem_support
    simp only [roughForestOfPins, hp, dite_true]
    rw [he]
    apply congrArg ((q v).transport B h0)
    exact rough_vertexPhase_ancestor_congr U hU root B h0 p q α par
      (fun w hw => h w (rough_parent_path_subset U hU hp hw))
  · simp only [roughForestOfPins, hp, dite_false]
termination_by U.dist root v
decreasing_by
  change U.dist root (treeParent U hU root v hp) < U.dist root v
  exact Nat.lt_of_succ_le (treeParent_spec U hU root v hp).2.le

/-- The geometric deepest-first non-dependence statement becomes
independence of upstream trajectories from those coordinates. -/
theorem rough_upstream_phase_unchanged (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    {a b : ℝ} (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (p q : V → RoughFrozenPin a b) (α : V → PhasePoint)
    (S T : RoughOutwardFour U hU root)
    (horder : ∀ x ∈ S.walk.support, ∀ y ∈ T.walk.support,
      x ∉ (treePath U hU root y).support)
    (hchange : ∀ x ∉ S.walk.support, p x = q x)
    (y : V) (hy : y ∈ T.walk.support) :
    (roughForestOfPins U hU root p).vertexPhase B h0 α y =
      (roughForestOfPins U hU root q).vertexPhase B h0 α y := by
  apply rough_vertexPhase_ancestor_congr
  exact fun x hx => hchange x (fun hs => horder x hs y hy hx)

/-- With the cut blocks indexed in deepest-first order, a test at a
later block uses only its own pair and the upstream phase. A local
fiber cost for that test therefore multiplies over the original
independent block laws. -/
theorem rough_ordered_upstream_fibers {X : Type*} [MeasurableSpace X] [Nonempty X]
    {k : ℕ} (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    {a b : ℝ} (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (S : Fin k → RoughOutwardFour U hU root)
    (horder : ∀ i j, i < j → ∀ x ∈ (S i).walk.support, ∀ y ∈ (S j).walk.support,
      x ∉ (treePath U hU root y).support)
    (pin : (Fin k → X) → V → RoughFrozenPin a b)
    (hlocal : ∀ x y v, (∀ i, v ∈ (S i).walk.support → v ≠ (S i).first → x i = y i) →
      pin x v = pin y v)
    (α : V → PhasePoint) (test : Fin k → PhasePoint → X → Prop)
    (μ : Fin k → Measure X) [∀ i, IsFiniteMeasure (μ i)] (cost : Fin k → ℝ≥0∞) :
    let P (i : Fin k) (x : Fin k → X) :=
      (roughForestOfPins U hU root (pin x)).vertexPhase B h0 α (S i).first
    let E (i : Fin k) := {x | test i (P i x) (x i)}
    (∀ i, MeasurableSet (E i)) →
    (∀ i z, μ i {b | test i z b} ≤ cost i) →
    Measure.pi μ (⋂ i, E i) ≤ ∏ i, cost i := by
  intro P E hm hcost
  refine roughTree_measure_le_fiber_product μ cost _ (roughTree_fiber_order_of_independence
    μ cost E hm ?_ ?_)
  · intro i x y h
    have he : P i x = P i y := by
      apply rough_vertexPhase_ancestor_congr
      intro v hv
      apply hlocal
      intro j hj _
      by_contra hne
      have hlt : j < i := lt_of_not_ge (fun hj' => hne (h j hj'))
      exact horder j i hlt v hj _ (S i).walk.start_mem_support hv
    change test i (P i x) (x i) ↔ test i (P i y) (y i)
    rw [he, h i le_rfl]
  · classical
    intro i x
    have he (b : X) : P i (Function.update x i b) = P i x := by
      apply rough_vertexPhase_ancestor_congr
      intro v hv
      apply hlocal
      intro j hj hn
      by_cases hji : j ≠ i
      · exact Function.update_of_ne hji b x
      · have hji' : j = i := not_not.mp hji
        subst j
        obtain ⟨n, hn', hnlen⟩ := Walk.mem_support_iff_exists_getVert.mp hj
        have hnpos : 0 < n := by
          by_contra! h
          have hh : n = 0 := by omega
          exact hn (by simpa [hh] using hn'.symm)
        have hn4 : n ≤ 4 := (S i).length_eq ▸ hnlen
        have hd := (S i).walk_root_depth hn4
        rw [hn'] at hd
        have hh := U.dist_le ((treePath U hU root (S i).first).takeUntil v hv)
        have hh' := (treePath U hU root (S i).first).length_takeUntil_le_length hv
        rw [treePath_length] at hh'
        omega
    refine (measure_mono (fun z hz => ?_)).trans (hcost i (P i x))
    change test i (P i (Function.update x i z)) (Function.update x i z i) at hz
    rwa [he, Function.update_self] at hz

/-- Selected bad cuts, with one ordinary pair in each retained block,
are paid for successively in the actual upstream root coordinates. -/
theorem rough_ordered_bad_pins {k : ℕ} (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj]
    (root : V) {a b R : ℝ} (B : RoughSpatialField) (h0 : 0 ∈ Icc a b) (hR : 0 < R)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y,
      ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫)
    (S : Fin k → RoughOutwardFour U hU root)
    (horder : ∀ i j, i < j → ∀ x ∈ (S i).walk.support, ∀ y ∈ (S j).walk.support,
      x ∉ (treePath U hU root y).support)
    (pin : (Fin k → RoughPin × RoughPin) → V → RoughFrozenPin a b)
    (hlocal : ∀ x y v, (∀ i, v ∈ (S i).walk.support → v ≠ (S i).first → x i = y i) →
      pin x v = pin y v)
    (α : V → PhasePoint) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧
    ∀ (ν₁ ν₂ : Fin k → Measure RoughPin) [∀ i, IsFiniteMeasure (ν₁ i)]
      [∀ i, IsFiniteMeasure (ν₂ i)]
      (m₁ m₂ : Fin k → Measure R3) [∀ i, IsProbabilityMeasure (m₁ i)]
      [∀ i, IsProbabilityMeasure (m₂ i)] (A₁ A₂ : Fin k → ℝ≥0∞) {δ : ℝ}, 0 < δ → δ ≤ 1 →
    let τ := (volume : Measure ℝ).restrict (Icc a b)
    (∀ i, ν₁ i ≤ A₁ i • (τ.prod ((m₁ i).prod (roughPinVelocityLaw R)))) →
    (∀ i, ν₂ i ≤ A₂ i • (τ.prod ((m₂ i).prod (roughPinVelocityLaw R)))) →
    ∀ (C : Fin k → PhasePoint → RoughBadParameters → RoughActualCut B a b)
      (bad : Fin k → PhasePoint → Set ((ℝ × PhasePoint) × RoughBadParameters)),
      (∀ i z, MeasurableSet (bad i z)) →
      (∀ i z y p, (p,y) ∈ bad i z → (p.1 ∈ Icc a b ∧ ∃ x : R3, x ≠ 0 ∧
          ‖fderiv ℝ (fun v => ((C i z y).parent v p.1).1) p.2.1 x‖ ≤ δ * ‖x‖) ∨
          ‖p.2.1‖ ≤ δ ∨ ‖p.2.2‖ ≤ δ) →
      (∀ i z y u, ∀ t ∈ interior (Icc a 0),
        ContinuousAt (fun r => B.spatial r ((C i z y).parent u r).1) t) →
      (∀ i z y u, ∀ t ∈ interior (Icc 0 b),
        ContinuousAt (fun r => B.spatial r ((C i z y).parent u r).1) t) →
      let P (i : Fin k) (x : Fin k → RoughPin × RoughPin) :=
        (roughForestOfPins U hU root (pin x)).vertexPhase B h0 α (S i).first
      let E (i : Fin k) := {x | roughBadCutCoordinates (x i) ∈ bad i (P i x)}
      (∀ i, MeasurableSet (E i)) →
      Measure.pi (fun i => (ν₁ i).prod (ν₂ i)) (⋂ i, E i) ≤
        ∏ i, A₁ i * A₂ i * K * ENNReal.ofReal δ := by
  obtain ⟨K,hK,hpair⟩ := rough_actual_bad_pin_pair h0 hR hSym
  refine ⟨K,hK,?_⟩
  dsimp only
  intro ν₁ ν₂ _ _ m₁ m₂ _ _ A₁ A₂ δ hδ hδ1 h₁ h₂ C bad hm hs hl hr hmeas
  apply rough_ordered_upstream_fibers U hU root B h0 S horder pin hlocal α
    (fun i z p => roughBadCutCoordinates p ∈ bad i z) (fun i => (ν₁ i).prod (ν₂ i))
  · exact hmeas
  · exact fun i z => hpair (ν₁ i) (ν₂ i) (m₁ i) (m₂ i) hδ hδ1 (h₁ i) (h₂ i)
      (C i z) (bad i z) (hm i z) (hs i z) (hl i z) (hr i z)

end CoulombR3.Section2
