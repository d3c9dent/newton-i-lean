import CoulombR3.Section2.RoughGoodSequence

/-! Iterated restriction and change of variables on the selected
good-cut coordinates. -/

open Set MeasureTheory
open scoped ENNReal BigOperators RealInnerProductSpace

namespace CoulombR3.Section2
open CoulombR3.Section1

namespace RoughGoodCutData

variable {n : ℕ} {Rest : Type*} [MeasurableSpace Rest] {a b : ℝ}
variable (B : RoughSpatialField)
variable (D : Fin (n + 1) → RoughGoodCutData a b
  (RoughPinParameters × (Fin n → RoughCutCell) × Rest))

noncomputable def runLaw (R δ : ℝ) (Q : Set PhasePoint) :
    List (Fin (n + 1)) → Measure (RoughArrayState n Rest) → Measure (RoughArrayState n Rest)
  | [], μ => μ
  | i :: cuts, μ => runLaw R δ Q cuts
    (Measure.map (replace B D i) (μ.restrict (retained B D R δ Q i)))

noncomputable def pullback (R δ : ℝ) (Q : Set PhasePoint) :
    List (Fin (n + 1)) → Set (RoughArrayState n Rest) → Set (RoughArrayState n Rest)
  | [], E => E
  | i :: cuts, E => (replace B D i) ⁻¹' (pullback R δ Q cuts E) ∩ retained B D R δ Q i

theorem pullback_measurable (h0 : 0 ∈ Icc a b) (R δ : ℝ) {Q : Set PhasePoint}
    (hQ : MeasurableSet Q) (cuts : List (Fin (n + 1))) {E : Set (RoughArrayState n Rest)}
    (hE : MeasurableSet E) : MeasurableSet (pullback B D R δ Q cuts E) := by
  induction cuts with
  | nil => exact hE
  | cons i cuts ih =>
    exact ((measurable_replace B D h0 i) ih).inter (measurableSet_retained B D h0 R δ hQ i)

theorem runLaw_apply (h0 : 0 ∈ Icc a b) (R δ : ℝ) {Q : Set PhasePoint}
    (hQ : MeasurableSet Q) (cuts : List (Fin (n + 1))) {E : Set (RoughArrayState n Rest)}
    (hE : MeasurableSet E) (law : Measure (RoughArrayState n Rest)) :
    runLaw B D R δ Q cuts law E = law (pullback B D R δ Q cuts E) := by
  induction cuts generalizing law with
  | nil => rfl
  | cons i cuts ih =>
    rw [runLaw, ih, pullback,
      Measure.map_apply (measurable_replace B D h0 i) (pullback_measurable B D h0 R δ hQ cuts hE),
      Measure.restrict_apply ((measurable_replace B D h0 i) (pullback_measurable B D h0 R δ hQ cuts hE))]

/-- Membership of the recursively pulled-back good restrictions and
a terminal test. -/
theorem mem_pullback_iff (R δ : ℝ) (Q : Set PhasePoint) (cuts : List (Fin (n + 1)))
    (E : Set (RoughArrayState n Rest)) (s : RoughArrayState n Rest) :
    s ∈ pullback B D R δ Q cuts E ↔
      s ∈ pullback B D R δ Q cuts univ ∧
      cuts.foldl (fun p i => replace B D i p) s ∈ E := by
  induction cuts generalizing s with
  | nil => simp [pullback]
  | cons i l ih =>
    change (replace B D i s ∈ pullback B D R δ Q l E ∧ s ∈ retained B D R δ Q i) ↔
      (replace B D i s ∈ pullback B D R δ Q l univ ∧ s ∈ retained B D R δ Q i) ∧ _
    rw [ih]
    exact ⟨fun ⟨⟨h₁,h₂⟩,h₃⟩ => ⟨⟨h₁,h₃⟩,h₂⟩,
      fun ⟨⟨h₁,h₂⟩,h₃⟩ => ⟨⟨h₁,h₃⟩,h₂⟩⟩

/-- The retained restrictions can also be checked at the successive
prefix states of the actual list, without reference to its terminal
event. -/
theorem mem_good_prefixes (R δ : ℝ) (Q : Set PhasePoint) (cuts : List (Fin (n + 1)))
    (s : RoughArrayState n Rest) :
    s ∈ pullback B D R δ Q cuts univ ↔
      ∀ j (hj : j < cuts.length),
        (cuts.take j).foldl (fun p i => replace B D i p) s ∈ retained B D R δ Q cuts[j] := by
  induction cuts generalizing s with
  | nil => simp [pullback]
  | cons i cuts ih =>
    constructor
    · intro h j hj
      cases j with
      | zero => exact h.2
      | succ j =>
        exact (ih (replace B D i s)).mp h.1 j (by simpa using hj)
    · intro h
      refine ⟨(ih (replace B D i s)).mpr ?_, h 0 (by simp)⟩
      intro j hj
      exact h (j + 1) (by simpa using hj)

noncomputable def phaseWeight (R δ A : ℝ) : ℝ≥0∞ :=
  let G := Real.exp (max 1 B.lip * (b - a))
  let L := B.remainder * (b - a) * Real.exp (3 * max 1 B.lip * (b - a)) * (G ^ 2 + G)
  ENNReal.ofReal ((12 * R * (1 + L) + 1) ^ 3 * A * (δ ^ 8)⁻¹)

noncomputable def reference (R δ : ℝ) (A : Fin (n + 1) → ℝ) (Q : Set PhasePoint)
    (velocity : Fin (n + 1) → Measure PhasePoint) (tags : Fin (n + 1) → Measure RoughPinParameters)
    (processed : Finset (Fin (n + 1))) (i : Fin (n + 1)) : Measure RoughCutCell :=
  ((if i ∈ processed then phaseWeight B (a := a) (b := b) R δ (A i) • volume.restrict Q
    else velocity i)).prod (tags i)

/-- At each step the reference factor at a new cut is still its
initial velocity factor. After replacement only that factor becomes
phase volume. The other pins never leave their reference laws. -/
theorem runLaw_domination (h0 : 0 ∈ Icc a b)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (A : Fin (n + 1) → ℝ) (hA : ∀ i, 0 ≤ A i)
    {Q : Set PhasePoint} (hQ : MeasurableSet Q) (hQfin : (volume : Measure PhasePoint) Q < ⊤)
    (velocity : Fin (n + 1) → Measure PhasePoint) (tags : Fin (n + 1) → Measure RoughPinParameters)
    [∀ i, SigmaFinite (velocity i)] [∀ i, SigmaFinite (tags i)]
    (hvel : ∀ i, velocity i ≤ volume.withDensity
      (fun x => ENNReal.ofReal (A i * ‖x.1‖⁻¹ * ‖x.2‖⁻¹)))
    (ν : Measure Rest) [SigmaFinite ν]
    (cuts : List (Fin (n + 1))) (hn : cuts.Nodup)
    (processed : Finset (Fin (n + 1))) (hd : Disjoint cuts.toFinset processed)
    (law : Measure (RoughArrayState n Rest))
    (hlaw : law ≤ (Measure.pi (reference B (a := a) (b := b) R δ A Q velocity tags processed)).prod ν) :
    runLaw B D R δ Q cuts law ≤
      (Measure.pi (reference B (a := a) (b := b) R δ A Q velocity tags (cuts.toFinset ∪ processed))).prod ν := by
  let : IsFiniteMeasure ((volume : Measure PhasePoint).restrict Q) :=
    ⟨by simpa using hQfin⟩
  have hfin (s : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
      SigmaFinite (reference B (a := a) (b := b) R δ A Q velocity tags s i) := by
    have : IsFiniteMeasure (phaseWeight B (a := a) (b := b) R δ (A i) •
        ((volume : Measure PhasePoint).restrict Q)) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    by_cases h : i ∈ s
    · rw [reference, if_pos h]; infer_instance
    · rw [reference, if_neg h]; infer_instance
  induction cuts generalizing processed law with
  | nil => simpa only [runLaw, List.toFinset_nil, Finset.empty_union] using hlaw
  | cons i cuts ih =>
    let ref := reference B (a := a) (b := b) R δ A Q velocity tags processed
    letI : ∀ j, SigmaFinite (ref j) := hfin processed
    have hi : i ∉ processed := fun hp => Finset.disjoint_left.mp hd (by simp) hp
    have hre : ref i ≤ (velocity i).prod (tags i) := by
      simp [ref, reference, hi]
    have hstep := replace_domination B D h0 hSym ref i (velocity i) (tags i) hre
      hR (hA i) hδ hδ1 (hvel i) hQ hQfin ν law hlaw
    have hupdate : Function.update ref i
        ((phaseWeight B (a := a) (b := b) R δ (A i) • volume.restrict Q).prod (tags i)) =
        reference B (a := a) (b := b) R δ A Q velocity tags (insert i processed) := by
      funext j
      by_cases e : j = i
      · subst j
        simp [reference]
      · simp [ref, reference, Function.update_of_ne e, e]
    change _ ≤ (Measure.pi (Function.update ref i
        ((phaseWeight B (a := a) (b := b) R δ (A i) • volume.restrict Q).prod (tags i)))).prod ν at hstep
    rw [hupdate] at hstep
    have hdt : Disjoint cuts.toFinset (insert i processed) := by
      refine Finset.disjoint_left.mpr fun j hj hj' => ?_
      rcases Finset.mem_insert.mp hj' with rfl | hj'
      · exact (List.nodup_cons.mp hn).1 (List.mem_toFinset.mp hj)
      · exact Finset.disjoint_left.mp hd (by simp [hj]) hj'
    have hf : (i :: cuts).toFinset ∪ processed = cuts.toFinset ∪ insert i processed := by
      ext j; simp [or_left_comm]
    rw [runLaw, hf]
    exact ih (List.nodup_cons.mp hn).2 _ hdt _ hstep

end RoughGoodCutData
end CoulombR3.Section2
