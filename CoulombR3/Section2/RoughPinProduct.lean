import CoulombR3.Section2.RoughPinDisintegration
import CoulombR3.Section2.RoughBadTime

/-! Extracting the coordinates of two actual ordinary pins from their
full product, and applying the conditional reference law. -/

open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- Each pin pair in the schedule can be factored from the original
finite pin product, with the remaining coordinates in their original
law and no additional independence hypothesis. -/
theorem roughPin_extract_pair {n : ℕ} (ν : Fin (n + 2) → Measure RoughPin)
    [∀ i, IsFiniteMeasure (ν i)] (i : Fin (n + 2)) (j : Fin (n + 1)) :
    MeasurePreserving
      (fun p : Fin (n + 2) → RoughPin =>
        ((p i, p (i.succAbove j)), fun k : Fin n => p (i.succAbove (j.succAbove k))))
      (Measure.pi ν)
      (((ν i).prod (ν (i.succAbove j))).prod (Measure.pi fun k => ν (i.succAbove (j.succAbove k)))) := by
  let ξ (j : Fin (n + 1)) := ν (i.succAbove j)
  have h₁ := measurePreserving_piFinSuccAbove ν i
  have h₂ := measurePreserving_piFinSuccAbove ξ j
  have h₃ := (MeasurePreserving.id (ν i)).prod h₂
  have h₄ := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc (ν i) (ν (i.succAbove j))
      (Measure.pi fun k : Fin n => ν (i.succAbove (j.succAbove k))))
  exact h₄.comp (h₃.comp h₁)

/-- Local upper bounds in the reordered coordinates feed directly into
the full pin product with all other pin coordinates still present. -/
theorem roughPin_extract_pair_fiber {n : ℕ} (ν : Fin (n + 2) → Measure RoughPin)
    [∀ i, IsFiniteMeasure (ν i)] (i : Fin (n + 2)) (j : Fin (n + 1))
    {E : Set (Fin (n + 2) → RoughPin)}
    {S : Set ((RoughPin × RoughPin) × (Fin n → RoughPin))} (hS : MeasurableSet S)
    (hE : ∀ p ∈ E,
      ((p i, p (i.succAbove j)), fun k : Fin n => p (i.succAbove (j.succAbove k))) ∈ S)
    {cost : ℝ≥0∞} (hcost : ∀ q, ((ν i).prod (ν (i.succAbove j))) {x | (x,q) ∈ S} ≤ cost) :
    Measure.pi ν E ≤ cost * ∏ k : Fin n, ν (i.succAbove (j.succAbove k)) univ := by
  have h := roughPin_extract_pair ν i j
  have hsub : E ⊆ (fun p : Fin (n + 2) → RoughPin =>
    ((p i, p (i.succAbove j)), fun k : Fin n => p (i.succAbove (j.succAbove k)))) ⁻¹' S :=
    fun p hp => hE p hp
  refine (measure_mono (μ := Measure.pi ν) hsub).trans ?_
  rw [← Measure.map_apply h.measurable hS, h.map_eq, Measure.prod_apply_symm hS]
  refine (lintegral_mono (fun q => hcost q)).trans_eq ?_
  rw [lintegral_const, Measure.pi_univ]

/-- Local bad-cut bounds integrate over frozen first times, offsets, and
upstream phases. The measurability of the bad event is required on the
joint parameter space. -/
theorem rough_actual_bad_cut_parameters {Y : Type*} [MeasurableSpace Y]
    {B : RoughSpatialField} {a b R : ℝ}
    (h0 : 0 ∈ Icc a b) (hR : 0 < R)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ (C : Y → RoughActualCut B a b) {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ (μ : Measure Y) [SFinite μ] (bad : Set ((ℝ × PhasePoint) × Y)),
      MeasurableSet bad →
      (∀ y p, (p,y) ∈ bad → (p.1 ∈ Icc a b ∧ ∃ x : R3, x ≠ 0 ∧
          ‖fderiv ℝ (fun v => ((C y).parent v p.1).1) p.2.1 x‖ ≤ δ * ‖x‖) ∨
          ‖p.2.1‖ ≤ δ ∨ ‖p.2.2‖ ≤ δ) →
      (∀ y u, ∀ t ∈ interior (Icc a 0),
        ContinuousAt (fun r => B.spatial r ((C y).parent u r).1) t) →
      (∀ y u, ∀ t ∈ interior (Icc 0 b),
        ContinuousAt (fun r => B.spatial r ((C y).parent u r).1) t) →
      ((((volume : Measure ℝ).restrict (Icc a b)).prod
        ((roughPinVelocityLaw R).prod (roughPinVelocityLaw R))).prod μ) bad ≤
        K * ENNReal.ofReal δ * μ univ := by
  obtain ⟨K,hK,huse⟩ := rough_actual_bad_cut_reference h0 hR hSym
  let : IsFiniteMeasure (roughPinVelocityLaw R) :=
    ⟨(roughPinVelocityLaw_total hR).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨K,hK,?_⟩
  intro C δ hδ hδ1 μ _ bad hb hsub hl hr
  rw [Measure.prod_apply_symm hb, ← lintegral_const]
  exact lintegral_mono (fun y => (measure_mono (fun p hp => hsub y p hp)).trans
    (huse (C y) hδ hδ1 (hl y) (hr y)))

abbrev RoughBadParameters := (ℝ × R3) × R3

/-- Freeze every cut parameter except the second time and the two
ordinary velocities. -/
def roughBadCutCoordinates (p : RoughPin × RoughPin) :
    (ℝ × PhasePoint) × RoughBadParameters :=
  ((p.2.1, (p.1.2.2,p.2.2.2)), ((p.1.1,p.1.2.1),p.2.2.1))

theorem roughBadCutCoordinates_reference
    (τ₁ τ₂ : Measure ℝ) (v₁ v₂ : Measure R3) (m₁ m₂ : Measure R3)
    [SFinite τ₁] [SFinite τ₂] [SFinite v₁] [SFinite v₂] [SFinite m₁] [SFinite m₂] :
    MeasurePreserving roughBadCutCoordinates
      ((τ₁.prod (m₁.prod v₁)).prod (τ₂.prod (m₂.prod v₂)))
      ((τ₂.prod (v₁.prod v₂)).prod ((τ₁.prod m₁).prod m₂)) := by
  let A := τ₁.prod m₁
  let X := v₁.prod v₂
  have h₁ := roughCutCoordinates_reference_times τ₁ τ₂ v₁ v₂ m₁ m₂
  have h₂ := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc A τ₂ m₂)
  have h₃ := (Measure.measurePreserving_swap (μ := A) (ν := τ₂)).prod (MeasurePreserving.id m₂)
  have h₄ := measurePreserving_prodAssoc τ₂ A m₂
  have h₅ := (MeasurePreserving.id X).prod (h₄.comp (h₃.comp h₂))
  have h₆ := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc X τ₂ (A.prod m₂))
  have h₇ := (Measure.measurePreserving_swap (μ := X) (ν := τ₂)).prod (MeasurePreserving.id (A.prod m₂))
  exact h₇.comp (h₆.comp (h₅.comp h₁))

/-- The conditional bad-cut bound applied to the original pair of
pin laws. Their time supports allow the frozen first time to be
integrated at a finite cost. -/
theorem rough_actual_bad_pin_pair {B : RoughSpatialField} {a b R : ℝ}
    (h0 : 0 ∈ Icc a b) (hR : 0 < R)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ (ν₁ ν₂ : Measure RoughPin) (m₁ m₂ : Measure R3)
    [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    {A₁ A₂ : ℝ≥0∞} {δ : ℝ}, 0 < δ → δ ≤ 1 →
    let τ := (volume : Measure ℝ).restrict (Icc a b)
    (ν₁ ≤ A₁ • (τ.prod (m₁.prod (roughPinVelocityLaw R)))) →
    (ν₂ ≤ A₂ • (τ.prod (m₂.prod (roughPinVelocityLaw R)))) →
    ∀ (C : RoughBadParameters → RoughActualCut B a b)
      (bad : Set ((ℝ × PhasePoint) × RoughBadParameters)), MeasurableSet bad →
      (∀ y p, (p,y) ∈ bad → (p.1 ∈ Icc a b ∧ ∃ x : R3, x ≠ 0 ∧
          ‖fderiv ℝ (fun v => ((C y).parent v p.1).1) p.2.1 x‖ ≤ δ * ‖x‖) ∨
          ‖p.2.1‖ ≤ δ ∨ ‖p.2.2‖ ≤ δ) →
      (∀ y u, ∀ t ∈ interior (Icc a 0),
        ContinuousAt (fun r => B.spatial r ((C y).parent u r).1) t) →
      (∀ y u, ∀ t ∈ interior (Icc 0 b),
        ContinuousAt (fun r => B.spatial r ((C y).parent u r).1) t) →
      (ν₁.prod ν₂) (roughBadCutCoordinates ⁻¹' bad) ≤ A₁ * A₂ * K * ENNReal.ofReal δ := by
  obtain ⟨K,hK,huse⟩ := rough_actual_bad_cut_parameters (Y := RoughBadParameters) h0 hR hSym
  let τ := (volume : Measure ℝ).restrict (Icc a b)
  let vel := roughPinVelocityLaw R
  let : IsFiniteMeasure vel := ⟨(roughPinVelocityLaw_total hR).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨K * ENNReal.ofReal (b - a), ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top, ?_⟩
  dsimp only

  intro ν₁ ν₂ m₁ m₂ _ _ A₁ A₂ δ hδ hδ1 h₁ h₂ C bad hb hsub hl hr
  have h := roughBadCutCoordinates_reference τ τ vel vel m₁ m₂
  have hm := Measure.prod_mono h₁ h₂
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] at hm
  have hlaw := Measure.le_iff'.mp (Measure.map_mono hm h.measurable) bad
  rw [Measure.map_apply h.measurable hb, Measure.map_smul _ h.measurable.aemeasurable,
    h.map_eq, Measure.smul_apply, smul_eq_mul] at hlaw
  have hf := huse C hδ hδ1 ((τ.prod m₁).prod m₂) bad hb hsub hl hr
  have htotal : ((τ.prod m₁).prod m₂) univ = ENNReal.ofReal (b - a) := by
    have h₁ : (τ.prod m₁) univ = τ univ := by
      rw [← univ_prod_univ, Measure.prod_prod, (show m₁ univ = 1 from measure_univ), mul_one]
    rw [← univ_prod_univ, Measure.prod_prod, h₁, (show m₂ univ = 1 from measure_univ), mul_one]
    simp [τ, Real.volume_Icc]
  rw [htotal] at hf
  exact hlaw.trans ((mul_le_mul' le_rfl hf).trans_eq (by ac_rfl))

end CoulombR3.Section2
