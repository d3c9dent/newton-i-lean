import CoulombR3.Section2.RoughFinalEndpoints

/-! Combined good-cut volume bound from the original pin array through
the actual root-coordinate reference product. -/

open Set MeasureTheory
open scoped ENNReal BigOperators RealInnerProductSpace

namespace CoulombR3.Section2
open CoulombR3.Section1
open RoughGoodCutData

set_option maxHeartbeats 2800000 in
/-- The good-cut argument on an ordered family of selected pairs.
The pullback condition is the geometric identification of the original
trajectory event with the retained final endpoint event. -/
theorem rough_good_branch_from_pins
    {V Rest : Type*} [Fintype V] [DecidableEq V] [Fintype Rest] {n k : ℕ} {Extra : Type*} [Fintype Extra]
    (e : ((Fin (n + 1) ⊕ Fin (n + 1)) ⊕ Rest) ≃ V)
    (r : Fin k ⊕ Extra ≃ Fin (n + 1))
    {a b R δ T η C W : ℝ} (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (hSym : ∀ t ∈ Icc a b, ∀ z x y, ⟪B.spatial t z x, y⟫ = ⟪x, B.spatial t z y⟫)
    (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hTb : T ≤ b) (hT : 0 ≤ T) (hη : 0 < η) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (ν : V → Measure RoughPin) [∀ v, IsFiniteMeasure (ν v)]
    (m₁ m₂ : Fin (n + 1) → Measure R3) [∀ i, IsProbabilityMeasure (m₁ i)]
    [∀ i, IsProbabilityMeasure (m₂ i)]
    (A₁ A₂ : Fin (n + 1) → ℝ) (hA₁ : ∀ i, 0 ≤ A₁ i) (hA₂ : ∀ i, 0 ≤ A₂ i)
    (hν₁ : ∀ i, ν (e (.inl (.inl i))) ≤ ENNReal.ofReal (A₁ i) •
      (((volume : Measure ℝ).restrict (Icc a b)).prod ((m₁ i).prod (roughPinVelocityLaw R))))
    (hν₂ : ∀ i, ν (e (.inl (.inr i))) ≤ ENNReal.ofReal (A₂ i) •
      (((volume : Measure ℝ).restrict (Icc a b)).prod ((m₂ i).prod (roughPinVelocityLaw R))))
    (D : Fin (n + 1) → RoughGoodCutData a b
      (RoughPinParameters × (Fin n → RoughCutCell) × (Rest → RoughPin)))
    (cuts : List (Fin (n + 1))) (hn : cuts.Nodup) (hall : cuts.toFinset = Finset.univ)
    {Q : Set PhasePoint} (hQ : MeasurableSet Q) (hQfin : (volume : Measure PhasePoint) Q < ⊤)
    (tree : (Extra → PhasePoint) × (Fin (n + 1) → RoughPinParameters) × (Rest → RoughPin) →
      RoughRootedForest V a b)
    (centre opp : Fin k → V)
    (hroot : ∀ y, Function.Injective ((tree y).root ∘ centre))
    (hopp : ∀ y i j, (tree y).root (centre i) ≠ (tree y).root (opp j))
    (fixed : (Extra → PhasePoint) × (Fin (n + 1) → RoughPinParameters) × (Rest → RoughPin) →
      V → PhasePoint)
    (gc gw : Fin k → ℝ → R3)
    (hc : ∀ i, IntegrableOn (gc i) (Icc a b)) (hw : ∀ i, IntegrableOn (gw i) (Icc a b))
    {E : Set ((Fin k → PhasePoint) × (Extra → PhasePoint) × (Fin (n + 1) → RoughPinParameters) ×
      (Rest → RoughPin))} (hE : MeasurableSet E)
    (hHit : ∀ q y, (q,y) ∈ E → let F := tree y
      let α := Function.extend (F.root ∘ centre) q (fixed y)
      ∀ i,
        (∀ t ∈ Icc 0 T, ‖(F.vertexAt B h0 (hc i) α (centre i) t).2‖ ≤ C) ∧
        (∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
          ‖(F.vertexAt B h0 (hc i) α (centre i) u).1 -
            (F.vertexAt B h0 (hc i) α (centre i) t).1‖ ≤ W * |u - t|) ∧
        (∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
          ‖(F.vertexAt B h0 (hw i) α (opp i) u).1 -
            (F.vertexAt B h0 (hw i) α (opp i) t).1‖ ≤ W * |u - t|) ∧
        ∃ t ∈ Icc 0 T, ‖(F.vertexAt B h0 (hc i) α (centre i) t).1 -
          (F.vertexAt B h0 (hw i) α (opp i) t).1‖ ≤ η)
    {original : Set (V → RoughPin)}
    (hkeep : original ⊆ roughReadPinPairs e ⁻¹' pullback B D R δ Q cuts (roughReadFinal r ⁻¹' E)) :
    let w (i : Fin (n + 1)) := phaseWeight B (a := a) (b := b) R δ (A₁ i * A₂ i)
    let K := ENNReal.ofReal ((T + η) * (1 + 2 * W) ^ 3 * C ^ 3 * unitBallVolumeR3 ^ 2 * η ^ 2)
    let timeMass := ENNReal.ofReal (b - a)
    Measure.pi ν original ≤
      (∏ i : Fin k, w (r (.inl i)) * K) *
        ((∏ j : Extra, w (r (.inr j)) * (volume : Measure PhasePoint) Q) *
          (∏ _i : Fin (n + 1), timeMass ^ 2) * ∏ v : Rest, ν (e (.inr v)) univ) := by
  let w (i : Fin (n + 1)) := phaseWeight B (a := a) (b := b) R δ (A₁ i * A₂ i)
  let K := ENNReal.ofReal ((T + η) * (1 + 2 * W) ^ 3 * C ^ 3 * unitBallVolumeR3 ^ 2 * η ^ 2)
  let τ := (volume : Measure ℝ).restrict (Icc a b)
  let v := roughPinVelocityLaw R
  let velocity (i : Fin (n + 1)) := ENNReal.ofReal (A₁ i * A₂ i) • (v.prod v)
  let tags (i : Fin (n + 1)) := (τ.prod (m₁ i)).prod (τ.prod (m₂ i))
  let rootLaw (i : Fin (n + 1)) := w i • (volume : Measure PhasePoint).restrict Q
  let νrest := Measure.pi fun (j : Rest) => ν (e (.inr j))
  let law := Measure.map (roughReadPinPairs e) (Measure.pi ν)
  let final := runLaw B D R δ Q cuts law
  let : IsFiniteMeasure v := ⟨(roughPinVelocityLaw_total hR).trans_lt ENNReal.ofReal_lt_top⟩
  let : ∀ i, IsFiniteMeasure (velocity i) :=
    fun i => Measure.smul_finite _ ENNReal.ofReal_ne_top
  let : ∀ i, SigmaFinite (tags i) := fun i => by dsimp only [tags, τ]; infer_instance
  let : IsFiniteMeasure ((volume : Measure PhasePoint).restrict Q) := ⟨by simpa using hQfin⟩
  let : ∀ i, IsFiniteMeasure (rootLaw i) := fun i => Measure.smul_finite _ ENNReal.ofReal_ne_top
  let A (i : Fin (n + 1)) := A₁ i * A₂ i
  have hinit : law ≤ (Measure.pi (reference B (a := a) (b := b) R δ A Q velocity tags ∅)).prod νrest := by
    have h0ref : reference B (a := a) (b := b) R δ A Q velocity tags ∅ =
        fun i => (velocity i).prod (tags i) := by
      funext i
      simp only [reference, Finset.notMem_empty, ite_false]
    rw [h0ref]
    exact roughReadPinPairs_domination e ν m₁ m₂ hR A₁ A₂ hA₁ hν₁ hν₂
  have hdom := runLaw_domination B D h0 hSym hR.le hδ hδ1 A
    (fun i => mul_nonneg (hA₁ i) (hA₂ i)) hQ hQfin velocity tags
    (fun i => roughCut_velocity_domination (mul_nonneg (hA₁ i) (hA₂ i))) νrest cuts hn ∅ (by simp)
    law hinit
  have hdom' : final ≤ (Measure.pi fun i => (rootLaw i).prod (tags i)).prod νrest := by
    have he : reference B (a := a) (b := b) R δ A Q velocity tags (cuts.toFinset ∪ ∅) =
        fun i => (rootLaw i).prod (tags i) := by
      funext i
      simp only [reference, hall, Finset.union_empty, Finset.mem_univ, ite_true]
      rfl
    rw [he] at hdom
    exact hdom
  have hrootLaw (i : Fin k) : rootLaw (r (.inl i)) ≤ w (r (.inl i)) • volume := by
    apply Measure.le_iff'.mpr
    intro t
    simp only [rootLaw, Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' le_rfl (Measure.le_iff'.mp Measure.restrict_le_self t)
  have hlocal := rough_retained_endpoints_fiber B h0 hSym hTb hT hη hC hW tree centre opp
    hroot hopp fixed gc gw hc hw _ _ hrootLaw hHit
  have hm := rough_final_conditioned r rootLaw tags νrest final hdom' hE hlocal
  have hf := (roughReadPinPairs_preserves e ν).measurable
  have href : MeasurableSet (roughReadFinal r ⁻¹' E) :=
    (roughReadFinal_preserves r rootLaw tags νrest).measurable hE
  refine (measure_mono hkeep).trans ?_
  rw [← Measure.map_apply hf (pullback_measurable B D h0 R δ hQ cuts href),
    ← runLaw_apply B D h0 R δ hQ cuts href]
  have ht (i : Fin (n + 1)) : tags i univ = ENNReal.ofReal (b - a) ^ 2 := by
    have h (m : Measure R3) [IsProbabilityMeasure m] : (τ.prod m) univ = ENNReal.ofReal (b - a) := by
      rw [← univ_prod_univ, Measure.prod_prod, (show m univ = 1 from measure_univ), mul_one]
      simp [τ, Real.volume_Icc]
    change ((τ.prod (m₁ i)).prod (τ.prod (m₂ i))) univ = _
    rw [← univ_prod_univ, Measure.prod_prod, h, h, pow_two]
  exact hm.trans_eq (by
    simp only [rootLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ht, νrest, Measure.pi_univ, K]
    rfl)

end CoulombR3.Section2
