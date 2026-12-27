import CoulombR3.Section2.RoughShortTerminal

open Set SimpleGraph MeasureTheory
open CoulombR3.Section1
open scoped ENNReal BigOperators

namespace CoulombR3.Section2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A one-pin bound uniform over the other pins multiplies by exactly
their original masses. -/
theorem roughPi_update_fiber (ν : V → Measure RoughPin) [∀ v, IsFiniteMeasure (ν v)]
    (v : V) (K : ℝ≥0∞) {E : Set (V → RoughPin)} (hE : MeasurableSet E)
    (hK : ∀ base, ν v {p | Function.update base v p ∈ E} ≤ K) :
    Measure.pi ν E ≤ K * ∏ w ∈ Finset.univ.erase v, ν w univ := by
  let free (w : V) : Prop := w = v
  let : DecidablePred free := fun w => inferInstanceAs (Decidable (w = v))
  let : Fintype (Subtype free) := Subtype.fintype free
  let d : Subtype free := ⟨v,rfl⟩
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => RoughPin) free
  rw [roughPi_apply_sections ν free hE]
  calc
    _ ≤ ∫⁻ _fixed : ({w // ¬ free w} → RoughPin), K ∂(Measure.pi fun w : {w // ¬ free w} => ν w) := by
      apply lintegral_mono
      intro fixed
      let base := e.symm ((fun _ => (0,0,0)),fixed)
      let S := {p | Function.update base v p ∈ E}
      have hS : MeasurableSet S := by
        apply MeasurableSet.preimage hE
        apply Measurable.of_eval
        intro w
        by_cases h : w = v
        · subst w
          simp only [Function.update_self]
          exact measurable_id
        · simpa only [Function.update_of_ne h] using
            (measurable_const : Measurable fun _ : RoughPin => base w)
      have hsec : roughPinSection free fixed E = Function.eval d ⁻¹' S := by
        ext p
        have hh : e.symm (p,fixed) = Function.update base v (p d) := by
          funext w
          by_cases h : w = v
          · subst w
            rw [Function.update_self]
            exact congrArg (fun pair : (Subtype free → RoughPin) × ({w // ¬ free w} → RoughPin) =>
              pair.1 d) (e.apply_symm_apply (p,fixed))
          · rw [Function.update_of_ne h]
            exact (congrArg (fun pair : (Subtype free → RoughPin) × ({w // ¬ free w} → RoughPin) =>
              pair.2 ⟨w,h⟩) (e.apply_symm_apply (p,fixed))).trans
                (congrArg (fun pair : (Subtype free → RoughPin) × ({w // ¬ free w} → RoughPin) =>
                  pair.2 ⟨w,h⟩) (e.apply_symm_apply ((fun _ => (0,0,0)),fixed))).symm
        change e.symm (p,fixed) ∈ E ↔ Function.update base v (p d) ∈ E
        rw [hh]
      dsimp only
      rw [hsec,← Measure.map_apply (measurable_pi_apply d) hS,Measure.pi_map_eval]
      have hempty : (Finset.univ : Finset (Subtype free)).erase d = ∅ := by
        ext w
        have hh : w = d := Subtype.ext w.property
        subst w
        simp
      rw [hempty,Finset.prod_empty,one_smul]
      exact hK base
    _ = _ := by
      rw [lintegral_const,Measure.pi_univ]
      exact congrArg (K * ·) (Finset.prod_subtype (Finset.univ.erase v)
        (p := fun w : V => ¬ free w) (by intro w; simp [free]) (fun w => ν w univ)).symm

set_option maxHeartbeats 1300000 in
/-- Integrate a terminal ordinary active-pin test in the original
tree product. Only the chosen edge is charged the small hit factor. -/
theorem rough_terminal_original_product_bound
    (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    {B : RoughSpatialField} {Tbar T : ℝ} (H : RoughShortField B Tbar T)
    (g : RoughVertexForces V (-Tbar) T) (h0 : 0 ∈ Icc (-Tbar) T)
    (α : V → PhasePoint) {v w : V} (hv : 0 < U.dist root v)
    (hopp : v ∉ (treePath U hU root w).support)
    {R η D W : ℝ} (hR : 0 < R) (hη : 0 < η) (hηD : η ≤ D) (hW : 0 ≤ W)
    (ν : V → Measure RoughPin) [∀ j, IsFiniteMeasure (ν j)]
    (μ : Measure R3) [IsProbabilityMeasure μ] {A : ℝ≥0∞}
    (hν : ν v ≤ A • (((volume : Measure ℝ).restrict (Icc (-Tbar) T)).prod
      (μ.prod (roughPinVelocityLaw R)))) {E : Set (V → RoughPin)} (hE : MeasurableSet E)
    (hspeed : ∀ pin ∈ E, ∀ t ∈ Icc (-Tbar) T,
      let F := roughArrayForest U hU root g h0 ∅ pin
      ‖(F.vertexAt B h0 (g.integrable v) α v t).2‖ ≤ W ∧
      ‖(F.vertexAt B h0 (g.integrable w) α w t).2‖ ≤ W)
    (hhit : ∀ pin ∈ E,
      let F := roughArrayForest U hU root g h0 ∅ pin
      ∃ t ∈ Icc 0 T, D ≤ |t - (pin v).1| ∧
        ‖(F.vertexAt B h0 (g.integrable v) α v t).1 -
          (F.vertexAt B h0 (g.integrable w) α w t).1‖ ≤ η) :
    Measure.pi ν E ≤
      (A * ENNReal.ofReal (T+Tbar) *
        ENNReal.ofReal (8 * (257 * unitBallVolumeR3) * ((2+2*W)/(14/15))^2 * (η/D))) *
      ∏ j ∈ Finset.univ.erase v, ν j univ := by
  apply roughPi_update_fiber ν v _ hE
  intro base
  have hmap : Measurable (fun p : RoughPin => Function.update base v p) := by
    apply Measurable.of_eval
    intro w
    by_cases hv : w = v
    · subst w
      simp only [Function.update_self]
      exact measurable_id
    · simpa only [Function.update_of_ne hv] using
        (measurable_const : Measurable fun _ : RoughPin => base w)
  exact rough_terminal_original_pin_bound U hU root H g h0 α base hv hopp hR hη hηD hW
    (ν v) μ hν (hmap hE)
    (fun p hp => hspeed _ hp)
    (fun p hp => by simpa only [Function.update_self] using hhit _ hp)

end CoulombR3.Section2
