import CoulombR3.Section2.RoughSymplectic
import CoulombR3.Section2.RoughDetachedVolume

/-! Transport from an independent root phase along a frozen path. -/

open Set MeasureTheory
open scoped ENNReal BigOperators RealInnerProductSpace

namespace CoulombR3.Section2
open CoulombR3.Section1

structure RoughFrozenPin (a b : ℝ) where
  time : ℝ
  time_mem : time ∈ Icc a b
  offset : PhasePoint
  parentForce : ℝ → R3
  childForce : ℝ → R3
  parentForce_int : IntegrableOn parentForce (Icc a b)
  childForce_int : IntegrableOn childForce (Icc a b)

namespace RoughFrozenPin

variable {a b : ℝ} (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)

noncomputable def transport (e : RoughFrozenPin a b) (z : PhasePoint) : PhasePoint :=
  (B.flow e.time_mem e.childForce_int).atPhase
    ((B.flow h0 e.parentForce_int).atPhase z e.time + e.offset) 0

theorem transport_preserves (e : RoughFrozenPin a b)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫) :
    MeasurePreserving (e.transport B h0) volume volume := by
  letI : (volume : Measure PhasePoint).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  exact (B.flow_measurePreserving e.time_mem h0 e.childForce_int hSym).comp
    ((measurePreserving_add_right volume e.offset).comp
      (B.flow_measurePreserving h0 e.time_mem e.parentForce_int hSym))

noncomputable def traverse (path : List (RoughFrozenPin a b)) : PhasePoint → PhasePoint :=
  match path with
  | [] => id
  | e :: tail => traverse tail ∘ e.transport B h0

theorem traverse_preserves (path : List (RoughFrozenPin a b))
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫) :
    MeasurePreserving (traverse B h0 path) volume volume := by
  induction path with
  | nil => exact MeasurePreserving.id volume
  | cons e _ ih => exact ih.comp (e.transport_preserves B h0 hSym)

end RoughFrozenPin

structure RoughFrozenEndpoint (a b : ℝ) where
  path : List (RoughFrozenPin a b)
  force : ℝ → R3
  force_int : IntegrableOn force (Icc a b)

namespace RoughFrozenEndpoint

variable {a b : ℝ} (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)

noncomputable def phase (e : RoughFrozenEndpoint a b) (t : ℝ) (z : PhasePoint) : PhasePoint :=
  (B.flow h0 e.force_int).atPhase (RoughFrozenPin.traverse B h0 e.path z) t

theorem phase_preserves (e : RoughFrozenEndpoint a b) {t : ℝ} (ht : t ∈ Icc a b)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫) :
    MeasurePreserving (e.phase B h0 t) volume volume :=
  (B.flow_measurePreserving h0 ht e.force_int hSym).comp
    (RoughFrozenPin.traverse_preserves B h0 e.path hSym)

end RoughFrozenEndpoint

/-- After detachment, the finished endpoint map is computed by traversing
the remaining frozen pins from its own root phase. This gives the
conditional product estimate with the actual characteristic maps. -/
theorem rough_frozen_group_product {k : ℕ} {a b T η C V : ℝ}
    (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫)
    (hTb : T ≤ b) (hT : 0 ≤ T) (hη : 0 < η) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (μ : Fin k → Measure PhasePoint) [∀ i, IsFiniteMeasure (μ i)]
    (weight : Fin k → ℝ≥0∞) (hμ : ∀ i, μ i ≤ weight i • volume)
    (endpoint : Fin k → RoughFrozenEndpoint a b) (Z : Fin k → ℝ → R3)
    (hZ : ∀ i u, u ∈ Icc 0 T → ∀ t, t ∈ Icc 0 T →
      ‖Z i u - Z i t‖ ≤ V * |u - t|)
    {E : Set (Fin k → PhasePoint)}
    (hE : ∀ z ∈ E, ∀ i,
      (∀ t ∈ Icc 0 T, ‖((endpoint i).phase B h0 t (z i)).2‖ ≤ C) ∧
      (∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        ‖((endpoint i).phase B h0 u (z i)).1 -
          ((endpoint i).phase B h0 t (z i)).1‖ ≤ V * |u - t|) ∧
      ∃ t ∈ Icc 0 T, ‖((endpoint i).phase B h0 t (z i)).1 - Z i t‖ ≤ η) :
    Measure.pi μ E ≤ ∏ i, weight i *
      ENNReal.ofReal ((T + η) * (1 + 2 * V) ^ 3 * C ^ 3 * unitBallVolumeR3 ^ 2 * η ^ 2) :=
  rough_detached_group_product hT hη hC hV μ weight hμ (fun i => (endpoint i).phase B h0) Z
    (fun i t ht => (endpoint i).phase_preserves B h0 ⟨h0.1.trans ht.1, ht.2.trans hTb⟩ hSym)
    hZ hE

end CoulombR3.Section2
