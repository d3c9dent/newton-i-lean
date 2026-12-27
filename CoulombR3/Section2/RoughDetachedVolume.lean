import CoulombR3.Section2.RoughPinVolume
import CoulombR3.Section2.RoughTreeVolume

/-! Endpoint integration after passing to the root coordinates of the
detached components. -/

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- Each selected endpoint has its own root coordinate. The opposing
paths and the remaining pins are frozen. The costs can differ by group,
allowing different numbers of good cuts. -/
theorem rough_detached_group_product {k : ℕ} {T η C V : ℝ}
    (hT : 0 ≤ T) (hη : 0 < η) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (μ : Fin k → Measure PhasePoint) [∀ i, IsFiniteMeasure (μ i)]
    (weight : Fin k → ℝ≥0∞) (hμ : ∀ i, μ i ≤ weight i • volume)
    (Φ : Fin k → ℝ → PhasePoint → PhasePoint) (Z : Fin k → ℝ → R3)
    (hΦ : ∀ i t, t ∈ Icc 0 T → MeasurePreserving (Φ i t) volume volume)
    (hZ : ∀ i u, u ∈ Icc 0 T → ∀ t, t ∈ Icc 0 T →
      ‖Z i u - Z i t‖ ≤ V * |u - t|)
    {E : Set (Fin k → PhasePoint)}
    (hE : ∀ z ∈ E, ∀ i,
      (∀ t ∈ Icc 0 T, ‖(Φ i t (z i)).2‖ ≤ C) ∧
      (∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        ‖(Φ i u (z i)).1 - (Φ i t (z i)).1‖ ≤ V * |u - t|) ∧
      ∃ t ∈ Icc 0 T, ‖(Φ i t (z i)).1 - Z i t‖ ≤ η) :
    Measure.pi μ E ≤ ∏ i, weight i *
      ENNReal.ofReal ((T + η) * (1 + 2 * V) ^ 3 * C ^ 3 * unitBallVolumeR3 ^ 2 * η ^ 2) := by
  classical
  let G (i : Fin k) := roughDetachedGrid T η C V (Φ i) (Z i)
  let test (i : Fin k) := (fun x : Fin k → PhasePoint => x i) ⁻¹' G i
  have hgrid (i : Fin k) :=
    rough_detached_endpoint_grid hT hη hC hV (Φ i) (Z i) (hΦ i) (hZ i)
  have htest (i : Fin k) : MeasurableSet (test i) := measurable_pi_apply i (hgrid i).2.1
  have hdep (i : Fin k) (x y : Fin k → PhasePoint) (h : ∀ j, i ≤ j → x j = y j) :
      x ∈ test i ↔ y ∈ test i := by
    change x i ∈ G i ↔ y i ∈ G i
    rw [h i le_rfl]
  have hcost (i : Fin k) (x : Fin k → PhasePoint) :
      μ i {z | Function.update x i z ∈ test i} ≤ weight i *
        ENNReal.ofReal ((T + η) * (1 + 2 * V) ^ 3 * C ^ 3 * unitBallVolumeR3 ^ 2 * η ^ 2) := by
    have h : {z | Function.update x i z ∈ test i} = G i := by
      ext z
      change Function.update x i z i ∈ G i ↔ z ∈ G i
      rw [Function.update_self]
    rw [h]
    exact ((Measure.le_iff'.mp (hμ i) _).trans_eq (Measure.smul_apply _ _ _)).trans
      (mul_le_mul' le_rfl (hgrid i).2.2)
  have hsub : E ⊆ ⋂ i, test i := fun z hz => mem_iInter.mpr (fun i => (hgrid i).1 (hE z hz i))
  exact (measure_mono hsub).trans (roughTree_measure_le_fiber_product μ _ _
    (roughTree_fiber_order_of_independence μ _ test htest hdep hcost))

end CoulombR3.Section2
