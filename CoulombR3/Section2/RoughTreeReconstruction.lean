import CoulombR3.Section2.RoughDetachedPath
import CoulombR3.Section2.RoughDetachedGraph

/-! Root phases and path transport after replacing cut velocities.
A vertex with a new root phase stops the recursion along parent edges. -/

open Set MeasureTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- The parent relation after removing the edges at the detached roots.
Each non-root vertex has the frozen pin associated with its entering
edge. The rank makes the path recursion finite. -/
structure RoughRootedForest (V : Type*) (a b : ℝ) where
  parent : V → Option (V × RoughFrozenPin a b)
  depth : V → ℕ
  parent_lt : ∀ v p pin, parent v = some (p,pin) → depth p < depth v

namespace RoughRootedForest

variable {V : Type*} {a b : ℝ} (D : RoughRootedForest V a b)

def root (v : V) : V :=
  match h : D.parent v with
  | none => v
  | some (p, _) => root p
termination_by D.depth v
decreasing_by apply D.parent_lt; assumption

noncomputable def rootPath (v : V) : List (RoughFrozenPin a b) :=
  match h : D.parent v with
  | none => []
  | some (p, pin) => rootPath p ++ [pin]
termination_by D.depth v
decreasing_by apply D.parent_lt; assumption

theorem root_isRoot (v : V) : D.parent (D.root v) = none := by
  rw [root]
  split
  · assumption
  · next p pin h => exact root_isRoot p
termination_by D.depth v
decreasing_by apply D.parent_lt; assumption

/-- A root found by following parents lies in the same remaining
component as the vertex. -/
theorem reachable_root (G : SimpleGraph V)
    (hG : ∀ v p pin, D.parent v = some (p,pin) → G.Adj v p) (v : V) :
    G.Reachable v (D.root v) := by
  rw [root]
  split
  · exact SimpleGraph.Reachable.refl _
  · next p pin h => exact (hG v p pin h).reachable.trans (reachable_root G hG p)
termination_by D.depth v
decreasing_by apply D.parent_lt; assumption

/-- The graph separation gives distinct root coordinates to the
designated endpoints and keeps all opposing endpoint coordinates frozen. -/
theorem shell_roots {ι : Type*} (G : SimpleGraph V)
    (centre opposite : ι → V) (level : ι → ℕ)
    (hG : ∀ v p pin, D.parent v = some (p,pin) → (roughShellForest G centre level).Adj v p)
    (hcentres : ∀ i j, i ≠ j → level i < G.dist (centre i) (centre j))
    (hopposite : ∀ i j, level i < G.dist (centre i) (opposite j)) :
    Function.Injective (fun i => D.root (centre i)) ∧
    (∀ i j, D.root (centre i) ≠ D.root (opposite j)) := by
  let G' := roughShellForest G centre level
  have hreach (v : V) : G'.Reachable v (D.root v) := D.reachable_root G' hG v
  obtain ⟨hc, ho⟩ := roughShellForest_distinct_endpoints G centre opposite level hcentres hopposite
  constructor
  · intro i j hij
    by_contra hne
    change D.root (centre i) = D.root (centre j) at hij
    have hj := (hreach (centre j)).symm
    rw [← hij] at hj
    exact hc i j hne ((hreach (centre i)).trans hj)
  · intro i j hij
    have hj := (hreach (opposite j)).symm
    rw [← hij] at hj
    exact ho i j ((hreach (centre i)).trans hj)

variable (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)

noncomputable def vertexPhase (α : V → PhasePoint) (v : V) : PhasePoint :=
  RoughFrozenPin.traverse B h0 (D.rootPath v) (α (D.root v))

private theorem traverse_append (p q : List (RoughFrozenPin a b)) (z : PhasePoint) :
    RoughFrozenPin.traverse B h0 (p ++ q) z =
      RoughFrozenPin.traverse B h0 q (RoughFrozenPin.traverse B h0 p z) := by
  induction p generalizing z with
  | nil => rfl
  | cons e p ih =>
    exact ih (e.transport B h0 z)

/-- The phase assembled from the root is exactly the usual recursion
by the actual two phase transports and the intervening pin. -/
theorem vertexPhase_parent (α : V → PhasePoint) (v : V) :
    D.vertexPhase B h0 α v =
      match D.parent v with
      | none => α v
      | some (p, pin) => pin.transport B h0 (D.vertexPhase B h0 α p) := by
  unfold vertexPhase
  rw [rootPath, root]
  split <;> rename_i he
  · rw [he]
    rfl
  · rw [he, traverse_append]
    rfl

/-- Replacing each detached root coordinate by its formerly computed
phase reproduces all the pre-cut phases on the retained vertices. -/
theorem vertexPhase_reconstruct (α z : V → PhasePoint)
    (hroot : ∀ v, D.parent v = none → z v = α v)
    (hpin : ∀ v p pin, D.parent v = some (p,pin) → z v = pin.transport B h0 (z p))
    (v : V) : D.vertexPhase B h0 α v = z v := by
  rw [D.vertexPhase_parent]
  split
  · exact (hroot v (by assumption)).symm
  · next p pin h =>
    rw [vertexPhase_reconstruct α z hroot hpin p, hpin v p pin h]
termination_by D.depth v
decreasing_by apply D.parent_lt; assumption

/-- Upstream root variables outside a vertex's component play no part
in that vertex's reconstructed trajectory. -/
theorem vertexPhase_congr {α β : V → PhasePoint} {v : V}
    (h : α (D.root v) = β (D.root v)) :
    D.vertexPhase B h0 α v = D.vertexPhase B h0 β v := by
  simp only [vertexPhase, h]

noncomputable def vertexAt {g : ℝ → R3} (hg : IntegrableOn g (Icc a b))
    (α : V → PhasePoint) (v : V) (t : ℝ) : PhasePoint :=
  (B.flow h0 hg).atPhase (D.vertexPhase B h0 α v) t

theorem vertexAt_congr {g : ℝ → R3} (hg : IntegrableOn g (Icc a b))
    {α β : V → PhasePoint} {v : V} (t : ℝ)
    (h : α (D.root v) = β (D.root v)) :
    D.vertexAt B h0 hg α v t = D.vertexAt B h0 hg β v t :=
  congrArg (fun z => (B.flow h0 hg).atPhase z t) (D.vertexPhase_congr B h0 h)

/-- When the two endpoint roots are fixed, modifying a coordinate
other than these roots preserves the chord test at all times. -/
theorem chord_test_dependency {g₁ g₂ : ℝ → R3}
    (hg₁ : IntegrableOn g₁ (Icc a b)) (hg₂ : IntegrableOn g₂ (Icc a b))
    {α β : V → PhasePoint} (z w : V)
    (hz : α (D.root z) = β (D.root z)) (hw : α (D.root w) = β (D.root w))
    (I : Set ℝ) (η : ℝ) :
    (∃ t ∈ I, ‖(D.vertexAt B h0 hg₁ α z t).1 - (D.vertexAt B h0 hg₂ α w t).1‖ ≤ η) ↔
    (∃ t ∈ I, ‖(D.vertexAt B h0 hg₁ β z t).1 - (D.vertexAt B h0 hg₂ β w t).1‖ ≤ η) := by
  simp only [D.vertexAt_congr B h0 hg₁ _ hz, D.vertexAt_congr B h0 hg₂ _ hw]

/-- Conditional phase-volume estimate on the rebuilt forest. Other
component roots remain fixed while the designated roots are integrated. -/
theorem detached_group_product {k : ℕ} {T η C V₀ : ℝ}
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫)
    (hTb : T ≤ b) (hT : 0 ≤ T) (hη : 0 < η) (hC : 0 ≤ C) (hV : 0 ≤ V₀)
    (centre opp : Fin k → V) (hi : Function.Injective (D.root ∘ centre))
    (hne : ∀ i j, D.root (centre i) ≠ D.root (opp j))
    (fixed : V → PhasePoint)
    (gc gw : Fin k → ℝ → R3)
    (hc : ∀ i, IntegrableOn (gc i) (Icc a b)) (hw : ∀ i, IntegrableOn (gw i) (Icc a b))
    (μ : Fin k → Measure PhasePoint) [∀ i, IsFiniteMeasure (μ i)]
    (weight : Fin k → ℝ≥0∞) (hμ : ∀ i, μ i ≤ weight i • volume)
    (hopp : ∀ i u, u ∈ Icc 0 T → ∀ t, t ∈ Icc 0 T →
      ‖(D.vertexAt B h0 (hw i) fixed (opp i) u).1 -
        (D.vertexAt B h0 (hw i) fixed (opp i) t).1‖ ≤ V₀ * |u - t|)
    {E : Set (Fin k → PhasePoint)}
    (hE : ∀ q ∈ E, ∀ i, let α := Function.extend (D.root ∘ centre) q fixed
      (∀ t ∈ Icc 0 T, ‖(D.vertexAt B h0 (hc i) α (centre i) t).2‖ ≤ C) ∧
      (∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        ‖(D.vertexAt B h0 (hc i) α (centre i) u).1 -
          (D.vertexAt B h0 (hc i) α (centre i) t).1‖ ≤ V₀ * |u - t|) ∧
      ∃ t ∈ Icc 0 T,
        ‖(D.vertexAt B h0 (hc i) α (centre i) t).1 -
          (D.vertexAt B h0 (hw i) α (opp i) t).1‖ ≤ η) :
    Measure.pi μ E ≤ ∏ i, weight i *
      ENNReal.ofReal ((T + η) * (1 + 2 * V₀) ^ 3 * C ^ 3 * unitBallVolumeR3 ^ 2 * η ^ 2) := by
  let ep (i : Fin k) : RoughFrozenEndpoint a b := ⟨D.rootPath (centre i), gc i, hc i⟩
  let Z (i : Fin k) (t : ℝ) := (D.vertexAt B h0 (hw i) fixed (opp i) t).1
  refine rough_frozen_group_product B h0 hSym hTb hT hη hC hV μ weight hμ ep Z hopp ?_
  intro q hq i
  let α := Function.extend (D.root ∘ centre) q fixed
  have hrootC : α (D.root (centre i)) = q i := hi.extend_apply q fixed i
  have hrootW : α (D.root (opp i)) = fixed (D.root (opp i)) :=
    Function.extend_apply' q fixed _ (fun ⟨j, hj⟩ => hne j i hj)
  have heC (t : ℝ) : D.vertexAt B h0 (hc i) α (centre i) t = (ep i).phase B h0 t (q i) := by
    unfold vertexAt vertexPhase RoughFrozenEndpoint.phase
    rw [hrootC]
  obtain ⟨hv, hx, t, ht, hh⟩ := hE q hq i
  refine ⟨fun t ht => ?_, fun u hu t ht => ?_, t, ht, ?_⟩
  · rw [← heC]
    exact hv t ht
  · rw [← heC, ← heC]
    exact hx u hu t ht
  · rw [← heC]
    change ‖(D.vertexAt B h0 (hc i) α (centre i) t).1 -
      (D.vertexAt B h0 (hw i) fixed (opp i) t).1‖ ≤ η
    rw [← D.vertexAt_congr B h0 (hw i) t hrootW]
    exact hh

end RoughRootedForest
end CoulombR3.Section2
