import CoulombR3.Section2.RoughArrayForest
import CoulombR3.Section2.RoughIntegrationOrder

open Set SimpleGraph MeasureTheory
open scoped Sym2

namespace CoulombR3.Section2
open CoulombR3.Section1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Along a retained root path both the incoming pins and the vertex
forces determine its phase. This permits the forces to change when
pins outside that path are varied. -/
theorem roughArrayForest_ancestor_forces {a b : ℝ}
    (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    (g₁ g₂ : RoughVertexForces V a b) (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (detached : Finset V) (p q : V → RoughPin) (α : V → PhasePoint) (v : V)
    (hp : ∀ w ∈ (treePath U hU root v).support, p w = q w)
    (hg : ∀ w ∈ (treePath U hU root v).support, g₁.force w = g₂.force w) :
    (roughArrayForest U hU root g₁ h0 detached p).vertexPhase B h0 α v =
    (roughArrayForest U hU root g₂ h0 detached q).vertexPhase B h0 α v := by
  rw [RoughRootedForest.vertexPhase_parent, RoughRootedForest.vertexPhase_parent]
  by_cases hd : v ∈ detached
  · simp [roughArrayForest, hd]
  · by_cases hv : 0 < U.dist root v
    · let u := treeParent U hU root v hv
      have hv' := (treePath U hU root v).end_mem_support
      have hu : u ∈ (treePath U hU root v).support :=
        rough_parent_path_subset U hU hv ((treePath U hU root u).end_mem_support)
      have hpin : g₁.pin h0 u v (p v) = g₂.pin h0 u v (q v) := by
        simp [RoughVertexForces.pin, hp v hv', hg u hu, hg v hv']
      simp only [roughArrayForest, hd, hv, ite_false, dite_true]
      change (g₁.pin h0 u v (p v)).transport B h0 _ =
        (g₂.pin h0 u v (q v)).transport B h0 _
      rw [hpin]
      exact congrArg ((g₂.pin h0 u v (q v)).transport B h0)
        (roughArrayForest_ancestor_forces U hU root g₁ g₂ B h0 detached p q α u
          (fun w hw => hp w (rough_parent_path_subset U hU hv hw))
          (fun w hw => hg w (rough_parent_path_subset U hU hv hw)))
    · simp [roughArrayForest, hd, hv]
termination_by U.dist root v
decreasing_by exact Nat.lt_of_succ_le (treeParent_spec U hU root v hv).2.le

set_option maxHeartbeats 650000 in
/-- Removing an earlier packed short path preserves the entire trajectories
on any later path. A hard pin may affect either of its endpoints, so the
hypothesis allows all the forces on the earlier path to change. -/
theorem rough_short_retained_trajectory {a b : ℝ}
    (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    (g₁ g₂ : RoughVertexForces V a b) (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (p q : V → RoughPin) (α : V → PhasePoint) {e f : Sym2 V}
    (horder : ∀ x ∈ chordCycleVerts U hU e, ∀ y ∈ chordCycleVerts U hU f,
      x ∉ (treePath U hU root y).support)
    (hp : ∀ x ∉ chordCycleVerts U hU e, p x = q x)
    (hg : ∀ x ∉ chordCycleVerts U hU e, g₁.force x = g₂.force x)
    {v : V} (hv : v ∈ chordCycleVerts U hU f) (t : ℝ) :
    (roughArrayForest U hU root g₁ h0 ∅ p).vertexAt B h0 (g₁.integrable v) α v t =
      (roughArrayForest U hU root g₂ h0 ∅ q).vertexAt B h0 (g₂.integrable v) α v t := by
  have hout (w : V) (hw : w ∈ (treePath U hU root v).support) :
      w ∉ chordCycleVerts U hU e := fun he => horder w he v hv hw
  have hphase := roughArrayForest_ancestor_forces U hU root g₁ g₂ B h0 ∅ p q α v
    (fun w hw => hp w (hout w hw)) (fun w hw => hg w (hout w hw))
  unfold RoughRootedForest.vertexAt
  rw [hphase]
  have hflow {F G : ℝ → R3} (h : F = G) (hF : IntegrableOn F (Icc a b))
      (hG : IntegrableOn G (Icc a b)) (x : PhasePoint) :
      (B.flow h0 hF).atPhase x t = (B.flow h0 hG).atPhase x t := by
    subst G
    rfl
  exact hflow (hg v (hout v (treePath U hU root v).end_mem_support))
    (g₁.integrable v) (g₂.integrable v) _

end CoulombR3.Section2
