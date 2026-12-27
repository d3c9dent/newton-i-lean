import CoulombR3.Section2.RoughShortCharges
open Set SimpleGraph MeasureTheory
namespace CoulombR3.Section2
open CoulombR3.Section1
variable {V X : Type*} [Fintype V] [Fintype X] [DecidableEq V] [DecidableEq X]
    (U : SimpleGraph V) (hu : U.IsTree) [DecidableRel U.Adj] (r : V)
    (D : SimpleGraph X) (hd : D.IsTree) [DecidableRel D.Adj] (f : V → X)
    (ha : ∀ x y, U.Adj x y → D.Adj (f x) (f y))
    (hdist : ∀ x, U.dist r x = D.dist (f r) (f x))
include ha hdist in
theorem rough_emb_parent (v : V) (hv : 0 < U.dist r v) :
    f (treeParent U hu r v hv) = treeParent D hd (f r) (f v) (hv.trans_eq (hdist v)) := by
  have h := treeParent_spec U hu r v hv
  exact (exists_unique_treeParent D hd (f r) (f v) (hv.trans_eq (hdist v))).unique
    ⟨ha _ _ h.1, by rw [← hdist, ← hdist]; exact h.2⟩ (treeParent_spec _ _ _ _ _)

noncomputable def roughPullForce {a b : ℝ} (i : V → X) (g : RoughVertexForces X a b) :
    RoughVertexForces V a b := ⟨fun x => g.force (i x), fun x => g.integrable (i x)⟩

include ha hdist in
theorem rough_emb_phase {a b : ℝ} (g : RoughVertexForces X a b)
    (B : RoughSpatialField) (h0 : 0 ∈ Icc a b) (z : PhasePoint)
    (p : V → RoughPin) (q : X → RoughPin) (hp : ∀ x, q (f x) = p x) (v : V) :
    (roughArrayForest U hu r (roughPullForce f g) h0 ∅ p).vertexPhase B h0 (fun _ => z) v =
    (roughArrayForest D hd (f r) g h0 ∅ q).vertexPhase B h0 (fun _ => z) (f v) := by
  rw [RoughRootedForest.vertexPhase_parent, RoughRootedForest.vertexPhase_parent]
  by_cases hv : 0 < U.dist r v
  · have hv' := hv.trans_eq (hdist v)
    simp only [roughArrayForest, Finset.notMem_empty, if_false, hv, hv', dite_true]
    rw [hp, ← rough_emb_parent U hu r D hd f ha hdist v hv]
    apply congrArg ((g.pin h0 (f (treeParent U hu r v hv)) (f v) (p v)).transport B h0)
    exact rough_emb_phase g B h0 z p q hp (treeParent U hu r v hv)
  · have hn : ¬ 0 < D.dist (f r) (f v) := by rwa [← hdist]
    simp [roughArrayForest,hv,hn]
termination_by U.dist r v
decreasing_by exact Nat.lt_of_succ_le (treeParent_spec U hu r v hv).2.le
end CoulombR3.Section2
