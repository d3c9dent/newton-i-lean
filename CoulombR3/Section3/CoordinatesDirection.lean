import CoulombR3.Section3.CoordinatesDistance
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync Reduction.Blocks Layout
namespace Tree
variable {V : Set (Fin n)} {F M : SimpleGraph V} {z : V → V} {i j v w : V}
  {L : Layout V} {t : Pins.Times n} {root : V → ℝ}

def next (F : SimpleGraph V) (z : V → V) (y : V) :=
  if h : ∃ x, F.Adj x y ∧ ht F z x < ht F z y then some h.choose else none

structure Directed (L : Layout V) (F : SimpleGraph V) (z : V → V) : Prop where
  ac : F.IsAcyclic
  ass : Assignment F z
  row : ∀ i, L.parent i = next F z i

namespace Directed
variable (h : Directed L F z)
include h

lemma iff : L.parent i = some j ↔ F.Adj j i ∧ ht F z j < ht F z i := by
  rw [h.row i,next]
  split
  · rename_i ex
    obtain ⟨a,b⟩ := ex.choose_spec
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ ex.choose_spec,fun q => predecessor h.ass h.ac a b q.1 q.2⟩
  rename_i ne
  exact iff_of_false (by simp) (fun q => ne ⟨j,q⟩)

lemma ord : L.Earlier (ht F z) := fun _ _ p => (h.iff.mp p).2

lemma adj (p : L.parent i = some j) : F.Adj j i := (h.iff.mp p).1

lemma join (a : F.Adj i j) : L.parent i = some j ∨ L.parent j = some i := by
  have ne : ht F z i ≠ ht F z j := by
    unfold ht
    rw [← h.ass.2 _ _ a.reachable]
    exact h.ac.dist_ne_of_adj a (h.ass.1 i).symm
  rcases lt_or_gt_of_ne ne with l|l
  · exact .inr (h.iff.mpr ⟨a,l⟩)
  exact .inl (h.iff.mpr ⟨a.symm,l⟩)

lemma root_iff : L.parent i = none ↔ z i = i := by
  constructor
  · intro p; by_contra n
    obtain ⟨j,b⟩ := entrance h.ass (Ne.symm n)
    rw [h.iff.mpr b] at p
    contradiction
  intro e
  cases eq : L.parent i with
  | none => rfl
  | some j =>
    have u := h.ord _ _ eq
    unfold ht at u; rw [e,dist_self] at u; omega

lemma of_path (a : F.Adj i j) (b : (F.deleteEdges {s(i,j)}).Reachable (z j) i) :
    L.parent j = some i := by
  apply h.iff.mpr
  unfold ht
  rw [h.ass.2 _ _ a.reachable]
  exact ⟨a,ancestor h.ac a b⟩

lemma to_path (b : L.parent j = some i) :
    (F.deleteEdges {s(i,j)}).Reachable (z j) i := by
  have a := h.adj b
  have l := h.ord _ _ b
  unfold ht at l
  rw [h.ass.2 _ _ a.reachable] at l
  obtain ⟨p,u,t⟩ := ((h.ass.1 j).symm.trans a.symm.reachable).exists_path_of_dist
  obtain ⟨q,v,r⟩ := (h.ass.1 j).symm.exists_path_of_dist
  rw [← t,← r] at l
  have nd := v.isTrail.edges_nodup
  rw [shorter h.ac a u v l,Walk.edges_concat,List.concat_eq_append] at nd
  have miss : s(i,j) ∉ p.edges := by
    intro m
    have t := (List.nodup_append.mp nd).2.2 _ m _ (List.mem_singleton_self _)
    exact t rfl
  exact ⟨p.transfer _ fun e m => by
    rw [edgeSet_deleteEdges]
    exact ⟨p.edges_subset_edgeSet m,fun eq => miss ((show e = s(i,j) from eq) ▸ m)⟩⟩
end Directed

end Tree

end
end CoulombR3.Section3.Coordinates
