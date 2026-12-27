import CoulombR3.Section3.CoordinatesSubtree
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


open SimpleGraph Reduction.Blocks Layout
namespace Replay
variable {V : Set (Fin n)} {M : SimpleGraph V} {L : Layout V}
  {W : Type} [Fintype W] {D R : SimpleGraph W} {f : W → V} {d : V → ℕ}
  {o : Option R.ConnectedComponent} {S J B : Finset (Live D R)} {e g : Live D R}
  {v w : R.ConnectedComponent} {x y : W}
attribute [local instance high] liveEq

open Sync
variable {D₀ F₀ : SimpleGraph V} {A₀ : D₀.Subgraph} {z : V → V}
  {X P₀ : List (Sym2 V)} {Y : List (Sym2 A₀.verts)} {o₀ : A₀.verts}
  {zi : A₀.verts → A₀.verts}

structure Site (L : Layout V) (A₀ : D₀.Subgraph) (F₀ : SimpleGraph V) (z : V → V)
    (Y : List (Sym2 A₀.verts)) (zi : A₀.verts → A₀.verts) : Prop where
  dir : Tree.Directed L F₀ z
  sub : F₀ ≤ D₀
  preserve : ∀ e ∈ (A₀.coe.deleteEdges {f | f ∈ Y}).edgeSet, embedEdge A₀ e ∈ F₀.edgeSet
  remove : ∀ e ∈ Y, embedEdge A₀ e ∉ F₀.edgeSet
  assigned : Assignment (A₀.coe.deleteEdges {f | f ∈ Y}) zi
  root : ∀ x : A₀.verts, z x.val = (zi x).val
  paths : ∀ f x y, ((A₀.coe.deleteEdges {e | e ∈ Y}).deleteEdges {f}).Reachable (zi y) x →
    (F₀.deleteEdges {embedEdge A₀ f}).Reachable (z y.val) x.val

variable (s : Site L A₀ F₀ z Y zi)
include s
theorem Site.parent {y : V} (x : A₀.verts) (a : L.parent x.val = some y) :
    A₀.Adj y x.val := by
  by_contra h
  let W := A₀.coe.deleteEdges {f | f ∈ Y}
  let b : W →g F₀.deleteEdges {s(y,x.val)} := {
    toFun := Subtype.val
    map_rel' := by
      intro i j m
      rw [deleteEdges_adj]
      refine ⟨s.preserve s(i,j) m,?_⟩
      intro ne
      have adj : s(i.val,j.val) ∈ A₀.edgeSet := deleteEdges_le _ m
      rw [show s(i.val,j.val) = s(y,x.val) from ne] at adj
      exact h adj }
  have r := (s.assigned.1 x).symm.map b
  have adj := s.dir.adj a
  have eq : L.parent y = some x.val := by
    apply s.dir.of_path adj.symm
    rw [Sym2.eq_swap,s.dir.ass.2 _ _ adj.reachable,s.root]
    exact r
  exact (s.dir.ord _ _ eq).not_ge (s.dir.ord _ _ a).le

theorem Site.rows (I : SimpleGraph A₀.verts) :
    RowMap L A₀.coe I Subtype.val Y zi := by
  refine ⟨?_,?_,?_⟩
  · intro x p m
    have ax := s.parent x m
    exact ⟨⟨p,A₀.edge_vert ax⟩,rfl,ax⟩
  · intro x y m b
    exact s.remove s(x,y) m (s.dir.adj b)
  intro x y adj p
  exact s.dir.of_path (s.preserve s(x,y) adj) (s.paths s(x,y) x y p)

end Replay

end
end CoulombR3.Section3.Coordinates
