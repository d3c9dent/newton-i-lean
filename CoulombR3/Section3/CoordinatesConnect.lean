import CoulombR3.Section3.CoordinatesRegion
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

variable {N η α b₀ : ℝ} {g₀ k : ℕ} {w₀ : Sym2 V → ℝ}

variable (t : Split A₀ M) (o' : A₀.verts)
  (ac : (A₀.spanningCoe.deleteEdges {e | e ∈ P₀}).IsAcyclic)
  (s : Site L A₀ F₀ z Y zi)

include t ac
lemma outer_start (s : Site L A₀ F₀ z Y zi) (o' : A₀.verts) :
    Flow L id (fixed (shell A₀ M P₀) o'.val)
      (Finset.univ : Finset (Live (trim D₀ A₀.spanningCoe P₀) (shell A₀ M P₀))) := by
  intro x p _ b
  refine ⟨p,rfl,?_⟩
  have u := (t.exterior o' ac).2.2.1
  by_cases m : x ∈ A₀.verts
  · have a := s.parent ⟨x,m⟩ b
    exact .inl (ConnectedComponent.exact (((u x).mpr m).trans ((u p).mpr (A₀.edge_vert a)).symm))
  by_cases n : (shell A₀ M P₀).Adj p x
  · exact .inl n.symm.reachable
  have e : (trim D₀ A₀.spanningCoe P₀).Adj p x :=
    (deleteEdges_adj ..).mpr ⟨s.sub (s.dir.adj b),fun h =>
      m (A₀.edge_vert (show A₀.Adj p x from h.1).symm)⟩
  exact .inr ⟨fun eq => m ((u x).mp (Option.some.inj eq).symm),
    ⟨s(p,x),e,n⟩,Finset.mem_univ _,rfl⟩

lemma marked_support (o' : A₀.verts) (Y : List (Sym2 A₀.verts)) :
    Supported id (fixed (shell A₀ M P₀) o'.val)
      (∅ : Finset (Live (trim D₀ A₀.spanningCoe P₀) (shell A₀ M P₀))) (lift Subtype.val Y) := by
  intro e he j hj
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  obtain ⟨a,b⟩ := Sym2.mem_map.mp hj
  obtain ⟨_,rfl⟩ := b
  exact ⟨_,rfl,.inl (congrArg some (((t.exterior o' ac).2.2.1 _).mpr a.property).symm)⟩

omit t ac in
lemma inside_keep (u : ∀ e ∈ (inside A₀ M).edgeSet, embedEdge A₀ e ∈ F₀.edgeSet)
    (v : Split A₀ M) (s : Site L A₀ F₀ z Y zi) :
    inside A₀ M ≤ A₀.coe.deleteEdges {g | g ∈ Y} := by
  intro a b h
  exact (deleteEdges_adj ..).mpr ⟨v.subgraph h,fun m => s.remove _ m (u s(a,b) h)⟩


end Replay

end
end CoulombR3.Section3.Coordinates
