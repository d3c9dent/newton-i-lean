import CoulombR3.Section3.CoordinatesSite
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
def inside (A : D₀.Subgraph) (M : SimpleGraph V) := M.comap (Subtype.val : A.verts → V)
def shell (A : D₀.Subgraph) (M : SimpleGraph V) (P : List (Sym2 V)) :=
  restoreBridges A.spanningCoe P ⊔ M.deleteEdges A.edgeSet
def fixed (R : SimpleGraph V) (o : V) := some (R.connectedComponentMk o)

structure Split (A : D₀.Subgraph) (M : SimpleGraph V) : Prop where
  sub : M ≤ D₀
  mt : Matching M
  connected : A.Connected
  sep : ∀ x y, M.Adj x y → x ∈ A.verts → A.Adj x y

lemma split_of_end {I : D₀.Subgraph} (sub : M ≤ D₀) (mt : Matching M)
    (ended : Reduction.Ended N η α b₀ w₀ g₀ k I A₀)
    (heavy : ∀ e ∈ M.edgeSet, N^η < w₀ e) : Split A₀ M := by
  refine ⟨sub,mt,ended.2.2.2.1,?_⟩
  intro x y m h
  by_contra t
  exact ended.2.1 _ (.inl ⟨x,h,y,sub m,t,heavy s(x,y) m,rfl⟩)

variable (s : Split A₀ M)
include s

lemma Split.subgraph : inside A₀ M ≤ A₀.coe :=
  fun {x _y} m => s.sep _ _ m x.property

lemma Split.inner : Chart M Subtype.val (inside A₀ M) none := by
  refine ⟨Subtype.val_injective,?_,?_⟩
  · intro x y a _
    exact a.map (show inside A₀ M →g M from ⟨Subtype.val,fun h => h⟩)
  intro x j a
  rcases pair_reach s.mt a with rfl|m
  · exact ⟨_,rfl,.rfl⟩
  exact ⟨⟨j,A₀.edge_vert (s.sep _ _ m x.property).symm⟩,rfl,Adj.reachable m⟩

lemma Split.exterior (o : A₀.verts) (ac : (A₀.spanningCoe.deleteEdges {e | e ∈ P₀}).IsAcyclic) :
    Reduction.Blocks.Exterior A₀ (trim D₀ A₀.spanningCoe P₀) (shell A₀ M P₀) o.val := by
  have sub : M.deleteEdges A₀.edgeSet ≤ M := deleteEdges_le _
  refine restored_exterior s.connected o (sub.trans s.sub)
    (fun x y z a b => s.mt x y z (sub a) (sub b)) ?_ _ ac
  intro x y h a
  rw [deleteEdges_adj] at h
  exact h.2 (s.sep _ _ h.1 a)

lemma Split.outer (o : A₀.verts)
    (ac : (A₀.spanningCoe.deleteEdges {e | e ∈ P₀}).IsAcyclic) :
    Chart M id (shell A₀ M P₀) (fixed _ o.val) := by
  have e := s.exterior o ac
  have same := e.2.2.1
  refine ⟨injective_id,?_,?_⟩
  · intro x y a b
    have off : x ∉ A₀.verts := fun h => b (congrArg some ((same _).mpr h).symm)
    have no : y ∉ A₀.verts := fun h => off ((same _).mp
      ((ConnectedComponent.sound a).trans ((same _).mpr h)))
    rcases e.2.2.2.2.1 _ _ off no a with rfl|h
    · exact .rfl
    exact Adj.reachable ((deleteEdges_adj ..).mp
      (h.resolve_left (fun j => off (A₀.edge_vert (restoreBridges_le _ _ j))))).1
  intro x j r
  refine ⟨j,rfl,?_⟩
  rcases pair_reach s.mt r with rfl|a
  · exact .rfl
  by_cases m : A₀.Adj x j
  · exact ConnectedComponent.exact (((same _).mpr (A₀.edge_vert m)).trans
      ((same _).mpr (A₀.edge_vert m.symm)).symm)
  exact Adj.reachable (.inr ((deleteEdges_adj ..).mpr ⟨a,m⟩))

end Replay

end
end CoulombR3.Section3.Coordinates
