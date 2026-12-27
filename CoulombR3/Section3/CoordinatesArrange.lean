import CoulombR3.Section3.CoordinatesShellLog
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

variable {rate : Rates V} {δ : ℝ} {β γ : ℕ → ℝ} {q₀ : Sym2 V → ℝ → ℝ}
    {i j : ℕ} {Z : Finset (Sym2 V)}
attribute [local instance high] liveEq

variable {p : Option (Sym2 A₀.verts)}

def removals (A₀ : D₀.Subgraph) (X : List (Sym2 V)) (Y : List (Sym2 A₀.verts)) :=
  X ++ Y.map (embedEdge A₀)

def leftOver (A₀ : D₀.Subgraph) (X : List (Sym2 V)) (Y : List (Sym2 A₀.verts)) :=
  D₀.deleteEdges {e | e ∈ removals A₀ X Y}

structure Within (A₀ : D₀.Subgraph) (X : List (Sym2 V)) (Y : List (Sym2 A₀.verts))
    (z : V → V) (zi : A₀.verts → A₀.verts) : Prop where
  outside : ∀ e ∈ X, e ∉ A₀.edgeSet
  nodup : (removals A₀ X Y).Nodup
  ass : Assignment (A₀.coe.deleteEdges {e | e ∈ Y}) zi
  root : ∀ x : A₀.verts, z x.val = (zi x).val
  paths : ∀ f x y, ((A₀.coe.deleteEdges {e | e ∈ Y}).deleteEdges {f}).Reachable (zi y) x →
    ((leftOver A₀ X Y).deleteEdges {embedEdge A₀ f}).Reachable (z y.val) x.val

variable (r : Within A₀ X Y z zi)
include r
lemma Within.site (dir : Tree.Directed L (leftOver A₀ X Y) z) :
    Site L A₀ (leftOver A₀ X Y) z Y zi := by
  refine ⟨dir,deleteEdges_le _,?_,?_,r.ass,r.root,r.paths⟩
  · intro e h
    rw [edgeSet_deleteEdges] at h
    have b : embedEdge A₀ e ∈ A₀.edgeSet := by
      have t := h.1
      rw [Subgraph.edgeSet_coe] at t
      exact t
    unfold leftOver
    rw [edgeSet_deleteEdges]
    refine ⟨A₀.edgeSet_subset b,?_⟩
    intro m
    rcases List.mem_append.mp m with g|g
    · exact r.outside _ g b
    exact h.2 ((List.mem_map_of_injective (embed_inj A₀)).mp g)
  intro e h a
  rw [leftOver,edgeSet_deleteEdges] at a
  exact a.2 (List.mem_append_right X (List.mem_map_of_mem h))

lemma Within.split :
    X.Nodup ∧ Y.Nodup ∧ Disjoint X.toFinset (lift Subtype.val Y) := by
  obtain ⟨a,b,c⟩ := List.nodup_append.mp r.nodup
  exact ⟨a,List.Nodup.of_map _ b,Finset.disjoint_left.mpr (fun _ m t =>
    c _ (List.mem_toFinset.mp m) _ (List.mem_toFinset.mp t) rfl)⟩

omit r in
lemma shell_skip (A₀ : D₀.Subgraph) (X : List (Sym2 V)) (Y : List (Sym2 A₀.verts)) :
    ∀ e ∈ X, e ∉ (leftOver A₀ X Y).edgeSet := by
  rw [leftOver,edgeSet_deleteEdges]
  exact fun _ m h => h.2 (List.mem_append_left _ m)

end Replay

end
end CoulombR3.Section3.Coordinates
