import CoulombR3.Section3.SeedOrderLock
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


def shiftBase (A₀ : D₀.Subgraph) (z : V → V) (o₀ : A₀.verts) (x : V) :=
  if z x ∈ A₀.verts then o₀.val else z x

variable (con : A₀.Connected) (site : Within A₀ X [] z zi)
variable (ass : Assignment (leftOver A₀ X []) z)
include site in
lemma preserve_tree : A₀.spanningCoe ≤ leftOver A₀ X [] := by
  intro x y h
  rw [leftOver,deleteEdges_adj]
  refine ⟨A₀.adj_sub h,?_⟩
  intro m
  exact site.outside _ (by simpa [removals] using m) h

include site con in
lemma center_shift (o₀ : A₀.verts) (x : V) (e : Sym2 V) (ne : e ∉ A₀.edgeSet) :
    ((leftOver A₀ X []).deleteEdges {e}).Reachable (shiftBase A₀ z o₀ x) (z x) := by
  unfold shiftBase
  split
  · rename_i a
    have inc : A₀.spanningCoe ≤ (leftOver A₀ X []).deleteEdges {e} := by
      intro i j b
      rw [deleteEdges_adj]
      exact ⟨preserve_tree site b,fun t => ne ((show s(i,j) = e from t) ▸
        (show s(i,j) ∈ A₀.edgeSet from b))⟩
    exact ((con.coe.preconnected o₀ ⟨_,a⟩).map (⟨Subtype.val,fun h => h⟩ : A₀.coe →g A₀.spanningCoe)).mono inc
  exact .rfl

include site con ass in
lemma center_root (o₀ : A₀.verts) :
    Assignment (leftOver A₀ X []) (shiftBase A₀ z o₀) ∧
    Within A₀ X [] (shiftBase A₀ z o₀) (fun _ => o₀) ∧
    shiftBase A₀ z o₀ o₀.val = o₀.val := by
  have rt (x : A₀.verts) : shiftBase A₀ z o₀ x.val = o₀.val := by
    rw [shiftBase,site.root,ite_eq_left (zi x).property]
  refine ⟨⟨?_,?_⟩,⟨site.outside,site.nodup,?_,rt,?_⟩,rt _⟩
  · intro x
    unfold shiftBase
    split
    · rename_i hx
      exact (ass.1 x).trans (((con.coe.preconnected ⟨_,hx⟩ o₀).map (⟨Subtype.val,fun h => h⟩ : A₀.coe →g A₀.spanningCoe)).mono
        (preserve_tree site))
    exact ass.1 x
  · intro x y h
    unfold shiftBase
    rw [ass.2 _ _ h]
  · refine ⟨?_,by intros; rfl⟩
    intro x
    exact (con.coe.preconnected x o₀).mono (by simp)
  intro f x y h
  rw [rt]
  let m : ((A₀.coe.deleteEdges {e | e ∈ ([] : List (Sym2 A₀.verts))}).deleteEdges {f}) →g
      ((leftOver A₀ X []).deleteEdges {embedEdge A₀ f}) := {
    toFun := Subtype.val
    map_rel' := by
      intro i j p
      rw [deleteEdges_adj] at p ⊢
      exact ⟨preserve_tree site (show A₀.Adj i.val j.val from deleteEdges_le _ p.1),
        fun a => p.2 (embed_inj A₀ a)⟩ }
  exact h.map m

end Replay

end
end CoulombR3.Section3.Coordinates
