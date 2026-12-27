import CoulombR3.Section3.WindowDisjoint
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


lemma narrow {U : Type} [Fintype U] {K F : SimpleGraph U} {C : Finset (Sym2 U)} {a : Sym2 U}
    (b : loopSet K C) (rest : ∀ f ∈ C, f ≠ a → f ∈ F.edgeSet) :
    loopSet (K.deleteEdges (F.edgeSetᶜ \ {a})) C := by
  obtain ⟨v,p,t,rfl⟩ := b
  have ht := t.toDeleteEdges K (F.edgeSetᶜ \ {a}) (by
    intro f m x
    exact x.1 (rest _ (List.mem_toFinset.mpr m) x.2))
  exact ⟨_,_,ht,by rw [Walk.toDeleteEdges,Walk.edges_transfer]⟩

lemma common_spine {U : Type} [Fintype U] {K F : SimpleGraph U} {C E : Finset (Sym2 U)}
    {a f : Sym2 U} (ac : F.IsAcyclic) (b : loopSet K C) (m : a ∈ C) (s : spine F C a)
    (b' : loopSet K E) (s' : spine F E a) (h : f ∈ E) : f ∈ C := by
  rcases Finset.mem_union.mp (cover_step (narrow b s) m
    (cyclic_iff.mpr ⟨_,narrow b' s',h⟩)) with x|x
  · exact x
  obtain ⟨_,⟨u,p,cy,_⟩,_⟩ := cyclic_iff.mp x
  have sub : (K.deleteEdges (F.edgeSetᶜ \ {a})).deleteEdges {a} ≤ F := by
    intro i j q
    rw [deleteEdges_adj,deleteEdges_adj] at q
    by_contra nn
    exact q.1.2 ⟨nn,q.2⟩
  exact (ac (p.mapLe sub) (cy.mapLe sub)).elim

end Replay

end
end CoulombR3.Section3.Coordinates
