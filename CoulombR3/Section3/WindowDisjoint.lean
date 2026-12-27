import CoulombR3.Section3.SeedProduct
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


def Remote (A₀ : D₀.Subgraph) (F₀ : SimpleGraph V) (e : Sym2 V) :=
  ∃ C : Finset (Sym2 V), e ∈ C ∧ loopSet D₀ C ∧
    ∀ f ∈ C, f ≠ e → f ∈ F₀.edgeSet ∧ f ∉ A₀.edgeSet

def separated (A₀ : D₀.Subgraph) (F₀ : SimpleGraph V) (rate : Rates V) : Rates V :=
  { rate with chord := fun i e => rate.chord i e ∧ Remote A₀ F₀ e }

def DisjointGroups (A₀ : D₀.Subgraph) (F₀ : SimpleGraph V) (l : List (Move V)) :=
  ∀ X, Move.group X ∈ l → ∀ e ∈ X, Remote A₀ F₀ e

lemma separate {l : List (Move V)} (r : L.Rooted M d)
    (m : Manual L M (separated A₀ F₀ rate) Z i l j) :
    Manual L M rate Z i l j ∧ DisjointGroups A₀ F₀ l := by
  induction m with
  | nil => exact ⟨.nil _,by simp [DisjointGroups]⟩
  | @cons i j a l h dis _ ih =>
    refine ⟨.cons ⟨?_,h.common⟩ dis ih.1,?_⟩
    · intro d' L' eq b
      have c := h.apply L' eq b
      cases a with
      | group => exact fun e t => (c e t).1
      | _ => exact c
    intro X u
    rcases List.mem_cons.mp u with rfl|b
    · exact fun e t => (h.apply L rfl r e t).2
    exact ih.2 X b


end Replay

end
end CoulombR3.Section3.Coordinates
