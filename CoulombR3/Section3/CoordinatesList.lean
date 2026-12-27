import CoulombR3.Section3.CoordinatesProof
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
variable {i j g₀ k : ℕ} {N δ : ℝ} {a₀ b₀ α β : ℕ → ℝ} {μ : Sym2 W → ℝ}
    {q : Sym2 W → ℝ → ℝ} {C : Finset (Sym2 W)} {T : Finset (Live D R)}
    {D' F' : SimpleGraph W} {Z : Finset (Sym2 V)}

variable {rate : Rates V} {z : W → W} {A : List (Sym2 W)}

lemma trace_mem {o : Option R.ConnectedComponent}
    {pay : ℕ → Finset (Live D R) → Finset (Live D R) → Prop}
    {r : R.ConnectedComponent → W} {P : Record D R}
    (t : BoundTrace D R o μ a₀ b₀ r pay i S A j P B) :
    ∀ e ∈ A, e ∈ D.edgeSet ∧ e ∉ R.edgeSet := by
  induction t with
  | stop =>
    intro e he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
    exact x.property
  | batch _ _ _ _ _ _ _ _ _ _ ih =>
    intro e he
    rcases List.mem_append.mp he with a|a
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
      exact x.property
    exact ih e a

lemma sealed_mem (t : Sealed D R μ q N a₀ b₀ α i A z) :
    ∀ e ∈ A, e ∈ D.edgeSet ∧ e ∉ R.edgeSet := by
  obtain ⟨_,_,_,_,_,_,_,u,_⟩ := t
  exact trace_mem u

lemma sealed_inner {p : Option (Sym2 W)} (t : InsideTrace D R μ q N a₀ b₀ α i p A z) :
    ∀ e ∈ A, (∀ g, p = some g → e ≠ g) → e ∈ D.edgeSet := by
  cases p with
  | some f =>
    obtain ⟨J,rfl,u⟩ := t
    intro e h ne
    rcases List.mem_cons.mp h with rfl|v
    · exact (ne _ rfl rfl).elim
    exact edgeSet_mono (deleteEdges_le _) (sealed_mem u e v).1
  | none =>
    intro e h _
    rcases t with t|⟨_,a,rfl,_,C,m,l,_⟩
    · exact (sealed_mem t e h).1
    rw [List.mem_singleton] at h
    exact h.symm ▸ PinMoment.loop_in l m

end Replay

end
end CoulombR3.Section3.Coordinates
