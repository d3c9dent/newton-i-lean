import CoulombR3.Section3.SeedAssembly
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

theorem from_sealed_internal (c : Chart M f R none) (h : L.Rooted M d)
    (u : Limits D R μ q N δ g₀ k rate.lo rate.hi α β)
    (ex : Export D (D.deleteEdges {e | e ∈ A}) f μ q N α k rate)
    (s : Sealed D R μ q N rate.lo rate.hi α i A z)
    (nd : A.Nodup) (cnt : i+A.length ≤ 2*g₀)
    (law : RowMap L D R f A z) :
    ∃ l, Manual L M rate ∅ i l (i+l.length) ∧ covered l = lift f A ∧ l.length ≤ A.length ∧ Internal D f l := by
  obtain ⟨S,Q,W,H,j,le,pre,tr,en⟩ := s
  have rd : ReadLog L f (Q++W) := by
    intro v e a
    obtain ⟨b,x,y,k,m,o⟩ := en v e a
    rw [← k] at b o
    exact ⟨x,y,k,m,law.read x y b o⟩
  have a := (Flow.start law.parent).prune pre (rd.split.1.log h.ord)
  obtain ⟨l,b,m,int,_⟩ := trace_internal c h (fun e => ex.mass e.val) tr
    (u.pays ex (le.trans cnt)) a rd.split.2 law.skip nd (Z:=∅) (by simp)
    (fun e he => by simp at he)
  exact ⟨l,b.length ▸ b,m,by have := b.length; omega,int⟩

end Replay

end
end CoulombR3.Section3.Coordinates
