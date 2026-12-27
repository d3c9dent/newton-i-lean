import CoulombR3.Section3.CoordinatesShort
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

structure Export (D U : SimpleGraph W) (f : W → V) (μ : Sym2 W → ℝ)
    (q : Sym2 W → ℝ → ℝ) (N : ℝ) (α : ℕ → ℝ) (k : ℕ) (rate : Rates V) : Prop where
  mass : ∀ e, μ e = rate.mass (Sym2.map f e)
  chord : ∀ (i : ℕ) (e : Sym2 W) (C : Finset (Sym2 W)) (he : e ∈ C),
    loopSet D C → rate.lo i < μ e →
    (∀ j ∈ C, j ≠ e → j ∈ U.edgeSet ∧ μ e ≤ μ j) →
    cycleSpan q C ⟨e,he⟩ * μ e ≤ N^(-(2*α i)) → C.card ≤ k → rate.chord i (Sym2.map f e)

variable {U : SimpleGraph W}

theorem Limits.pays (u : Limits D R μ q N δ g₀ k rate.lo rate.hi α β)
    (ex : Export D U f μ q N α k rate) (hj : j ≤ 2*g₀) :
    Pays none f rate μ (D:=D) (R:=R) (BatchSync D U q μ N α) j := by
  intro i hi B T link core ready tk _ _ pay e h
  obtain ⟨C,m,l,p,s⟩ := pay e h
  have a := (Finset.mem_sdiff.mp h).1
  exact ex.chord i _ C m l (ready.1 e a) (fun j h n => (p j h n).2) s
    (u.bound (hi.trans_le hj) link core ready a l m
      (fun j h n => edgeSet_mono (lift_mono tk) (p j h n).1))

structure RowMap (L : Layout V) (D R : SimpleGraph W) (f : W → V) (A : List (Sym2 W))
    (z : W → W) : Prop where
  parent : ∀ x p, L.parent (f x) = some p → ∃ y, f y = p ∧ D.Adj y x
  skip : Skipped L f A
  read : ∀ x y, (D.deleteEdges {e | e ∈ A}).Adj x y →
    ((D.deleteEdges {e | e ∈ A}).deleteEdges {s(x,y)}).Reachable (z y) x →
    L.parent (f y) = some (f x)

theorem Flow.start (p : ∀ x v, L.parent (f x) = some v → ∃ y, f y = v ∧ D.Adj y x) :
    Flow L f none (Finset.univ : Finset (Live D R)) := by
  intro x v _ u
  obtain ⟨y,eq,h⟩ := p _ _ u
  refine ⟨y,eq,?_⟩
  by_cases m : R.Adj y x
  · exact .inl m.symm.reachable
  exact .inr ⟨by simp,⟨s(y,x),h,m⟩,Finset.mem_univ _,rfl⟩

theorem of_sealed (c : Chart M f R none) (h : L.Rooted M d)
    (u : Limits D R μ q N δ g₀ k rate.lo rate.hi α β)
    (ex : Export D (D.deleteEdges {e | e ∈ A}) f μ q N α k rate)
    (s : Sealed D R μ q N rate.lo rate.hi α i A z)
    (nd : A.Nodup) (cnt : i+A.length ≤ 2*g₀)
    (law : RowMap L D R f A z) :
    ∃ l, Book L M rate ∅ i l (i+l.length) ∧ covered l = lift f A ∧ l.length ≤ A.length := by
  obtain ⟨S,Q,W,H,j,le,pre,tr,en⟩ := s
  have rd : ReadLog L f (Q++W) := by
    intro v e a
    obtain ⟨b,x,y,k,m,o⟩ := en v e a
    rw [← k] at b o
    exact ⟨x,y,k,m,law.read x y b o⟩
  have a := (Flow.start law.parent).prune pre (rd.split.1.log h.ord)
  obtain ⟨l,b,m,_⟩ := trace_book c h (fun e => ex.mass e.val) tr
    (u.pays ex (le.trans cnt)) a rd.split.2 law.skip nd (Z:=∅) (by simp)
    (fun e he => by simp at he)
  exact ⟨l,b.length ▸ b,m,by have := b.length; omega⟩

end Replay

end
end CoulombR3.Section3.Coordinates
