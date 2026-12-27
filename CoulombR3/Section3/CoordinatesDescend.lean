import CoulombR3.Section3.CoordinatesRoots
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


variable {V : Set (Fin n)}

variable {L : Layout V} {ha : 0 ≤ a} {A : Path a (Op (State n))}
    {g h : Force a V} {P P' η η' X Y : ℝ}

open Reduction.Blocks
variable {M : SimpleGraph V} {i j : V} {t u : ℝ}

namespace Layout

variable {d : V → ℕ} {p q : V}

variable (o : L.Rooted M d) (fit : L.Fits a) (reg : (L.matrix ha A).det ≠ 0)
  (sa : Separate M A)
include o fit reg sa

theorem Rooted.descendant (hu : u ∈ Icc 0 a) (i : V) (x : R3)
    (ht : t ∈ Icc 0 a) (ne : L.column ha A u i x t j ≠ 0) :
    ∃ v, M.Reachable i v ∧ L.Below v j := by
  induction r : d j using Nat.strong_induction_on generalizing j t with
  | ind k ih =>
    by_cases e : M.Reachable j i
    · exact ⟨j,e.symm,Below.refl ..⟩
    have hs : L.anchor j ∈ Icc 0 a := ⟨le_max_right ..,fit j⟩
    have nz : ¬ Shut M j (L.column ha A u i x (L.anchor j)) := by
      intro z
      rw [without sa i j e u x hs ht hu] at ne
      exact ne (sa.zero_step z ha ht hs j .rfl)
    obtain ⟨q,p,hq,reach,path,par,n⟩ := o.predecessor fit reg u i x nz
    have y : d p < k := ((o.ord _ _ par).trans_le (o.height hq reach)).trans_eq r
    obtain ⟨v,w,f⟩ := ih (d p) y hs n rfl
    refine ⟨v,w,?_⟩
    rcases path with rfl|h
    · exact f.grow par
    exact (f.grow par).grow h

theorem Rooted.anchor_zero (hu : u ∈ Icc 0 a) (i : V) (x : R3) (r : M.Reachable i j) :
    Shut M j (L.column ha A u i x (L.anchor j)) := by
  by_contra ne
  obtain ⟨q,p,hq,reach,_,par,n⟩ := o.predecessor fit reg u i x ne
  have hs : L.anchor j ∈ Icc 0 a := ⟨le_max_right ..,fit j⟩
  obtain ⟨v,w,f⟩ := o.descendant fit reg sa hu i x hs n
  exact (o.ord _ _ par).not_ge ((o.height hq (reach.trans (r.symm.trans w))).trans (f.depth o.ord))

theorem Rooted.cross (hu : u ∈ Icc 0 a) (i : V) (x : R3) (r : M.Reachable i j)
    (ht : t ∈ Icc 0 a) :
    L.column ha A u i x t j = jumpSign (L.anchor j) t u • step ha A t u (fire i x) j :=
  entered sa i j _ _ ⟨le_max_right ..,fit j⟩ ht (o.anchor_zero fit reg sa hu i x r)

theorem Rooted.instant (hu : u ∈ Icc 0 a) (i : V) (x : R3) (r : M.Reachable i j) :
    pos j (L.column ha A u i x u) = 0 :=
  entry_position sa i j _ _ ⟨le_max_right ..,fit j⟩ hu (o.anchor_zero fit reg sa hu i x r)
end Layout

end
end CoulombR3.Section3.Coordinates
