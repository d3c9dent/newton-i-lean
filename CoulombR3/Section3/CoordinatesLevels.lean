import CoulombR3.Section3.CoordinatesRelay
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

def past (M : SimpleGraph V) (d : V → ℕ) (i : V) : Finset (Sym2 V) :=
  (edges M).filter (fun e => ∃ p q, s(p,q) = e ∧ d p ≤ d i)

def paired (M : SimpleGraph V) (i : V) := ∃ j, M.Adj i j

lemma past_mono (M : SimpleGraph V) (h : d i ≤ d j) : past M d i ⊆ past M d j := by
  intro e he
  obtain ⟨e,p,q,r,s⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨e,p,q,r,s.trans h⟩

lemma past_pos (d : V → ℕ) (h : paired M i) : 0 < (past M d i).card := by
  obtain ⟨j,m⟩ := h
  exact Finset.card_pos.mpr ⟨s(i,j),Finset.mem_filter.mpr ⟨edges_iff.mpr m,i,j,rfl,le_rfl⟩⟩

lemma Rooted.past_lt (o : L.Rooted M d) (h : paired M j) (hq : L.Head M q)
    (c : M.Reachable q j) (a : L.parent q = some p) : (past M d p).card < (past M d j).card := by
  have lt := o.ord _ _ a
  apply Finset.card_lt_card
  refine ⟨past_mono _ (lt.le.trans (o.height hq c)),?_⟩
  intro incl
  obtain ⟨k,f⟩ := h
  have m : s(j,k) ∈ past M d j := Finset.mem_filter.mpr ⟨edges_iff.mpr f,j,k,rfl,le_rfl⟩
  obtain ⟨_,x,y,e,w⟩ := Finset.mem_filter.mp (incl m)
  have r : M.Reachable q x := by
    rcases Sym2.eq_iff.mp e with b|b
    · rw [b.1]; exact c
    rw [b.1]; exact c.trans f.reachable
  exact lt.not_ge ((o.height hq r).trans w)

lemma full_past (M : SimpleGraph V) (d : V → ℕ) (i : V) :
    (past M d i).card ≤ (edges M).card :=
  Finset.card_le_card (Finset.filter_subset ..)
end Layout

end
end CoulombR3.Section3.Coordinates
