import CoulombR3.Section3.CoordinatesDet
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
lemma sum_eval {ι : Type} (S : Finset ι) (g : ι → Force a V) (i : V) (t : Seg a) (x : State n) :
    (∑ e ∈ S, g e) i t x = ∑ e ∈ S, g e i t x := by
  rw [Finset.sum_apply,sum_apply,sum_apply]

open Sync Reduction.Blocks PinMoment
variable {P Q : GroupSystem n}
namespace Twin
variable (T : Twin P Q) {t : Seg (duration P Q)}
  {M : SimpleGraph V} {L : Layout V} {d : V → ℕ}

def pile (S : Finset (Sym2 V)) := ∑ e ∈ S, T.term e

lemma pile_acc (S : Finset (Sym2 V)) : Accelerations (T.pile S) := by
  intro i t v
  rw [pile,sum_eval]
  exact Finset.sum_eq_zero (fun e _ => T.term_acc e i t v)

lemma term_left (i j : V) (x : State n) :
    T.term s(i,j) i t x = T.block i j t (diff x i j) := by
  rw [T.term_mk,pair_val]
  by_cases h : i = j
  · subst j; simp [diff]
  simp [h]

lemma term_other {i : V} {e : Sym2 V} (h : ∀ j, s(i,j) ≠ e) (x : State n) :
    T.term e i t x = 0 := by
  induction e using Sym2.inductionOn with
  | _ p q =>
    have a : i ≠ p := by rintro rfl; exact h q rfl
    have b : i ≠ q := by rintro rfl; exact h p Sym2.eq_swap
    simp [T.term_mk,pair_val,a,b]

lemma term_row (i : V) (e : Sym2 V) (x : State n) :
    T.term e i t x = ∑ j : V, if s(i,j) = e then T.block i j t (diff x i j) else 0 := by
  by_cases h : ∃ j, s(i,j) = e
  · obtain ⟨j,rfl⟩ := h
    rw [T.term_left,Finset.sum_eq_single j,ite_eq_left rfl]
    · intro k _ n
      exact ite_eq_right (fun b => n (by rcases Sym2.eq_iff.mp b with d | d <;> grind))
    simp
  push Not at h
  rw [T.term_other h]
  simp [h]

lemma pile_val (i : V) (S : Finset (Sym2 V)) (x : State n) :
    T.pile S i t x = ∑ j : V, if s(i,j) ∈ S then T.block i j t (diff x i j) else 0 := by
  rw [pile,sum_eval]
  simp_rw [term_row]
  rw [Finset.sum_comm]
  simp

lemma pile_union (S R : Finset (Sym2 V)) (h : Disjoint S R) :
    T.pile (S ∪ R) = T.pile S + T.pile R := Finset.sum_union h
end Twin

end
end CoulombR3.Section3.Coordinates
