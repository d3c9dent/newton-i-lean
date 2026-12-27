import CoulombR3.Section3.PinsTable
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2300000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}



variable {V : Type} [Fintype V] {G : SimpleGraph V} {m g : ℕ}
  {F : Finset (Sym2 V)} {ν : ℕ → ℝ}

def upper (N : ℝ) (ν : ℕ → ℝ) (i : ℕ) := N^(-(1/3:ℝ)+ν i)

def Slots (g : ℕ) (ν : ℕ → ℝ) (d : ℝ) :=
  0 < d ∧ d < ν (g+1)/100000 ∧ ∀ i ≤ g, ν (i+1) < ν i

theorem Slots.le {d : ℝ} (s : Slots g ν d) {i j : ℕ} (a : i ≤ j) (b : j ≤ g+1) :
    ν j ≤ ν i := by
  induction j, a using Nat.le_induction with
  | base => exact le_rfl
  | succ j ij ih => exact (s.2.2 j (by omega)).le.trans (ih (by omega))

theorem Slots.d_lt {d : ℝ} (s : Slots g ν d) {i : ℕ} (a : i ≤ g+1) : d < ν i := by
  have := s.le a le_rfl
  linarith [s.1,s.2.1]

theorem Slots.mono {d N : ℝ} (s : Slots g ν d) (hn : 1 ≤ N) {i j : ℕ}
    (a : i ≤ j) (b : j ≤ g+1) : upper N ν j ≤ upper N ν i :=
  Real.rpow_le_rpow_of_exponent_le hn (add_le_add le_rfl (s.le a b))

def Gap (H : G.Subgraph) (q : Sym2 V → ℝ) (N : ℝ) (ν : ℕ → ℝ) (i : ℕ) :=
  ∀ e ∈ H.edgeSet, q e ≤ upper N ν (i+1) ∨ upper N ν i ≤ q e

lemma distinguished_small (X : ConnStampedSubgraph G (Fin m)) (rk : stampedRank F X.1 < g) :
    (X.1.sub.edgeSet ∩ (F : Set (Sym2 V))).ncard < g := by
  rw [stampedRank_eq_cycleRank_add F X] at rk
  exact lt_of_le_of_lt (Nat.le_add_left _ _) rk

theorem gap_exists (H : G.Subgraph) {N d : ℝ} (hn : 1 ≤ N)
    (q : Sym2 V → ℝ) (s : Slots g ν d)
    (top : ∀ e ∈ H.edgeSet, q e ≤ upper N ν 0 → e ∈ F)
    (small : (H.edgeSet ∩ (F : Set (Sym2 V))).ncard < g) :
    ∃ i ≤ g, Gap H q N ν i := by
  by_contra! h
  have hit (i : ℕ) (hi : i < g+1) :
      ∃ e ∈ H.edgeSet, upper N ν (i+1) < q e ∧ q e < upper N ν i := by
    have x := h i (by omega)
    unfold Gap at x
    push Not at x
    exact x
  have _ : Nonempty (Sym2 V) := ⟨(hit 0 (by omega)).choose⟩
  choose! pick mem low high using hit
  let S := H.edgeSet ∩ (F : Set (Sym2 V))
  have anti (i j : ℕ) (hij : i < j) (hj : j < g+1) : q (pick j) < q (pick i) :=
    (high j hj).trans_le ((s.mono hn (show i+1 ≤ j by omega) hj.le).trans (low i (by omega)).le)
  have card : (Finset.range (g+1)).card ≤ (Set.toFinite S).toFinset.card := by
    apply Finset.card_le_card_of_injOn pick
    · intro i hi
      have a := Finset.mem_range.mp hi
      exact (Set.Finite.mem_toFinset _).mpr ⟨mem i a, top _ (mem i a)
        ((high i a).le.trans (s.mono hn (Nat.zero_le i) a.le))⟩
    intro i hi j hj eq
    rcases lt_trichotomy i j with lt|r|gt
    · exact False.elim ((anti _ _ lt (Finset.mem_range.mp hj)).ne (congrArg q eq.symm))
    · exact r
    exact False.elim ((anti _ _ gt (Finset.mem_range.mp hi)).ne (congrArg q eq))
  rw [Finset.card_range,← Set.ncard_eq_toFinset_card] at card
  exact (not_le.mpr small) ((Nat.le_succ g).trans card)


end
end CoulombR3.Section3.Pins
