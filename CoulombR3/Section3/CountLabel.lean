import CoulombR3.Section3.CountFees
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Counting
open Section1 Section2 SimpleGraph
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {m h n : ℕ} {z U : ℝ}


variable {N : ℕ} {C M : ℝ}

def groups (N n : ℕ) := (Finset.univ : Finset (Fin N)).powersetCard n

lemma groups_card (N n : ℕ) : (groups N n).card = N.choose n := by
  simp [groups,Finset.card_powersetCard]

lemma treeMass_nonneg (V : Type) [Fintype V] (m : ℕ) (U : ℝ) :
    0 ≤ treeMass V m U :=
  Finset.sum_nonneg fun _ _ => prob_nonneg _ _ _

/-- The same convention for every labelled vertex subset, including singletons.
The factor N in N^(1-n) is included in the overall exponent M. -/
lemma vertex_sets (hN : 0 < N) (hc : 0 ≤ C)
    (f : Finset (Fin N) → Trees V → ℝ)
    (paid : ∀ s ∈ groups N (Fintype.card V), ∀ t : Trees V,
      f s t ≤ (N:ℝ)^M * (C / N)^Fintype.card V * prob t.val m U) :
    (∑ s ∈ groups N (Fintype.card V), ∑ t, f s t) ≤
      (N:ℝ)^M * (C^Fintype.card V / (Fintype.card V).factorial * treeMass V m U) := by
  let n := Fintype.card V
  have nn := treeMass_nonneg V m U
  calc
    _ ≤ ∑ _s ∈ groups N n, (N:ℝ)^M * (C / N)^n * treeMass V m U := by
      apply Finset.sum_le_sum
      intro s hs
      rw [treeMass,Finset.mul_sum]
      exact Finset.sum_le_sum (fun t _ => paid s hs t)
    _ = (N.choose n:ℝ) * ((N:ℝ)^M * (C / N)^n * treeMass V m U) := by
      rw [Finset.sum_const,nsmul_eq_mul,groups_card]
    _ ≤ ((N:ℝ)^n / n.factorial) * ((N:ℝ)^M * (C / N)^n * treeMass V m U) :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div _ _) (by positivity)
    _ = _ := by
      change _ = (N:ℝ)^M * (C^n / n.factorial * treeMass V m U)
      rw [div_pow]; field_simp

/-- Each summand uses its actual set of labels, tree and tag assignment. -/
def allGroups (N m : ℕ) (U : ℝ) (V : Type) [Fintype V]
    (f : Finset (Fin N) → (t : Trees V) → Tags t.val m → ℝ) :=
  ∑ s ∈ groups N (Fintype.card V), ∑ t : Trees V, ∑ a ∈ feasible t.1 m U, f s t a

lemma allGroups_le (hN : 0 < N) (_hm : 0 < m) (hc : 0 ≤ C)
    (f : Finset (Fin N) → (t : Trees V) → Tags t.val m → ℝ)
    (paid : ∀ s ∈ groups N (Fintype.card V), ∀ t : Trees V, ∀ a ∈ feasible t.1 m U,
      f s t a ≤ (N:ℝ)^M * (C / N)^Fintype.card V / (m:ℝ)^t.1.edgeFinset.card) :
    allGroups N m U V f ≤
      (N:ℝ)^M * (C^Fintype.card V / (Fintype.card V).factorial * treeMass V m U) := by
  apply vertex_sets hN hc
  intro s hs t
  have b := Finset.sum_le_sum (s:=feasible t.1 m U) (paid s hs t)
  refine b.trans (le_of_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,prob,tags_card,Nat.cast_pow]
  ring

def Pays (N m : ℕ) (C U M : ℝ) (I : ℕ → ℝ) (S : Finset ℕ) :=
  ∀ n ∈ S, I n ≤ (N:ℝ)^M * (C^n / n.factorial * sizeMass m n U)

end
end CoulombR3.Section3.Counting
