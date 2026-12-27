import NewtonI.Start.Envelope
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartRecords.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


def sizeFee (k : ℕ) (P : ℝ) (j : ℕ) :=
  (j:ℝ)^j * (2*((j:ℝ)+1)^2)^k * P^(j-1)

lemma sizeFee_nn (k : ℕ) (j : ℕ) {P : ℝ} (hp : 0 ≤ P) : 0 ≤ sizeFee k P j := by
  unfold sizeFee
  positivity

lemma list_card (j : ℕ) (k : ℕ) :
    ((j+1).choose 2 + 1)^k ≤ (2 * (j + 1)^2)^k := by
  apply Nat.pow_le_pow_left
  have t : (j+1).choose 2 ≤ (j+1)^2 := Nat.choose_le_pow _ _
  have a : 0 < (j+1)^2 := by positivity
  omega

lemma one_group (s : Set V) (k : ℕ) {P : ℝ} (hp : 0 ≤ P) :
    (∑ _u : Trees s × Listing s k, P^(Fintype.card s - 1)) ≤ sizeFee k P (Fintype.card s) := by
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,sizeFee]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h : Fintype.card (Trees s) ≤ Fintype.card s ^ Fintype.card s := by
    exact (Fintype.card_le_of_injective (fun t : Trees s => up t.2)
      (fun t u e => Subtype.ext (same_parent t.2 u.2 (center t.2) (center u.2) e))).trans
        Fintype.card_fun.le
  unfold Listing
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Sym2.card]
  exact_mod_cast Nat.mul_le_mul h (list_card (Fintype.card s) k)

lemma groups_exact (V : Type) [Fintype V] (f : ℕ → ℝ) :
    (∑ s : Set V, f (Fintype.card s)) =
      ∑ i ∈ Finset.range (Fintype.card V + 1), ((Fintype.card V).choose i:ℝ) * f i := by
  have eq : (∑ s : Set V, f (Fintype.card s)) = ∑ s : Finset V, f s.card := by
    apply Fintype.sum_equiv Fintype.finsetEquivSet.symm
    intro s
    simp
  rw [eq,←Finset.powerset_univ,Finset.sum_powerset,Finset.card_univ]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_powersetCard,Finset.card_univ,nsmul_eq_mul]

lemma count_records (V : Type) [Fintype V] (k : ℕ) {P : ℝ} (hp : 0 ≤ P) :
    ∑ p : Record V k, P^(Fintype.card p.1 - 1) ≤
      ∑ i ∈ Finset.range (Fintype.card V + 1), ((Fintype.card V).choose i:ℝ) * sizeFee k P i := by
  rw [Fintype.sum_sigma,←groups_exact V (sizeFee k P)]
  exact Finset.sum_le_sum fun s _ => one_group s k hp

end
end NewtonI.Start
