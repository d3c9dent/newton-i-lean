import CoulombR3.Section3.CountLabel
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Counting
open Section1 Section2 SimpleGraph
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {m h n : ℕ} {z U : ℝ}


variable {N : ℕ} {C M : ℝ} {S : Finset ℕ} {I : ℕ → ℝ}

structure Ledger (N m : ℕ) (C U M : ℝ) (V : Type) [Fintype V] where
  amount : Finset (Fin N) → (t : Trees V) → Tags t.val m → ℝ
  estimate : ∀ s ∈ groups N (Fintype.card V), ∀ t : Trees V, ∀ a ∈ feasible t.1 m U,
      amount s t a ≤ (N:ℝ)^M * (C / N)^Fintype.card V / (m:ℝ)^t.1.edgeFinset.card

def Ledger.value (l : Ledger N m C U M V) := allGroups N m U V l.amount

lemma Ledger.bound (l : Ledger N m C U M V) (hN : 0 < N) (hm : 0 < m) (hc : 0 ≤ C) :
    l.value ≤ (N:ℝ)^M * (C^Fintype.card V / (Fintype.card V).factorial * treeMass V m U) :=
  allGroups_le hN hm hc _ l.estimate

lemma ledger_pays (hN : 0 < N) (hm : 0 < m) (hc : 0 ≤ C)
    (charges : ∀ n ∈ S, ∃ l : Ledger N m C U M (Fin n), I n ≤ l.value) :
    Pays N m C U M I S := by
  intro n hn
  obtain ⟨l,v⟩ := charges n hn
  have h := l.bound hN hm hc
  rw [Fintype.card_fin] at h
  exact v.trans h

theorem Pays.weighted (paid : Pays N m C U M I S) (hm : 0 < m) (hc : 0 ≤ C)
    (hS : ∀ n ∈ S, n ≤ 101*m) (hz : 0 ≤ z) :
    ∑ n ∈ S, z^n * I n ≤ treeFee (z*C) U * (N:ℝ)^M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (treesum hm (mul_nonneg hz hc) S hS U)
    (by positivity : 0 ≤ (N:ℝ)^M))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n hn
  refine (mul_le_mul_of_nonneg_left (paid n hn) (pow_nonneg hz n)).trans (le_of_eq ?_)
  rw [mul_pow]
  ring

theorem Pays.tail (paid : Pays N m C U M I S) (hN : 0 < N) (hm : 0 < m) (hc : 0 ≤ C)
    (hS : ∀ n ∈ S, n ≤ 101*m) (nn : ∀ n ∈ S, 0 ≤ I n)
    {κ : ℝ} (hk : 0 < κ) (P : ℝ) :
    ∑ n ∈ S.filter (fun n : ℕ => κ * Real.log N / 2 ≤ (n : ℝ)), I n ≤
      treeFee (Real.exp ((|M + P|+1) * 2 / κ) * C) U * (N:ℝ)^(-P) := by
  have hz : 1 < Real.exp ((|M + P|+1) * 2 / κ) :=
    Real.one_lt_exp_iff.mpr (by positivity)
  apply bigtreetail_bound S _ I hz (by positivity) (Finset.filter_subset _ _)
    nn (paid.weighted hm hc hS (by linarith : 0 ≤ Real.exp ((|M + P|+1) * 2 / κ)))
    (fun _ hn => (Finset.mem_filter.mp hn).2)
  · rw [Real.log_exp]
    have e : κ/2 * ((|M+P|+1)*2/κ) = |M+P| + 1 := by field_simp
    rw [e]
    linarith [le_abs_self (M+P)]
  · exact Real.log_nonneg (by exact_mod_cast hN)

end
end CoulombR3.Section3.Counting
