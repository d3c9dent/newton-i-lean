import CoulombR3.Section3.CountTotal
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Counting
open Section1 Section2 SimpleGraph
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {m h n : ℕ} {z U : ℝ}


lemma choose_exponents {C τ : ℝ} (M b : ℝ) (hc : 0 < C) (ht : 0 < τ) :
    ∃ η z : ℝ, 0 < η ∧ η < 1 ∧ η*(M-b) < τ ∧ 1 < z ∧
        C^(1-η) * z^(-η) < 1 := by
  let η := τ / (|M-b| + τ + 1)
  have h : 0 < η := by unfold η; positivity
  have r : η < 1 := (div_lt_one (by positivity)).mpr (by linarith [abs_nonneg (M-b)])
  have p : η*(M-b) < τ := by
    unfold η
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    apply mul_lt_mul_of_pos_left _ ht
    linarith [le_abs_self (M-b)]
  let y := (1-η) * Real.log C
  let x := (|y|+1)/η
  have xp : 0 < x := by unfold x; positivity
  refine ⟨η,Real.exp x,h,r,p,Real.one_lt_exp_iff.mpr xp,?_⟩
  apply (Real.log_lt_log_iff (by positivity) one_pos).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow hc,
    Real.log_rpow (Real.exp_pos x),Real.log_exp,Real.log_one]
  have t : η*x = |y|+1 := by unfold x; field_simp
  change y + -η*x < 0
  linarith [le_abs_self y]

/-- All constants and tilting parameters are chosen before N,m and the graph sums. -/
theorem summation_rule {C D₀ τ : ℝ} (M b U : ℝ) (hc : 0 ≤ C) (hd : 0 < D₀) (ht : 0 < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N m : ℕ) (S : Finset ℕ) (I : ℕ → ℝ),
      0 < N → 0 < m → (∀ n ∈ S, n ≤ 101*m) → (∀ n ∈ S, 0 ≤ I n) →
      Pays N m C U M I S → (∀ n ∈ S, I n ≤ D₀^n * (N:ℝ)^b) →
      ∑ n ∈ S, I n ≤ K * (N:ℝ)^(b+τ) := by
  obtain ⟨η,z,he,he1,ex,hz,hq⟩ := choose_exponents M b hd ht
  have zp : 0 < z := by linarith
  let A := treeFee (z*C) U
  have ha : 0 < A := mul_pos (seriesFee_pos _ _) (by norm_num)
  let B := 1 / (1 - D₀^(1-η) * z^(-η))
  have hb : 0 < B := one_div_pos.mpr (sub_pos.mpr hq)
  refine ⟨A^η * B,by positivity,?_⟩
  intro N m S I hn hm hS nn paid bySize
  have t := paid.weighted hm hc hS zp.le
  let J := fun n => if n ∈ S then I n else 0
  let k := 101*m+1
  have jn (n : ℕ) (_ : n < k) : 0 ≤ J n := by
    unfold J; split
    next hs => exact nn n hs
    next => exact le_rfl
  have js (n : ℕ) (_ : n < k) : J n ≤ D₀^n * (N:ℝ)^b := by
    unfold J; split
    next hs => exact bySize n hs
    next => positivity
  have jw (n : ℕ) (_ : n < k) : z^n * J n ≤ A * (N:ℝ)^M := by
    unfold J; split
    next hs => exact (Finset.single_le_sum
      (f:=fun n => z^n * I n) (fun i hi => mul_nonneg (by positivity) (nn _ hi)) hs).trans t
    next => rw [mul_zero]; positivity
  have je : ∑ n ∈ S, I n = ∑ n ∈ Finset.range k, J n := by
    unfold J
    rw [←Finset.sum_filter]
    have q : (Finset.range k).filter (· ∈ S) = S := by
      ext n
      simp only [Finset.mem_filter,Finset.mem_range,and_iff_right_iff_imp]
      exact fun v => Nat.lt_succ_of_le (hS n v)
    rw [q]
  rw [je]
  refine (summation_rule_interpolation J hd ha zp (by positivity) he he1 jn js jw hq).trans ?_
  change A ^ η * _ * B ≤ _
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ N) (by linarith))
    (by positivity)

end
end CoulombR3.Section3.Counting
