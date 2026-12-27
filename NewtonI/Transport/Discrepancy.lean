import NewtonI.Transport.Digits

/-! First and second moment estimates for the weighted sum of histogram
errors. The weights are squared mesh sizes. -/
open Set Function MeasureTheory ProbabilityTheory
open scoped Classical
open CoulombR3.Section1
namespace NewtonI.Transport
open Concentration
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000

lemma weights (J : ℕ) : ∑ k ∈ Finset.range J, w k ≤ 2 := by
  suffices h : ∑ k ∈ Finset.range J, w k ≤ 2-2*w J by linarith [w_pos J]
  induction J with
  | zero => simp [w]
  | succ J ih => rw [Finset.sum_range_succ,w_step]; linarith [w_pos J]

lemma weight_factor (k : ℕ) : w k * (8:ℝ)^(k+1) = 8*(2:ℝ)^k := by
  rw [w,pow_succ,show (8:ℝ) = 4*2 by norm_num,mul_pow]
  field_simp

variable (μ : Measure PhasePoint) [IsProbabilityMeasure μ] (R : ℝ)
    {n : ℕ} (J : ℕ)

def Z (x : Fin n → PhasePoint) :=
  ∑ k ∈ Finset.range J, w k * deviation μ (code R (k+1)) x

omit [IsProbabilityMeasure μ] in
lemma Z_meas (n : ℕ) : Measurable (Z (n:=n) μ R J) :=
  Finset.measurable_fun_sum _ fun _ _ => measurable_const.mul (deviation_meas μ _ n (code_meas _ _))

omit [IsProbabilityMeasure μ] in
lemma Z_symm (σ : Equiv.Perm (Fin n)) (x : Fin n → PhasePoint) :
    Z μ R J (x ∘ σ) = Z μ R J x := by simp only [Z,deviation_symm]

omit [IsProbabilityMeasure μ] in
lemma Z_nn (x : Fin n → PhasePoint) : 0 ≤ Z μ R J x :=
  Finset.sum_nonneg fun k _ => mul_nonneg (w_pos k).le (deviation_nn _ _ _)

lemma Z_bound (hn : 0 < n) (x : Fin n → PhasePoint) : |Z μ R J x| ≤ 4 := by
  rw [abs_of_nonneg (Z_nn _ _ _ _)]
  apply (Finset.sum_le_sum (s:=Finset.range J) (g:=fun k => w k * 2) ?_).trans
  · rw [← Finset.sum_mul]; linarith [weights J]
  intro k _
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (deviation_bound μ _ hn (code_meas _ _) x)) (w_pos k).le

omit [IsProbabilityMeasure μ] in
lemma Z_change (n : ℕ) : Change (Z (n:=n) μ R J) (4/n) := by
  intro i x y h
  unfold Z
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (g:=fun k => w k * (2/(n:ℝ))) ?_).trans
  · rw [← Finset.sum_mul,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [weights J]) (Nat.cast_nonneg _)
  intro k _
  rw [← mul_sub,abs_mul,abs_of_pos (w_pos k)]
  exact mul_le_mul_of_nonneg_left (deviation_change μ _ n i x y h) (w_pos k).le

lemma Z_L2 (hn : 0 < n) : MemLp (Z μ R J) 2 (product μ n) :=
  bounded (Z_meas μ R J n) (Z_bound μ R J hn)

lemma Z_variance (hn : 0 < n) : variance (Z μ R J) (product μ n) ≤ 16/n := by
  apply (variance_change μ (Z_meas μ R J n) (Z_bound μ R J hn) (Z_change μ R J n)).trans_eq
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  field_simp
  ring

lemma discrepancy_mean (hn : 0 < n) (k : ℕ) :
    (∫ x, deviation μ (code R k) x ∂product μ n) ≤ (8:ℝ)^k/Real.sqrt n := by
  apply le_of_sq_le_sq _ (by positivity)
  apply (deviation_mean μ _ hn (code_meas R k)).trans_eq
  rw [div_pow,Real.sq_sqrt (by positivity),size,Nat.cast_pow,← pow_mul,mul_comm k 2,pow_mul]
  norm_num

lemma Z_mean (hn : 0 < n) :
    (∫ x, Z μ R J x ∂product μ n) ≤ 8*2^J/Real.sqrt n := by
  have hi (k : ℕ) : Integrable (deviation μ (code R (k+1))) (product μ n) :=
    (bounded (deviation_meas μ _ n (code_meas _ _)) (deviation_bound μ _ hn (code_meas _ _) ·)).integrable
      (by norm_num)
  unfold Z
  rw [integral_finsetSum _ (fun k _ => (hi k).const_mul (w k))]
  simp only [integral_const_mul]
  apply (Finset.sum_le_sum (g:=fun k => 8*2^k/Real.sqrt n) ?_).trans
  · rw [← Finset.sum_div,← Finset.mul_sum]
    have hh : ∑ k ∈ Finset.range J, (2:ℝ)^k = 2^J-1 := by
      induction J with
      | zero => simp
      | succ j ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
    rw [hh]
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  intro k _
  apply (mul_le_mul_of_nonneg_left (discrepancy_mean μ R hn (k+1)) (w_pos k).le).trans_eq
  rw [← mul_div_assoc,weight_factor]

end
end NewtonI.Transport
