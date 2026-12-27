import NewtonI.Concentration.Cells

/-! The first moment of the discrepancy and the induced integration error. -/
open Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace NewtonI.Concentration
noncomputable section
set_option maxHeartbeats 600000

variable {X M : Type*} [MeasurableSpace X] [Fintype M] [MeasurableSpace M]
    [MeasurableSingletonClass M] (μ : Measure X) [IsProbabilityMeasure μ]
    {n : ℕ} (q : X → M)

theorem deviation_mean (hn : 0 < n) (hq : Measurable q) :
    (∫ x, deviation μ q x ∂product μ n)^2 ≤ (Fintype.card M:ℝ)/n := by
  let g (a : M) (x : Fin n → X) := |avg (hit q a) x - mass μ q a|
  have hi (a : M) : Integrable (g a) (product μ n) :=
    ((avg_int n (hit_int μ q hq a)).sub (integrable_const _)).abs
  have hv (a : M) : (∫ x, g a x ∂product μ n)^2 ≤ mass μ q a / n := by
    have hh := avg_l2 n (hit_l2 μ q hq a)
    have hg : MemLp (g a) 2 (product μ n) := (hh.sub (memLp_const _)).norm
    apply (sq_mean_le hg).trans
    simpa only [g, mass, sq_abs,hit_sq] using
      avg_centered hn (hit_meas q hq a) (hit_l2 μ q hq a)
  change (∫ x, ∑ a, g a x ∂product μ n)^2 ≤ _
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : M => (1:ℝ))
    (fun a => ∫ x, g a x ∂product μ n)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hv i))
    (Nat.cast_nonneg _)).trans_eq
  rw [← Finset.sum_div,mass_sum μ q hq]; ring

omit [MeasurableSpace X] [MeasurableSpace M] [MeasurableSingletonClass M] in
lemma expand (w : M → ℝ) (x : X) : w (q x) = ∑ a, w a * hit q a x := by simp [hit]
omit [MeasurableSpace X] [MeasurableSpace M] [MeasurableSingletonClass M] in
lemma expand_avg (w : M → ℝ) (x : Fin n → X) :
    avg (w ∘ q) x = ∑ a, w a * avg (hit q a) x := by
  simp only [avg,comp_apply,expand q w,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
  rw [Finset.sum_comm]

omit [MeasurableSpace M] [MeasurableSingletonClass M] [IsProbabilityMeasure μ] in
lemma expand_integral_raw (w : M → ℝ) (hi : ∀ a, Integrable (hit q a) μ) :
    (∫ x, w (q x) ∂μ) = ∑ a, w a * mass μ q a := by
  simp_rw [expand q w]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
  simp only [integral_const_mul,mass]

theorem pairing (hq : Measurable q) {w : M → ℝ} {c : ℝ} (hw : ∀ a, |w a| ≤ c)
    (x : Fin n → X) :
    |avg (w ∘ q) x - ∫ y, w (q y) ∂μ| ≤ c * deviation μ q x := by
  rw [expand_avg, expand_integral_raw μ q w (hit_int μ q hq),← Finset.sum_sub_distrib,
    deviation,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (hw a) (abs_nonneg _)

end
end NewtonI.Concentration
