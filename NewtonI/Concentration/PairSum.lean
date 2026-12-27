import NewtonI.Concentration.Covariance

/-! V-statistic with zero diagonal, normalized as in the Newtonian
potential. We keep the finite-size bias. -/
open Set Function MeasureTheory ProbabilityTheory
open scoped Classical
namespace NewtonI.Concentration
noncomputable section
set_option maxHeartbeats 900000
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {n : ℕ} {M : ℝ} {F : X × X → ℝ}

def U (F : X × X → ℝ) (x : Fin n → X) :=
  (∑ a : Fin n × Fin n, contribution F a) x * (1/(2*(n:ℝ)^2))

namespace Kernel
variable (h : Kernel μ F M)
include h

lemma row_bound (a : Fin n × Fin n) :
    ∑ b : Fin n × Fin n, covariance (contribution F a) (contribution F b) (product μ n)
      ≤ 4*n*M := by
  obtain ⟨i,j⟩ := a
  rw [Fintype.sum_prod_type]
  let g (a b : Fin n) := if a = b then M else 0
  have hm (a b : Fin n) : 0 ≤ g a b := by unfold g; split; exact h.pos; exact le_rfl
  have hu (k l : Fin n) :
      covariance (contribution F (i,j)) (contribution F (k,l)) (product μ n) ≤
        (g i k+g i l)+(g j k+g j l) := by
    by_cases hh : i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l
    · rw [h.cov_zero i j k l hh.1 hh.2.1 hh.2.2.1 hh.2.2.2]
      exact add_nonneg (add_nonneg (hm _ _) (hm _ _)) (add_nonneg (hm _ _) (hm _ _))
    apply (h.cov_bound (i,j) (k,l)).trans
    have hz := h.pos
    unfold g
    split_ifs <;> first | linarith | tauto
  apply (Finset.sum_le_sum (s:=Finset.univ)
    (fun k _ => Finset.sum_le_sum (s:=Finset.univ) (fun l _ => hu k l))).trans_eq
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum]
  simp [g]; ring

lemma U_l2 (n : ℕ) : MemLp (U F) 2 (product μ n) :=
  (memLp_finsetSum' _ (fun a _ => h.section_int a)).mul_const _

theorem U_variance (hn : 0 < n) : variance (U F) (product μ n) ≤ M/n := by
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => h.row_bound (n:=n) a)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul] at hs
  unfold U
  rw [variance_mul_const,variance_sum h.section_int]
  apply (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans_eq
  have hp : 0 < (n:ℝ) := by positivity
  field_simp
  ring

lemma total_mean (n : ℕ) :
    (∫ x, (∑ a : Fin n × Fin n, contribution F a) x ∂product μ n) =
      n*((n:ℝ)-1)*(∫ p, F p ∂μ.prod μ) := by
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ (fun a _ => (h.section_int a).integrable (by norm_num))]
  simp_rw [h.section_mean]
  rw [Fintype.sum_prod_type]
  have he (i j : Fin n) (c : ℝ) :
      (if i=j then 0 else c) = c - (if i=j then c else 0) := by split <;> simp
  simp_rw [he]
  simp [Finset.sum_sub_distrib]; ring

theorem U_mean (hn : 0 < n) :
    (∫ x, U F x ∂product μ n) = (1-1/(n:ℝ))*((1/2:ℝ)*(∫ p, F p ∂μ.prod μ)) := by
  unfold U
  rw [integral_mul_const,h.total_mean]
  have hp : 0 < (n:ℝ) := by positivity
  field_simp

end Kernel
end
end NewtonI.Concentration
