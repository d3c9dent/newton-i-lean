import NewtonI.Concentration.Bounds

/-! An observable on a single initial phase and its empirical average. -/
open Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace NewtonI.Concentration
noncomputable section
set_option maxHeartbeats 600000
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {n : ℕ} {f : X → ℝ}

def avg (f : X → ℝ) (x : Fin n → X) := (∑ i, f (x i)) / n
lemma avg_meas (n : ℕ) (h : Measurable f) :
    Measurable (avg (n:=n) f) :=
  (Finset.measurable_fun_sum _ fun i _ => h.comp (measurable_pi_apply i)).div_const _
omit [MeasurableSpace X] in
lemma avg_symm (σ : Equiv.Perm (Fin n)) (x : Fin n → X) :
    avg f (x ∘ σ) = avg f x := by
  unfold avg; rw [← Equiv.sum_comp σ (fun i => f (x i))]; rfl

lemma eval_integral (i : Fin n) (h : AEStronglyMeasurable f μ) :
    (∫ x, f (x i) ∂product μ n) = ∫ y, f y ∂μ := by
  have hi := product_eval μ i
  rw [← hi.map_eq] at h
  exact (integral_map hi.measurable.aemeasurable h).symm.trans (by rw [hi.map_eq])

lemma avg_int (n : ℕ) (h : Integrable f μ) :
    Integrable (avg f) (product μ n) :=
  (integrable_finsetSum _ fun i _ => ((product_eval μ i).integrable_comp h.1).mpr h).div_const _

lemma avg_mean (hn : 0 < n) (h : Integrable f μ) :
    (∫ x, avg f x ∂product μ n) = ∫ y, f y ∂μ := by
  have hp : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  unfold avg
  rw [integral_div,integral_finsetSum (f:=fun (i : Fin n) (x : Fin n → X) => f (x i)) Finset.univ (fun i _ => ((product_eval μ i).integrable_comp h.1).mpr h)]
  simp_rw [eval_integral _ h.1]
  simp; field_simp

lemma avg_l2 (n : ℕ) (h : MemLp f 2 μ) :
    MemLp (avg f) 2 (product μ n) := by
  have hsum : MemLp (fun x : Fin n → X => ∑ i, f (x i)) 2 (product μ n) :=
    memLp_finsetSum _ fun i _ => h.comp_measurePreserving (product_eval μ i)
  unfold avg
  simpa only [div_eq_mul_inv] using hsum.mul_const (n:ℝ)⁻¹

theorem avg_variance (hn : 0 < n) (hm : Measurable f) (h : MemLp f 2 μ) :
    variance (avg f) (product μ n) = variance f μ / n := by
  let F (i : Fin n) := fun x : Fin n → X => f (x i)
  have hF (i : Fin n) : MemLp (F i) 2 (product μ n) :=
    h.comp_measurePreserving (product_eval μ i)
  have hi : iIndepFun F (product μ n) := (product_indep μ n).comp (fun _ => f) (fun _ => hm)
  have hv (i : Fin n) : variance (F i) (product μ n) = variance f μ := by
    have he := product_eval μ i
    exact ((variance_map (X:=f) hm.aemeasurable he.measurable.aemeasurable).symm).trans
      (congrArg (variance f) he.map_eq)
  have hp : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have he : avg (n:=n) f = (fun x => (∑ i, F i) x * (n:ℝ)⁻¹) := by
    ext x; simp [avg,F,Finset.sum_apply,div_eq_mul_inv]
  rw [he,variance_mul_const,IndepFun.variance_sum (fun i _ => hF i)
    (fun _ _ _ _ hij => hi.indepFun hij)]
  simp_rw [hv]
  simp; field_simp

lemma avg_centered (hn : 0 < n) (hm : Measurable f) (h : MemLp f 2 μ) :
    (∫ x, (avg f x - ∫ y, f y ∂μ)^2 ∂product μ n) ≤ (∫ y, f y^2 ∂μ)/n := by
  have hh := avg_l2 n h
  rw [← avg_mean hn (h.integrable (by norm_num)),← variance_eq_integral hh.aemeasurable,
    avg_variance hn hm h]
  exact div_le_div_of_nonneg_right (variance_le_expectation_sq h.aestronglyMeasurable) (Nat.cast_nonneg _)

end
end NewtonI.Concentration
