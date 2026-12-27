import NewtonI.Concentration.Average

/-! Pair kernels with finite second moment. A shared label costs at
most one moment, using nonnegativity instead of a fourth moment. -/
open Set Function MeasureTheory ProbabilityTheory
open scoped Classical
namespace NewtonI.Concentration
noncomputable section
set_option maxHeartbeats 750000
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {n : ℕ} {M : ℝ}

lemma cov_le {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h₁ : ∀ x, 0 ≤ f x) (h₂ : ∀ x, 0 ≤ g x)
    (h₃ : (∫ x, f x^2 ∂μ) ≤ M) (h₄ : (∫ x, g x^2 ∂μ) ≤ M) :
    covariance f g μ ≤ M := by
  rw [covariance_eq_sub hf hg]
  apply (sub_le_self _ (mul_nonneg (integral_nonneg h₁) (integral_nonneg h₂))).trans
  have hi : Integrable (fun x => (f x^2 + g x^2)/2) μ :=
    (hf.integrable_sq.add hg.integrable_sq).div_const 2
  apply (integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (h₁ x) (h₂ x)) hi
    (ae_of_all _ fun x => by change f x * g x ≤ _; nlinarith [sq_nonneg (f x - g x)])).trans
  rw [integral_div,integral_add hf.integrable_sq hg.integrable_sq]
  linarith

def sectionPair (i j : Fin n) (x : Fin n → X) := (x i,x j)
def contribution (F : X × X → ℝ) (a : Fin n × Fin n) := F ∘ sectionPair (X:=X) a.1 a.2

lemma section_meas (i j : Fin n) : Measurable (sectionPair (X:=X) i j) :=
  (measurable_pi_apply i).prodMk (measurable_pi_apply j)

lemma section_law (μ : Measure X) [IsProbabilityMeasure μ] {i j : Fin n} (hij : i ≠ j) :
    MeasurePreserving (sectionPair i j) (product μ n) (μ.prod μ) := by
  have hi := product_eval μ i
  have hj := product_eval μ j
  have hh := (product_indep μ n).indepFun hij
  refine ⟨section_meas _ _,?_⟩
  exact (hh.map_prod_eq_prod_map_map hi.measurable.aemeasurable hj.measurable.aemeasurable).trans
    (by rw [hi.map_eq,hj.map_eq])

structure Kernel (μ : Measure X) (F : X × X → ℝ) (M : ℝ) : Prop where
  meas : Measurable F
  zero : ∀ x, F (x,x) = 0
  nn : ∀ p, 0 ≤ F p
  int : MemLp F 2 (μ.prod μ)
  bound : (∫ p, F p^2 ∂μ.prod μ) ≤ M

namespace Kernel
variable {F : X × X → ℝ} (h : Kernel μ F M)
include h
omit [IsProbabilityMeasure μ] in
lemma pos : 0 ≤ M := (integral_nonneg (fun _ => sq_nonneg _)).trans h.bound

omit [IsProbabilityMeasure μ] in
lemma diagonal (i : Fin n) : contribution F (i,i) = 0 :=
  funext fun x => h.zero (x i)

lemma section_int (a : Fin n × Fin n) : MemLp (contribution F a) 2 (product μ n) := by
  obtain ⟨i,j⟩ := a
  by_cases he : i = j
  · subst j; rw [h.diagonal]; exact memLp_const (0:ℝ)
  exact h.int.comp_measurePreserving (section_law μ he)

lemma section_bound (a : Fin n × Fin n) :
    (∫ x, contribution F a x ^ 2 ∂product μ n) ≤ M := by
  obtain ⟨i,j⟩ := a
  by_cases he : i = j
  · subst j
    rw [h.diagonal]; simpa using h.pos
  have hl := section_law μ he
  have heq := integral_map (μ:=product μ n) hl.measurable.aemeasurable
    (h.meas.pow_const (2:ℕ)).aestronglyMeasurable
  rw [hl.map_eq] at heq
  exact heq.symm.trans_le h.bound

lemma section_mean (a : Fin n × Fin n) :
    (∫ x, contribution F a x ∂product μ n) = if a.1 = a.2 then 0 else ∫ z, F z ∂μ.prod μ := by
  obtain ⟨i,j⟩ := a
  by_cases he : i = j
  · subst j; simp [h.diagonal]
  have hl := section_law μ he
  have heq := integral_map (μ:=product μ n) hl.measurable.aemeasurable h.meas.aestronglyMeasurable
  rw [hl.map_eq] at heq
  simp only [he,ite_false]
  exact heq.symm

lemma cov_bound (a b : Fin n × Fin n) :
    covariance (contribution F a) (contribution F b) (product μ n) ≤ M :=
  cov_le (h.section_int a) (h.section_int b) (fun _ => h.nn _) (fun _ => h.nn _)
    (h.section_bound _) (h.section_bound _)

lemma cov_zero (i j k l : Fin n) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    covariance (contribution F (i,j)) (contribution F (k,l)) (product μ n) = 0 := by
  have hc := (product_indep μ n).indepFun_prodMk_prodMk (fun i => measurable_pi_apply i)
    i j k l hik hil hjk hjl
  have he : IndepFun (contribution F (i,j)) (contribution F (k,l)) (product μ n) :=
    hc.comp h.meas h.meas
  exact he.covariance_eq_zero (h.section_int (i,j)) (h.section_int (k,l))

end Kernel
end
end NewtonI.Concentration
