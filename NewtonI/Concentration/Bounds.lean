import NewtonI.Laws.Errors

/-! Second moments and bounded oscillation under one integration.
All estimates are for the original probability measure. -/
open Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace NewtonI.Concentration
noncomputable section
set_option maxHeartbeats 600000
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : X → ℝ} {M c : ℝ}

lemma bounded (h : Measurable f) (hb : ∀ x, |f x| ≤ M) : MemLp f 2 μ :=
  MemLp.of_bound h.aestronglyMeasurable M (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)

lemma abs_mean_le (μ : Measure X) [IsProbabilityMeasure μ] (hb : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂μ| ≤ M := by
  apply abs_integral_le_integral_abs.trans
  simpa using integral_mono_of_nonneg (μ:=μ) (f:=fun x => |f x|)
    (ae_of_all _ fun _ => abs_nonneg _) (integrable_const M) (ae_of_all _ hb)

lemma mean_change (hf : Integrable f μ) (hg : Integrable g μ) (hb : ∀ x, |f x-g x| ≤ c) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ c := by
  rw [← integral_sub hf hg]
  exact abs_mean_le μ hb

lemma osc_variance (h : MemLp f 2 μ) (hc : ∀ x y, |f x - f y| ≤ c) :
    variance f μ ≤ c^2 := by
  rw [variance_eq_integral h.aemeasurable]
  have hb (x : X) : |f x - ∫ y, f y ∂μ| ≤ c := by
    simpa using mean_change (μ:=μ) (integrable_const (f x)) (h.integrable (by norm_num)) (hc x)
  simpa using integral_mono_of_nonneg (μ:=μ) (f:=fun x => (f x - ∫ y, f y ∂μ)^2)
    (ae_of_all _ fun _ => sq_nonneg _) (integrable_const (c^2))
    (ae_of_all _ fun x => by simpa using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)

lemma sq_mean_le (h : MemLp f 2 μ) : (∫ x, f x ∂μ)^2 ≤ ∫ x, f x ^ 2 ∂μ :=
  sub_nonneg.mp ((variance_nonneg _ _).trans_eq (variance_eq_sub h))

lemma abs_centered (h : MemLp f 2 μ) :
    (∫ x, |f x - ∫ y, f y ∂μ| ∂μ)^2 ≤ variance f μ := by
  rw [variance_eq_integral h.aemeasurable]
  simpa using sq_mean_le (h.sub (memLp_const (∫ x, f x ∂μ))).norm

lemma tail (h : MemLp f 2 μ) (hc : 0 < c) :
    μ.real {x | c ≤ |f x - ∫ y, f y ∂μ|} ≤ variance f μ / c^2 := by
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq h hc)).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))

lemma split_variance {F : X × Y → ℝ} (h : Measurable F) (hb : ∀ z, |F z| ≤ M)
    (hc : ∀ y x x', |F (x,y)-F (x',y)| ≤ c) :
    variance F (μ.prod ν) ≤ c^2 + variance (fun y => ∫ x, F (x,y) ∂μ) ν := by
  let G (y : Y) := ∫ x, F (x,y) ∂μ
  have hG : MemLp G 2 ν := bounded h.stronglyMeasurable.integral_prod_left'.measurable
    (fun y => abs_mean_le μ (fun x => hb (x,y)))
  have hF : MemLp F 2 (μ.prod ν) := bounded h hb
  have h₁ (y : Y) : (∫ x, F (x,y)^2 ∂μ) ≤ c^2 + G y ^ 2 := by
    have hh : MemLp (fun x => F (x,y)) 2 μ :=
      bounded (h.comp (measurable_id.prodMk measurable_const)) (fun x => hb (x,y))
    have hh' := osc_variance hh (hc y)
    rw [variance_eq_sub hh] at hh'
    exact sub_le_iff_le_add.mp hh'
  have h₂ := integral_mono_of_nonneg (μ:=ν)
    (ae_of_all _ (fun y => integral_nonneg (μ:=μ) (f:=fun x => F (x,y)^2) (fun _ => sq_nonneg _)))
    ((integrable_const (c^2)).add hG.integrable_sq) (ae_of_all _ h₁)
  rw [variance_eq_sub hF,variance_eq_sub hG]
  simp only [Pi.pow_apply]
  rw [integral_prod_symm _ hF.integrable_sq,integral_prod_symm _ (hF.integrable (by norm_num))]
  simp only [Pi.add_apply,integral_add (integrable_const (c^2)) hG.integrable_sq,
    integral_const,probReal_univ,one_smul] at h₂
  change _ ≤ c^2 + ((∫ y, G y^2 ∂ν) - (∫ y, G y ∂ν)^2)
  rw [← add_sub_assoc]
  exact sub_le_sub h₂ le_rfl

end
end NewtonI.Concentration
