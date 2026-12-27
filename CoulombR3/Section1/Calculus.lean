import Mathlib
import CoulombR3.Section1.Defs

/-!
# Section 1.1: Calculus and Geometric Helpers

Helper lemmas for Section 1.1:
- Product rule (integration by parts) for functions given as `intervalIntegral`s of integrable
  functions, proved via Fubini without requiring pointwise or a.e. differentiability.
- `C¹` integral identities for `‖d‖⁻¹` and `n = ‖d‖⁻¹ • d`.
- IVT-based oscillation partition of a compact interval.
- 1D diametral-line gap-cutting partition (`exists_gap_partition`).
- Monotone crossing interval and inverse-square impulse bound (`crossing_interval_and_impulse`).
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section1

/-! ### Product rule for integral-defined functions -/

/-- Scalar integration by parts for functions equal to the indefinite integral of integrable
functions on `[a, b]`, proved via Fubini on `(a, b] × (a, b]`. -/
lemma integral_mul_add_mul_of_integral {a b : ℝ} (hab : a ≤ b)
    {f g f' g' : ℝ → ℝ}
    (hf' : IntervalIntegrable f' volume a b)
    (hg' : IntervalIntegrable g' volume a b)
    (hf : ∀ t ∈ Icc a b, f t - f a = ∫ s in a..t, f' s)
    (hg : ∀ t ∈ Icc a b, g t - g a = ∫ s in a..t, g' s) :
    f b * g b - f a * g a = ∫ t in a..b, (f' t * g t + f t * g' t) := by
  have hf_int : IntegrableOn f' (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf'
  have hg_int : IntegrableOn g' (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg'
  set μ : Measure ℝ := volume.restrict (Ioc a b)
  have hf_intμ : Integrable f' μ := hf_int
  have hg_intμ : Integrable g' μ := hg_int
  have hprod : Integrable (fun p : ℝ × ℝ => f' p.1 * g' p.2) (μ.prod μ) :=
    hf_intμ.mul_prod hg_intμ
  let T₁ : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  let T₂ : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hT₁_meas : MeasurableSet T₁ := measurableSet_le measurable_fst measurable_snd
  have hT₂_meas : MeasurableSet T₂ := measurableSet_lt measurable_snd measurable_fst
  have hsplit : ∀ p : ℝ × ℝ,
      f' p.1 * g' p.2 = T₁.indicator (fun p => f' p.1 * g' p.2) p +
        T₂.indicator (fun p => f' p.1 * g' p.2) p := by
    intro p
    by_cases h : p.1 ≤ p.2
    · have h2 : ¬ p.2 < p.1 := not_lt.mpr h
      simp [T₁, T₂, h, h2]
    · have h2 : p.2 < p.1 := lt_of_not_ge h
      simp [T₁, T₂, h, h2]
  have hI1 : Integrable (T₁.indicator (fun p => f' p.1 * g' p.2)) (μ.prod μ) :=
    hprod.indicator hT₁_meas
  have hI2 : Integrable (T₂.indicator (fun p => f' p.1 * g' p.2)) (μ.prod μ) :=
    hprod.indicator hT₂_meas
  have hmul : (∫ s, f' s ∂μ) * (∫ t, g' t ∂μ) =
      ∫ p, f' p.1 * g' p.2 ∂(μ.prod μ) := by
    rw [← MeasureTheory.integral_prod_mul]
  have hsum : ∫ p, f' p.1 * g' p.2 ∂(μ.prod μ) =
      (∫ p, T₁.indicator (fun p => f' p.1 * g' p.2) p ∂(μ.prod μ)) +
      (∫ p, T₂.indicator (fun p => f' p.1 * g' p.2) p ∂(μ.prod μ)) := by
    rw [← integral_add hI1 hI2]
    exact integral_congr_ae (Filter.Eventually.of_forall hsplit)
  have hT1_inner : ∀ t ∈ Ioc a b,
      (∫ s, T₁.indicator (fun p => f' p.1 * g' p.2) (s, t) ∂μ) = (f t - f a) * g' t := by
    intro t ht
    have ht_icc : t ∈ Icc a b := Ioc_subset_Icc_self ht
    have hstep : ∀ s, T₁.indicator (fun p => f' p.1 * g' p.2) (s, t) =
        (Iic t).indicator (fun s => f' s * g' t) s := by
      intro s; by_cases hst : s ≤ t <;> simp [T₁, hst]
    simp_rw [hstep]
    rw [integral_indicator measurableSet_Iic]
    change ∫ s in Iic t, f' s * g' t ∂(volume.restrict (Ioc a b)) = (f t - f a) * g' t
    rw [Measure.restrict_restrict measurableSet_Iic]
    have hset : Iic t ∩ Ioc a b = Ioc a t := by
      ext s; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans ht.2⟩⟩
    rw [hset, integral_mul_const, ← intervalIntegral.integral_of_le ht.1.le, ← hf t ht_icc]
  have hT2_inner : ∀ s ∈ Ioc a b,
      (∫ t, T₂.indicator (fun p => f' p.1 * g' p.2) (s, t) ∂μ) = f' s * (g s - g a) := by
    intro s hs
    have hs_icc : s ∈ Icc a b := Ioc_subset_Icc_self hs
    have hstep : ∀ t, T₂.indicator (fun p => f' p.1 * g' p.2) (s, t) =
        (Iio s).indicator (fun t => f' s * g' t) t := by
      intro t; by_cases hts : t < s <;> simp [T₂, hts]
    simp_rw [hstep]
    rw [integral_indicator measurableSet_Iio]
    change ∫ t in Iio s, f' s * g' t ∂(volume.restrict (Ioc a b)) = f' s * (g s - g a)
    rw [Measure.restrict_restrict measurableSet_Iio]
    have hset : Iio s ∩ Ioc a b = Ioo a s := by
      ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.le.trans hs.2⟩⟩
    rw [hset, integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hs.1.le, ← hg s hs_icc]
  have hT1_eval :
      ∫ p, T₁.indicator (fun p => f' p.1 * g' p.2) p ∂(μ.prod μ) =
      ∫ t, (f t - f a) * g' t ∂μ := by
    rw [MeasureTheory.integral_prod_symm _ hI1]
    exact setIntegral_congr_fun measurableSet_Ioc hT1_inner
  have hT2_eval :
      ∫ p, T₂.indicator (fun p => f' p.1 * g' p.2) p ∂(μ.prod μ) =
      ∫ s, f' s * (g s - g a) ∂μ := by
    rw [MeasureTheory.integral_prod _ hI2]
    exact setIntegral_congr_fun measurableSet_Ioc hT2_inner
  have hfg'_int : Integrable (fun t => (f t - f a) * g' t) μ := by
    refine hI1.integral_prod_right.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hT1_inner t ht
  have hf'g_int : Integrable (fun s => f' s * (g s - g a)) μ := by
    refine hI2.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hT2_inner s hs
  have hfb : f b - f a = ∫ s, f' s ∂μ := by
    rw [hf b ⟨hab, le_rfl⟩, intervalIntegral.integral_of_le hab]
  have hgb : g b - g a = ∫ t, g' t ∂μ := by
    rw [hg b ⟨hab, le_rfl⟩, intervalIntegral.integral_of_le hab]
  have hprod_eq : (f b - f a) * (g b - g a) =
      (∫ t, (f t - f a) * g' t ∂μ) + (∫ t, f' t * (g t - g a) ∂μ) := by
    rw [hfb, hgb, hmul, hsum, hT1_eval, hT2_eval]
  have hlin1 : f a * (g b - g a) = ∫ t, f a * g' t ∂μ := by
    rw [hgb, integral_const_mul]
  have hlin2 : (f b - f a) * g a = ∫ t, f' t * g a ∂μ := by
    rw [hfb, integral_mul_const]
  have halg : f b * g b - f a * g a =
      (f b - f a) * (g b - g a) + f a * (g b - g a) + (f b - f a) * g a := by ring
  rw [halg, hprod_eq, hlin1, hlin2, intervalIntegral.integral_of_le hab]
  have h12_int : Integrable (fun t => (f t - f a) * g' t + f' t * (g t - g a)) μ :=
    hfg'_int.add hf'g_int
  have h123_int : Integrable
      (fun t => ((f t - f a) * g' t + f' t * (g t - g a)) + f a * g' t) μ :=
    h12_int.add (hg_intμ.const_mul (f a))
  have hadd1 : (∫ t, (f t - f a) * g' t ∂μ) + (∫ t, f' t * (g t - g a) ∂μ) =
      ∫ t, ((f t - f a) * g' t + f' t * (g t - g a)) ∂μ :=
    (integral_add hfg'_int hf'g_int).symm
  have hadd2 : (∫ t, ((f t - f a) * g' t + f' t * (g t - g a)) ∂μ) + (∫ t, f a * g' t ∂μ) =
      ∫ t, (((f t - f a) * g' t + f' t * (g t - g a)) + f a * g' t) ∂μ :=
    (integral_add h12_int (hg_intμ.const_mul (f a))).symm
  have hadd3 : (∫ t, (((f t - f a) * g' t + f' t * (g t - g a)) + f a * g' t) ∂μ) +
      (∫ t, f' t * g a ∂μ) =
      ∫ t, ((((f t - f a) * g' t + f' t * (g t - g a)) + f a * g' t) + f' t * g a) ∂μ :=
    (integral_add h123_int (hf_intμ.mul_const (g a))).symm
  change ((∫ t, (f t - f a) * g' t ∂μ) + ∫ t, f' t * (g t - g a) ∂μ) +
      (∫ t, f a * g' t ∂μ) + (∫ t, f' t * g a ∂μ) =
      ∫ t, (f' t * g t + f t * g' t) ∂μ
  rw [hadd1, hadd2, hadd3]
  congr 1
  funext t
  ring

/-- Helper: coordinate projection of an `IntervalIntegrable` `R3`-valued function is
`IntervalIntegrable`. -/
lemma intervalIntegrable_coord {a b : ℝ} (hab : a ≤ b) {f : ℝ → R3}
    (hf : IntervalIntegrable f volume a b) (m : Fin 3) :
    IntervalIntegrable (fun t => f t m) volume a b := by
  let proj : R3 →L[ℝ] ℝ := EuclideanSpace.proj m
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hf ⊢
  exact proj.integrable_comp hf

/-- Vector integration by parts in `R3` for functions equal to indefinite integrals of integrable
functions on `[a, b]`. -/
lemma inner_sub_inner_of_integral {a b : ℝ} (hab : a ≤ b)
    {f g f' g' : ℝ → R3}
    (hf' : IntervalIntegrable f' volume a b)
    (hg' : IntervalIntegrable g' volume a b)
    (hf : ∀ t ∈ Icc a b, f t - f a = ∫ s in a..t, f' s)
    (hg : ∀ t ∈ Icc a b, g t - g a = ∫ s in a..t, g' s) :
    inner ℝ (f b) (g b) - inner ℝ (f a) (g a) =
      ∫ t in a..b, (inner ℝ (f' t) (g t) + inner ℝ (f t) (g' t)) := by
  have hcoord : ∀ m : Fin 3,
      f b m * g b m - f a m * g a m =
        ∫ t in a..b, (f' t m * g t m + f t m * g' t m) := by
    intro m
    let proj : R3 →L[ℝ] ℝ := EuclideanSpace.proj m
    refine integral_mul_add_mul_of_integral hab
      (f := fun t => f t m) (g := fun t => g t m)
      (intervalIntegrable_coord hab hf' m) (intervalIntegrable_coord hab hg' m) ?_ ?_
    · intro t ht
      have h1 := congrArg proj (hf t ht)
      rw [map_sub, ← proj.intervalIntegral_comp_comm
        (hf'.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact ht)))] at h1
      exact h1
    · intro t ht
      have h1 := congrArg proj (hg t ht)
      rw [map_sub, ← proj.intervalIntegral_comp_comm
        (hg'.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact ht)))] at h1
      exact h1
  have hint_m : ∀ m : Fin 3,
      IntervalIntegrable (fun t => f' t m * g t m + f t m * g' t m) volume a b := by
    intro m
    let proj : R3 →L[ℝ] ℝ := EuclideanSpace.proj m
    have hf'_m := intervalIntegrable_coord hab hf' m
    have hg'_m := intervalIntegrable_coord hab hg' m
    have hf_cont : ContinuousOn (fun t => f t m) (Icc a b) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval' hf'_m left_mem_uIcc
      rw [uIcc_of_le hab] at h1
      refine ((continuousOn_const (c := f a m)).add h1).congr fun t ht => ?_
      have h2 := congrArg proj (hf t ht)
      rw [map_sub, ← proj.intervalIntegral_comp_comm
        (hf'.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact ht)))] at h2
      change f t m = f a m + ∫ s in a..t, f' s m
      linarith [show f t m - f a m = ∫ s in a..t, f' s m from h2]
    have hg_cont : ContinuousOn (fun t => g t m) (Icc a b) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval' hg'_m left_mem_uIcc
      rw [uIcc_of_le hab] at h1
      refine ((continuousOn_const (c := g a m)).add h1).congr fun t ht => ?_
      have h2 := congrArg proj (hg t ht)
      rw [map_sub, ← proj.intervalIntegral_comp_comm
        (hg'.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact ht)))] at h2
      change g t m = g a m + ∫ s in a..t, g' s m
      linarith [show g t m - g a m = ∫ s in a..t, g' s m from h2]
    have h1 : IntervalIntegrable (fun t => f' t m * g t m) volume a b := by
      have hg_u : ContinuousOn (fun t => g t m) (uIcc a b) := by rwa [uIcc_of_le hab]
      exact hf'_m.mul_continuousOn hg_u
    have h2 : IntervalIntegrable (fun t => f t m * g' t m) volume a b := by
      have hf_u : ContinuousOn (fun t => f t m) (uIcc a b) := by rwa [uIcc_of_le hab]
      exact hg'_m.continuousOn_mul hf_u
    exact h1.add h2
  have h_inner : ∀ x y : R3, inner ℝ x y = ∑ m : Fin 3, x m * y m := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  simp_rw [h_inner]
  simp only [Fin.sum_univ_three]
  have hadd01 := intervalIntegral.integral_add (hint_m 0) (hint_m 1)
  have hadd012 := intervalIntegral.integral_add ((hint_m 0).add (hint_m 1)) (hint_m 2)
  have hgoal :
      (f b 0 * g b 0 + f b 1 * g b 1 + f b 2 * g b 2) -
      (f a 0 * g a 0 + f a 1 * g a 1 + f a 2 * g a 2) =
      (f b 0 * g b 0 - f a 0 * g a 0) + (f b 1 * g b 1 - f a 1 * g a 1) +
      (f b 2 * g b 2 - f a 2 * g a 2) := by ring
  rw [hgoal, hcoord 0, hcoord 1, hcoord 2, ← hadd01, ← hadd012]
  congr 1; funext t; ring

/-- Half-norm-squared integral identity for an integral-defined `R3`-valued function. -/
lemma half_norm_sq_sub_of_integral {a b : ℝ} (hab : a ≤ b)
    {u u' : ℝ → R3}
    (hu' : IntervalIntegrable u' volume a b)
    (hu : ∀ t ∈ Icc a b, u t - u a = ∫ s in a..t, u' s) :
    (1 / 2 : ℝ) * ‖u b‖ ^ 2 - (1 / 2 : ℝ) * ‖u a‖ ^ 2 =
      ∫ t in a..b, inner ℝ (u t) (u' t) := by
  have h := inner_sub_inner_of_integral hab hu' hu' hu hu
  simp only [real_inner_self_eq_norm_sq] at h
  have h2 : ∫ t in a..b, (inner ℝ (u' t) (u t) + inner ℝ (u t) (u' t)) =
      2 * ∫ t in a..b, inner ℝ (u t) (u' t) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext t
    rw [real_inner_comm (u' t) (u t)]
    ring
  rw [h2] at h
  linarith

/-! ### C¹ chain rules for `‖d‖⁻¹` and `n = ‖d‖⁻¹ • d` -/

/-- If `d` is the integral of a continuous function `v` on `[a, b]`, then `d` has derivative `v t`
at every interior point `t ∈ (a, b)`. -/
lemma hasDerivAt_of_integral_continuousOn {a b : ℝ} (hab : a ≤ b)
    {d v : ℝ → R3} (hv : ContinuousOn v (Icc a b))
    (hd : ∀ t ∈ Icc a b, d t - d a = ∫ s in a..t, v s) :
    ∀ t ∈ Ioo a b, HasDerivAt d (v t) t := by
  intro t ht
  have ht_icc : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hv_u : ContinuousOn v (uIcc a b) := by rwa [uIcc_of_le hab]
  have hv_int : IntervalIntegrable v volume a b := hv_u.intervalIntegrable
  have hv_contAt : ContinuousAt v t := hv.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hprim : HasDerivAt (fun s => d a + ∫ τ in a..s, v τ) (v t) t := by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hv_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact ht_icc)))
      ((hv.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      hv_contAt
    simpa using h1.const_add (d a)
  refine hprim.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  rw [← hd s hs]; abel

/-- `C¹` derivative of `t ↦ ‖d t‖⁻¹` is `-⟨v t, K(d t)⟩`. -/
lemma inv_norm_sub_of_integral {a b : ℝ} (hab : a ≤ b)
    {d v : ℝ → R3} (hd_cont : ContinuousOn d (Icc a b)) (hv_cont : ContinuousOn v (Icc a b))
    (hd_pos : ∀ t ∈ Icc a b, 0 < ‖d t‖)
    (hd : ∀ t ∈ Icc a b, d t - d a = ∫ s in a..t, v s) :
    ‖d b‖⁻¹ - ‖d a‖⁻¹ = ∫ t in a..b, -inner ℝ (v t) (coulombK (d t)) := by
  have hd_deriv := hasDerivAt_of_integral_continuousOn hab hv_cont hd
  have hderiv : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => ‖d s‖⁻¹) (-inner ℝ (v t) (coulombK (d t))) t := by
    intro t ht
    have ht_icc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hdt : HasDerivAt d (v t) t := hd_deriv t ht
    have hnorm_pos : 0 < ‖d t‖ := hd_pos t ht_icc
    have hnorm_sq : HasDerivAt (fun s => ‖d s‖ ^ 2) (2 * inner ℝ (d t) (v t)) t := by
      have h1 := hdt.inner ℝ hdt
      simp only [real_inner_self_eq_norm_sq] at h1
      convert h1 using 1
      rw [real_inner_comm (v t) (d t)]
      ring
    have hnorm : HasDerivAt (fun s => ‖d s‖) (‖d t‖⁻¹ * inner ℝ (d t) (v t)) t := by
      have hsqrt := Real.hasDerivAt_sqrt (ne_of_gt (pow_pos hnorm_pos 2))
      have hcomp := hsqrt.comp t hnorm_sq
      have heq : (Real.sqrt ∘ fun s => ‖d s‖ ^ 2) = fun s => ‖d s‖ := by
        funext s; exact Real.sqrt_sq (norm_nonneg (d s))
      rw [heq] at hcomp
      refine hcomp.congr_deriv ?_
      rw [Real.sqrt_sq (norm_nonneg (d t))]
      field_simp [ne_of_gt hnorm_pos]
    have hinv := hnorm.inv (ne_of_gt hnorm_pos)
    refine hinv.congr_deriv ?_
    unfold coulombK
    rw [real_inner_smul_right, real_inner_comm (v t)]
    field_simp [ne_of_gt hnorm_pos]
  have hc_cont : ContinuousOn (fun t => coulombK (d t)) (Icc a b) := by
    unfold coulombK
    refine ContinuousOn.smul (M := ℝ) ?_ hd_cont
    exact (hd_cont.norm.pow 3).inv₀ fun t ht => pow_ne_zero 3 (ne_of_gt (hd_pos t ht))
  have hint : IntervalIntegrable (fun t => -inner ℝ (v t) (coulombK (d t))) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (hv_cont.inner hc_cont).neg
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hd_cont.norm.inv₀ fun t ht => ne_of_gt (hd_pos t ht)) hderiv hint

/-- `C¹` derivative of `n(t) = ‖d t‖⁻¹ • d t` is `‖d t‖⁻¹ • (v t - ⟨v t, n t⟩ • n t)`. -/
lemma unit_vec_sub_of_integral {a b : ℝ} (hab : a ≤ b)
    {d v : ℝ → R3} (hd_cont : ContinuousOn d (Icc a b)) (hv_cont : ContinuousOn v (Icc a b))
    (hd_pos : ∀ t ∈ Icc a b, 0 < ‖d t‖)
    (hd : ∀ t ∈ Icc a b, d t - d a = ∫ s in a..t, v s) :
    let n : ℝ → R3 := fun t => ‖d t‖⁻¹ • d t
    n b - n a = ∫ t in a..b, ‖d t‖⁻¹ • (v t - inner ℝ (v t) (n t) • n t) := by
  intro n
  have hd_deriv := hasDerivAt_of_integral_continuousOn hab hv_cont hd
  have hderiv : ∀ t ∈ Ioo a b,
      HasDerivAt n (‖d t‖⁻¹ • (v t - inner ℝ (v t) (n t) • n t)) t := by
    intro t ht
    have ht_icc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hdt : HasDerivAt d (v t) t := hd_deriv t ht
    have hnorm_pos : 0 < ‖d t‖ := hd_pos t ht_icc
    have hnorm_sq : HasDerivAt (fun s => ‖d s‖ ^ 2) (2 * inner ℝ (d t) (v t)) t := by
      have h1 := hdt.inner ℝ hdt
      simp only [real_inner_self_eq_norm_sq] at h1
      convert h1 using 1
      rw [real_inner_comm (v t) (d t)]
      ring
    have hnorm : HasDerivAt (fun s => ‖d s‖) (‖d t‖⁻¹ * inner ℝ (d t) (v t)) t := by
      have hsqrt := Real.hasDerivAt_sqrt (ne_of_gt (pow_pos hnorm_pos 2))
      have hcomp := hsqrt.comp t hnorm_sq
      have heq : (Real.sqrt ∘ fun s => ‖d s‖ ^ 2) = fun s => ‖d s‖ := by
        funext s; exact Real.sqrt_sq (norm_nonneg (d s))
      rw [heq] at hcomp
      refine hcomp.congr_deriv ?_
      rw [Real.sqrt_sq (norm_nonneg (d t))]
      field_simp [ne_of_gt hnorm_pos]
    have hinv := hnorm.inv (ne_of_gt hnorm_pos)
    have hsmul := hinv.smul hdt
    refine hsmul.congr_deriv ?_
    simp only [n, real_inner_smul_right, smul_sub, smul_smul, real_inner_comm (v t)]
    rw [sub_eq_add_neg]
    congr 1
    rw [← neg_smul]
    congr 1
    field_simp [ne_of_gt hnorm_pos]
  have hn_cont : ContinuousOn n (Icc a b) :=
    (hd_cont.norm.inv₀ fun t ht => ne_of_gt (hd_pos t ht)).smul (M := ℝ) hd_cont
  have hint : IntervalIntegrable
      (fun t => ‖d t‖⁻¹ • (v t - inner ℝ (v t) (n t) • n t)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    refine (hd_cont.norm.inv₀ fun t ht => ne_of_gt (hd_pos t ht)).smul (M := ℝ) ?_
    exact hv_cont.sub ((hv_cont.inner hn_cont).smul (M := ℝ) hn_cont)
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hn_cont hderiv hint

/-! ### IVT oscillation partition -/

/-- Given a continuous monotone function `Ψ` on `[a, b]` with `Ψ a = 0` and `Ψ b ≤ M`, we can
partition `[a, b]` into `m = ⌊max M 0⌋₊ + 1` subintervals on each of which `Ψ` increases by at
most `1`. -/
lemma exists_monotone_partition {a b M : ℝ} (hab : a ≤ b)
    {Ψ : ℝ → ℝ} (hcont : ContinuousOn Ψ (Icc a b)) (hmono : MonotoneOn Ψ (Icc a b))
    (h0 : Ψ a = 0) (hb : Ψ b ≤ M) :
    let m : ℕ := Nat.floor (max M 0) + 1
    ∃ s : Fin (m + 1) → ℝ,
      s 0 = a ∧ s (Fin.last m) = b ∧
      (∀ r : Fin m, s r.castSucc ≤ s r.succ) ∧
      (∀ r : Fin m, Ψ (s r.succ) - Ψ (s r.castSucc) ≤ 1) := by
  intro m
  have hm_pos : (0 : ℝ) < m := by positivity
  have hΨb_nonneg : 0 ≤ Ψ b := by
    rw [← h0]; exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hstep_le : Ψ b / m ≤ 1 := by
    rw [div_le_one hm_pos]
    have h1 : M ≤ max M 0 := le_max_left _ _
    have h2 : max M 0 < (m : ℝ) := by
      have := Nat.lt_floor_add_one (max M 0)
      simpa [m] using this
    linarith
  -- Inductively build `s : ℕ → ℝ` for `0 ≤ i ≤ n` with `Ψ (s i) = (i / m) * Ψ b`.
  have hrec : ∀ n : ℕ, n ≤ m →
      ∃ s : ℕ → ℝ,
        s 0 = a ∧
        (∀ i ≤ n, s i ∈ Icc a b) ∧
        (∀ i ≤ n, Ψ (s i) = (i : ℝ) / m * Ψ b) ∧
        (∀ i < n, s i ≤ s (i + 1)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun _ => a, rfl, fun _ _ => ⟨le_rfl, hab⟩, ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      intro i hi
      have : i = 0 := Nat.le_zero.mp hi
      subst this; simp [h0]
    | succ n ih =>
      intro hn
      obtain ⟨s, hs0, hsmem, hsval, hsmono⟩ := ih (Nat.le_of_succ_le hn)
      have htlast_mem : s n ∈ Icc a b := hsmem n le_rfl
      have htlast_val : Ψ (s n) = (n : ℝ) / m * Ψ b := hsval n le_rfl
      have hnext_lo : Ψ (s n) ≤ ((n + 1 : ℕ) : ℝ) / m * Ψ b := by
        rw [htlast_val]
        have : (n : ℝ) / m ≤ ((n + 1 : ℕ) : ℝ) / m := by
          apply div_le_div_of_nonneg_right _ hm_pos.le
          exact_mod_cast Nat.le_succ n
        nlinarith
      have hnext_hi : ((n + 1 : ℕ) : ℝ) / m * Ψ b ≤ Ψ b := by
        have : ((n + 1 : ℕ) : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hn)
        nlinarith
      obtain ⟨tnext, htnext_mem, htnext_val⟩ :=
        intermediate_value_Icc htlast_mem.2
          (hcont.mono (Icc_subset_Icc_left htlast_mem.1))
          ⟨hnext_lo, hnext_hi⟩
      let s' : ℕ → ℝ := fun i => if i = n + 1 then tnext else s i
      refine ⟨s', ?_, ?_, ?_, ?_⟩
      · simp [s', hs0]
      · intro i hi
        simp only [s']
        split_ifs with h
        · exact ⟨htlast_mem.1.trans htnext_mem.1, htnext_mem.2⟩
        · exact hsmem i (by omega)
      · intro i hi
        simp only [s']
        split_ifs with h
        · subst h; exact htnext_val
        · exact hsval i (by omega)
      · intro i hi
        simp only [s']
        have hne : i ≠ n + 1 := by omega
        simp only [hne, ↓reduceIte]
        split_ifs with h
        · have : i = n := by omega
          subst this; exact htnext_mem.1
        · exact hsmono i (by omega)
  obtain ⟨s, hs0, hsmem, hsval, hsmono⟩ := hrec m le_rfl
  let s' : Fin (m + 1) → ℝ := fun i => if i.1 = m then b else s i.1
  refine ⟨s', ?_, ?_, ?_, ?_⟩
  · have : (0 : Fin (m + 1)).1 ≠ m := by simp [m]
    simp [s', this, hs0]
  · simp [s']
  · intro r
    simp only [s', Fin.val_castSucc, Fin.val_succ]
    have hne : r.1 ≠ m := ne_of_lt r.2
    simp only [hne, ↓reduceIte]
    split_ifs with h
    · exact (hsmem r.1 (Nat.le_of_lt r.2)).2
    · exact hsmono r.1 r.2
  · intro r
    have hne : r.1 ≠ m := ne_of_lt r.2
    have hval1 : Ψ (s' r.castSucc) = (r.1 : ℝ) / m * Ψ b := by
      simp only [s', Fin.val_castSucc, hne, ↓reduceIte]
      exact hsval r.1 (Nat.le_of_lt r.2)
    have hval2 : Ψ (s' r.succ) = ((r.1 + 1 : ℕ) : ℝ) / m * Ψ b := by
      simp only [s', Fin.val_succ]
      split_ifs with h
      · rw [h, div_self (ne_of_gt hm_pos), one_mul]
      · exact hsval (r.1 + 1) (Nat.succ_le_of_lt r.2)
    rw [hval1, hval2]
    have hdiff : ((r.1 + 1 : ℕ) : ℝ) / m * Ψ b - (r.1 : ℝ) / m * Ψ b = Ψ b / m := by
      push_cast; field_simp [ne_of_gt hm_pos]; ring
    rw [hdiff]
    exact hstep_le

/-! ### 1D diametral-line gap-cutting lemma -/

/-- Given `k ≥ 2` points `y : Fin k → R3` with diameter at least `D > 0`, projecting onto a
diametral line produces a unit vector `e` and a bipartition `S₁, S₂` of `Fin k` into nonempty
subsets with `⟨y j - y i, e⟩ ≥ D / (k - 1)` for all `i ∈ S₁`, `j ∈ S₂`. -/
lemma exists_gap_partition {k : ℕ} (hk : 2 ≤ k) (y : Fin k → R3) {D : ℝ} (hD : 0 < D)
    (hdiam : ∃ i₀ j₀ : Fin k, D ≤ ‖y j₀ - y i₀‖) :
    ∃ (e : R3) (S₁ S₂ : Finset (Fin k)),
      ‖e‖ = 1 ∧
      S₁.Nonempty ∧ S₂.Nonempty ∧
      Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = Finset.univ ∧
      ∀ i ∈ S₁, ∀ j ∈ S₂, D / ((k : ℝ) - 1) ≤ inner ℝ (y j - y i) e := by
  rcases hdiam with ⟨i₀, j₀, hdist⟩
  have hpos : 0 < ‖y j₀ - y i₀‖ := lt_of_lt_of_le hD hdist
  let e : R3 := ‖y j₀ - y i₀‖⁻¹ • (y j₀ - y i₀)
  have he_norm : ‖e‖ = 1 := by
    simp [e, norm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
  let p : Fin k → ℝ := fun i => inner ℝ (y i) e
  have hp_diff : D ≤ p j₀ - p i₀ := by
    have : p j₀ - p i₀ = inner ℝ (y j₀ - y i₀) e := by
      simp [p, inner_sub_left]
    rw [this]
    simp only [e, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hcalc : ‖y j₀ - y i₀‖⁻¹ * ‖y j₀ - y i₀‖ ^ 2 = ‖y j₀ - y i₀‖ := by
      field_simp [ne_of_gt hpos]
    rw [hcalc]
    exact hdist
  let σ : Equiv.Perm (Fin k) := Tuple.sort p
  have hσ_mono : Monotone (p ∘ σ) := Tuple.monotone_sort p
  have hk_pos : 0 < k := by omega
  let first : Fin k := ⟨0, hk_pos⟩
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk_pos Nat.zero_lt_one⟩
  have hspan : D ≤ p (σ last) - p (σ first) := by
    have h1 : p (σ first) ≤ p i₀ := by
      have := hσ_mono (show first ≤ σ.symm i₀ from Nat.zero_le _)
      simpa using this
    have h2 : p j₀ ≤ p (σ last) := by
      have := hσ_mono (show σ.symm j₀ ≤ last from Nat.le_sub_one_of_lt (σ.symm j₀).2)
      simpa using this
    linarith
  have hgap : ∃ r : Fin (k - 1),
      D / ((k : ℝ) - 1) ≤
        p (σ ⟨r.1 + 1, by omega⟩) - p (σ ⟨r.1, by omega⟩) := by
    by_contra hnone
    push_neg at hnone
    have hsum_lt :
        ∑ r : Fin (k - 1), (p (σ ⟨r.1 + 1, by omega⟩) - p (σ ⟨r.1, by omega⟩)) <
          ∑ _r : Fin (k - 1), (D / ((k : ℝ) - 1)) := by
      refine Finset.sum_lt_sum_of_nonempty ?_ fun r _ => hnone r
      exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have htele :
        ∑ r : Fin (k - 1), (p (σ ⟨r.1 + 1, by omega⟩) - p (σ ⟨r.1, by omega⟩)) =
          p (σ last) - p (σ first) := by
      have hgen : ∀ n : ℕ, (hn : n ≤ k - 1) →
          ∑ r : Fin n, (p (σ ⟨r.1 + 1, by omega⟩) - p (σ ⟨r.1, by omega⟩)) =
            p (σ ⟨n, by omega⟩) - p (σ first) := by
        intro n
        induction n with
        | zero => intro _; simp [first]
        | succ n ih =>
          intro hn
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih (Nat.le_of_succ_le hn)]
          ring
      exact hgen (k - 1) le_rfl
    have hrhs : ∑ _r : Fin (k - 1), (D / ((k : ℝ) - 1)) = D := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      have hk_ne : (k : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      rw [hk1, mul_div_cancel₀ _ hk_ne]
    linarith
  rcases hgap with ⟨r, hr⟩
  let S₁ : Finset (Fin k) := Finset.univ.filter fun i => (σ.symm i).1 ≤ r.1
  let S₂ : Finset (Fin k) := Finset.univ.filter fun i => r.1 < (σ.symm i).1
  refine ⟨e, S₁, S₂, he_norm, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨σ ⟨r.1, by omega⟩, ?_⟩
    simp [S₁]
  · refine ⟨σ ⟨r.1 + 1, by omega⟩, ?_⟩
    simp [S₂]
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega
  · ext i
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  · intro i hi j hj
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hpi : p i ≤ p (σ ⟨r.1, by omega⟩) := by
      have := hσ_mono (show σ.symm i ≤ ⟨r.1, by omega⟩ from hi)
      simpa using this
    have hpj : p (σ ⟨r.1 + 1, by omega⟩) ≤ p j := by
      have := hσ_mono (show ⟨r.1 + 1, by omega⟩ ≤ σ.symm j from hj)
      simpa using this
    have : inner ℝ (y j - y i) e = p j - p i := by simp [p, inner_sub_left]
    rw [this]
    linarith

/-! ### Monotone crossing interval and inverse-square impulse bound -/

/-- If `z` is `C¹` on `[a, b]` with `z' ≥ c > 0`, then:
1. There is a subinterval `[α, β] ⊆ [a, b]` of length `β - α ≤ 4p / c` containing all `t ∈ [a, b]`
   with `|z t| ≤ 2p`;
2. Every nondegenerate subinterval `[s₁, s₂] ⊆ [a, b]` with `Ioo s₁ s₂` disjoint from `Ioo α β`
   satisfies `|z t| ≥ 2p` on `[s₁, s₂]` and `∫ t in s₁..s₂, (z t ^ 2)⁻¹ ≤ (2 * c * p)⁻¹`. -/
lemma crossing_interval_and_impulse {a b c p : ℝ} (hab : a ≤ b) (hc : 0 < c) (hp : 0 < p)
    {z z' : ℝ → ℝ} (hz_cont : ContinuousOn z (Icc a b)) (hz'_cont : ContinuousOn z' (Icc a b))
    (hz_int : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, z t - z s = ∫ τ in s..t, z' τ)
    (hz'_ge : ∀ t ∈ Icc a b, c ≤ z' t) :
    ∃ α β : ℝ,
      a ≤ α ∧ α ≤ β ∧ β ≤ b ∧ β - α ≤ 4 * p / c ∧
      (∀ t ∈ Icc a b, |z t| ≤ 2 * p → t ∈ Icc α β) ∧
      (∀ s₁ s₂ : ℝ, s₁ < s₂ → Icc s₁ s₂ ⊆ Icc a b → Disjoint (Ioo s₁ s₂) (Ioo α β) →
        (∀ t ∈ Icc s₁ s₂, 2 * p ≤ |z t|) ∧
        ∫ t in s₁..s₂, (z t ^ 2)⁻¹ ≤ (2 * c * p)⁻¹) := by
  have hz_inc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → c * (t - s) ≤ z t - z s := by
    intro s hs t ht hst
    rw [hz_int s hs t ht]
    have h1 : ∫ _τ in s..t, c ≤ ∫ τ in s..t, z' τ := by
      refine intervalIntegral.integral_mono_on hst intervalIntegrable_const ?_ ?_
      · exact (hz'_cont.mono (Icc_subset_Icc hs.1 ht.2)).intervalIntegrable_of_Icc hst
      · intro τ hτ
        exact hz'_ge τ (Icc_subset_Icc hs.1 ht.2 hτ)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
  have hz_strict : StrictMonoOn z (Icc a b) := by
    intro s hs t ht hst
    have := hz_inc s hs t ht hst.le
    nlinarith
  have himpulse : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → Icc s₁ s₂ ⊆ Icc a b →
      (∀ t ∈ Icc s₁ s₂, 2 * p ≤ |z t|) →
      ∫ t in s₁..s₂, (z t ^ 2)⁻¹ ≤ (2 * c * p)⁻¹ := by
    intro s₁ s₂ hs12 hsub hge
    have hne : ∀ t ∈ Icc s₁ s₂, z t ≠ 0 := by
      intro t ht h0
      have := hge t ht
      rw [h0, abs_zero] at this
      linarith
    have hderiv_z : ∀ t ∈ Ioo s₁ s₂, HasDerivAt z (z' t) t := by
      intro t ht
      have ht_icc : t ∈ Icc s₁ s₂ := Ioo_subset_Icc_self ht
      have hz'_sub : ContinuousOn z' (Icc s₁ s₂) := hz'_cont.mono hsub
      have hz'_u : ContinuousOn z' (uIcc s₁ s₂) := by rwa [uIcc_of_le hs12]
      have hz'_contAt : ContinuousAt z' t := hz'_sub.continuousAt (Icc_mem_nhds ht.1 ht.2)
      have hprim := intervalIntegral.integral_hasDerivAt_right
        (hz'_u.intervalIntegrable.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hs12]; exact ht_icc)))
        ((hz'_sub.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        hz'_contAt
      refine (hprim.const_add (z s₁)).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ hτ
      have := hz_int s₁ (hsub ⟨le_rfl, hs12⟩) τ (hsub hτ); linarith
    have hderiv_inv : ∀ t ∈ Ioo s₁ s₂,
        HasDerivAt (fun τ => -(z τ)⁻¹) (z' t / z t ^ 2) t := by
      intro t ht
      have h1 := ((hderiv_z t ht).inv (hne t (Ioo_subset_Icc_self ht))).neg
      refine h1.congr_deriv ?_
      ring
    have hint1 : IntervalIntegrable (fun t => (z t ^ 2)⁻¹) volume s₁ s₂ := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hs12]
      exact ((hz_cont.mono hsub).pow 2).inv₀ fun t ht => pow_ne_zero 2 (hne t ht)
    have hint2 : IntervalIntegrable (fun t => c⁻¹ * (z' t / z t ^ 2)) volume s₁ s₂ := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hs12]
      exact continuousOn_const.mul
        ((hz'_cont.mono hsub).div ((hz_cont.mono hsub).pow 2) fun t ht => pow_ne_zero 2 (hne t ht))
    have hmono_int :
        ∫ t in s₁..s₂, (z t ^ 2)⁻¹ ≤ ∫ t in s₁..s₂, c⁻¹ * (z' t / z t ^ 2) := by
      refine intervalIntegral.integral_mono_on hs12 hint1 hint2 fun t ht => ?_
      have hz2 : 0 < z t ^ 2 := sq_pos_of_ne_zero (hne t ht)
      have hc' : c ≤ z' t := hz'_ge t (hsub ht)
      rw [div_eq_mul_inv, ← mul_assoc]
      have : 1 ≤ c⁻¹ * z' t := by
        rw [inv_mul_eq_div, one_le_div hc]; exact hc'
      nlinarith [inv_pos.mpr hz2]
    have hftc : ∫ t in s₁..s₂, (z' t / z t ^ 2) = -(z s₂)⁻¹ - -(z s₁)⁻¹ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs12
        ((hz_cont.mono hsub).inv₀ hne).neg hderiv_inv ?_
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hs12]
      exact (hz'_cont.mono hsub).div ((hz_cont.mono hsub).pow 2) fun t ht => pow_ne_zero 2 (hne t ht)
    rw [intervalIntegral.integral_const_mul, hftc] at hmono_int
    have hbound : -(z s₂)⁻¹ - -(z s₁)⁻¹ ≤ (2 * p)⁻¹ := by
      rcases lt_or_gt_of_ne (hne s₁ ⟨le_rfl, hs12⟩) with hneg | hpos
      · have hneg2 : z s₂ < 0 := by
          by_contra h2
          push_neg at h2
          obtain ⟨t₀, ht₀, hz0⟩ := intermediate_value_Icc hs12 (hz_cont.mono hsub) ⟨hneg.le, h2⟩
          exact hne t₀ ht₀ hz0
        have hge2 : 2 * p ≤ -z s₂ := by
          have := hge s₂ ⟨hs12, le_rfl⟩
          rwa [abs_of_neg hneg2] at this
        have hinv1 : (z s₁)⁻¹ < 0 := inv_lt_zero.mpr hneg
        have hinv2 : -(z s₂)⁻¹ ≤ (2 * p)⁻¹ := by
          rw [← inv_neg]
          exact inv_anti₀ (by linarith) hge2
        linarith
      · have hpos2 : 0 < z s₂ := by
          by_cases heq : s₁ = s₂
          · subst heq; exact hpos
          · exact hpos.trans (hz_strict (hsub ⟨le_rfl, hs12⟩) (hsub ⟨hs12, le_rfl⟩)
              (lt_of_le_of_ne hs12 heq))
        have hge1 : 2 * p ≤ z s₁ := by
          have := hge s₁ ⟨le_rfl, hs12⟩
          rwa [abs_of_pos hpos] at this
        have hinv2 : 0 < (z s₂)⁻¹ := inv_pos.mpr hpos2
        have hinv1 : (z s₁)⁻¹ ≤ (2 * p)⁻¹ := inv_anti₀ (by linarith) hge1
        linarith
    have hfinal : c⁻¹ * (-(z s₂)⁻¹ - -(z s₁)⁻¹) ≤ (2 * c * p)⁻¹ := by
      have : c⁻¹ * (2 * p)⁻¹ = (2 * c * p)⁻¹ := by
        field_simp [ne_of_gt hc, ne_of_gt hp]
      rw [← this]
      exact mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hc.le)
    exact hmono_int.trans hfinal
  by_cases hhigh : 2 * p < z a
  · refine ⟨a, a, le_rfl, le_rfl, hab, by rw [sub_self]; positivity, ?_, ?_⟩
    · intro t ht hzt
      have hza : z a ≤ z t := by
        by_cases hta : a = t
        · subst hta; exact le_rfl
        · exact (hz_strict ⟨le_rfl, hab⟩ ht (lt_of_le_of_ne ht.1 hta)).le
      have : z t ≤ 2 * p := (le_abs_self _).trans hzt
      linarith
    · intro s₁ s₂ hs12 hsub _
      have hge : ∀ t ∈ Icc s₁ s₂, 2 * p ≤ |z t| := by
        intro t ht
        have ht_ab := hsub ht
        have hza : z a ≤ z t := by
          by_cases hta : a = t
          · subst hta; exact le_rfl
          · exact (hz_strict ⟨le_rfl, hab⟩ ht_ab (lt_of_le_of_ne ht_ab.1 hta)).le
        have : 0 < z t := by linarith
        rw [abs_of_pos this]; linarith
      exact ⟨hge, himpulse s₁ s₂ hs12.le hsub hge⟩
  · push_neg at hhigh
    by_cases hlow : z b < -(2 * p)
    · refine ⟨b, b, hab, le_rfl, le_rfl, by rw [sub_self]; positivity, ?_, ?_⟩
      · intro t ht hzt
        have hzb : z t ≤ z b := by
          by_cases htb : t = b
          · subst htb; exact le_rfl
          · exact (hz_strict ht ⟨hab, le_rfl⟩ (lt_of_le_of_ne ht.2 htb)).le
        have : -(2 * p) ≤ z t := by linarith [neg_abs_le (z t)]
        linarith
      · intro s₁ s₂ hs12 hsub _
        have hge : ∀ t ∈ Icc s₁ s₂, 2 * p ≤ |z t| := by
          intro t ht
          have ht_ab := hsub ht
          have hzb : z t ≤ z b := by
            by_cases htb : t = b
            · subst htb; exact le_rfl
            · exact (hz_strict ht_ab ⟨hab, le_rfl⟩ (lt_of_le_of_ne ht_ab.2 htb)).le
          have : z t < 0 := by linarith
          rw [abs_of_neg this]; linarith
        exact ⟨hge, himpulse s₁ s₂ hs12.le hsub hge⟩
    · push_neg at hlow
      have hα : ∃ α ∈ Icc a b, -(2 * p) ≤ z α ∧ (a < α → z α = -(2 * p)) := by
        by_cases h1 : -(2 * p) ≤ z a
        · exact ⟨a, ⟨le_rfl, hab⟩, h1, fun h => absurd h (lt_irrefl a)⟩
        · push_neg at h1
          obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc hab hz_cont ⟨h1.le, hlow⟩
          exact ⟨α, hα_mem, hα_eq.ge, fun _ => hα_eq⟩
      have hβ : ∃ β ∈ Icc a b, z β ≤ 2 * p ∧ (β < b → z β = 2 * p) := by
        by_cases h2 : z b ≤ 2 * p
        · exact ⟨b, ⟨hab, le_rfl⟩, h2, fun h => absurd h (lt_irrefl b)⟩
        · push_neg at h2
          obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Icc hab hz_cont ⟨hhigh, h2.le⟩
          exact ⟨β, hβ_mem, hβ_eq.le, fun _ => hβ_eq⟩
      rcases hα with ⟨α, hα_mem, hα_ge, hα_eq⟩
      rcases hβ with ⟨β, hβ_mem, hβ_le, hβ_eq⟩
      have hαβ : α ≤ β := by
        by_contra hlt
        push_neg at hlt
        have haα : a < α := lt_of_le_of_lt hβ_mem.1 hlt
        have hβb : β < b := lt_of_lt_of_le hlt hα_mem.2
        have h1 : z α = -(2 * p) := hα_eq haα
        have h2 : z β = 2 * p := hβ_eq hβb
        have h3 : z β < z α := hz_strict hβ_mem hα_mem hlt
        linarith
      have hlen : β - α ≤ 4 * p / c := by
        have h1 := hz_inc α hα_mem β hβ_mem hαβ
        rw [le_div_iff₀ hc]
        linarith
      refine ⟨α, β, hα_mem.1, hαβ, hβ_mem.2, hlen, ?_, ?_⟩
      · intro t ht hzt
        constructor
        · by_contra hlt
          push_neg at hlt
          have haα : a < α := lt_of_le_of_lt ht.1 hlt
          have h1 : z t < z α := hz_strict ht hα_mem hlt
          have h2 : z α = -(2 * p) := hα_eq haα
          linarith [neg_abs_le (z t)]
        · by_contra hlt
          push_neg at hlt
          have hβb : β < b := lt_of_lt_of_le hlt ht.2
          have h1 : z β < z t := hz_strict hβ_mem ht hlt
          have h2 : z β = 2 * p := hβ_eq hβb
          linarith [le_abs_self (z t)]
      · intro s₁ s₂ hs12 hsub hdisj
        have hside : s₂ ≤ α ∨ β ≤ s₁ := by
          by_contra hboth
          push_neg at hboth
          rcases hboth with ⟨hα2, h1β⟩
          have hαltβ : α < β := by
            rcases lt_or_eq_of_le hαβ with hlt | heq
            · exact hlt
            · have haα : a < α := by
                have := (hsub ⟨le_rfl, hs12.le⟩).1; linarith
              have hβb : β < b := by
                have := (hsub ⟨hs12.le, le_rfl⟩).2; linarith
              have h1 : z α = -(2 * p) := hα_eq haα
              have h2 : z β = 2 * p := hβ_eq hβb
              rw [heq] at h1
              linarith
          have hlt : max s₁ α < min s₂ β := by
            simp only [max_lt_iff, lt_min_iff]
            exact ⟨⟨hs12, hα2⟩, ⟨h1β, hαltβ⟩⟩
          let m := (max s₁ α + min s₂ β) / 2
          have hm1 : m ∈ Ioo s₁ s₂ := by
            refine ⟨?_, ?_⟩
            · have h1 : s₁ ≤ max s₁ α := le_max_left _ _; dsimp only [m]; linarith
            · have h2 : min s₂ β ≤ s₂ := min_le_left _ _; dsimp only [m]; linarith
          have hm2 : m ∈ Ioo α β := by
            refine ⟨?_, ?_⟩
            · have h1 : α ≤ max s₁ α := le_max_right _ _; dsimp only [m]; linarith
            · have h2 : min s₂ β ≤ β := min_le_right _ _; dsimp only [m]; linarith
          exact Set.disjoint_left.mp hdisj hm1 hm2
        have hge : ∀ t ∈ Icc s₁ s₂, 2 * p ≤ |z t| := by
          intro t ht
          rcases hside with hsα | hβs
          · have haα : a < α := lt_of_le_of_lt (hsub ⟨le_rfl, hs12.le⟩).1 (lt_of_lt_of_le hs12 hsα)
            have h1 : z t ≤ z α := by
              by_cases heq : t = α
              · subst heq; exact le_rfl
              · exact (hz_strict (hsub ht) hα_mem (lt_of_le_of_ne (ht.2.trans hsα) heq)).le
            have h2 : z α = -(2 * p) := hα_eq haα
            have hneg : z t < 0 := by linarith
            rw [abs_of_neg hneg]; linarith
          · have hβb : β < b := lt_of_le_of_lt hβs (lt_of_lt_of_le hs12 (hsub ⟨hs12.le, le_rfl⟩).2)
            have h1 : z β ≤ z t := by
              by_cases heq : β = t
              · subst heq; exact le_rfl
              · exact (hz_strict hβ_mem (hsub ht) (lt_of_le_of_ne (hβs.trans ht.1) heq)).le
            have h2 : z β = 2 * p := hβ_eq hβb
            have hpos : 0 < z t := by linarith
            rw [abs_of_pos hpos]; linarith
        exact ⟨hge, himpulse s₁ s₂ hs12.le hsub hge⟩

end Section1
end CoulombR3
