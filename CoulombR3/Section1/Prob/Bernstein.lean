import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Bernstein concentration for bounded independent random variables

This file provides a self-normalized (variance-aware) Bernstein inequality for a finite family
of independent, centered, real-valued random variables that are uniformly bounded and whose
second moments satisfy a common upper bound.

Let `n = Fintype.card ι`, `v > 0`, and `b ≥ 0`.  If the random variables `X i` are independent,
almost surely satisfy `|X i| ≤ b`, have zero mean and satisfy `∫ (X i)^2 ≤ v`, then for every
`t ≥ 0`,
```
μ.real {ω | t ≤ ∑ i, X i ω}
  ≤ exp (-t^2 / (2 * (n * v + b * t / 3))).
```
The proof is the standard moment-generating-function argument: for `0 ≤ lam` with `b * lam < 3`,
the pointwise estimate
`exp (lam * x) ≤ 1 + lam * x + lam^2 * x^2 / (2 * (1 - b * lam / 3))`
for `|x| ≤ b` gives
`mgf (X i) μ lam ≤ exp (v * lam^2 / (2 * (1 - b * lam / 3)))`.
Independence multiplies these bounds, and Markov's inequality followed by the choice
`lam = t / (n * v + b * t / 3)` yields the displayed tail bound.

The hypotheses are stated with `0 < v` and `0 ≤ b`.  Taking a larger positive variance bound
`v` can only weaken the right-hand side, so variables with zero second moment can still be
handled by choosing any positive `v` as an upper bound.  The degenerate case `b = 0` is included,
and `t = 0` is allowed.

## Main results

* `mgf_le_exp_of_abs_le`: the variance-aware Bernstein MGF bound for one variable.
* `bernstein_upper_tail`: the upper-tail Bernstein inequality.
* `bernstein_lower_tail`: the lower-tail version.
* `bernstein_two_sided`: the two-sided version.
* `bernstein_upper_tail_iid`: the upper-tail version when only a reference variable is assumed
  centered, bounded and controlled in `L²`, and all variables are identically distributed.
-/

open Real MeasureTheory ProbabilityTheory

namespace CoulombR3.Section1.Prob

/-- The elementary scalar Taylor bound
`exp x - 1 - x ≤ x^2 / (2 * (1 - x / 3))` for `0 ≤ x < 3`. -/
private lemma exp_sub_one_sub_le_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx3 : x < 3) :
    Real.exp x - 1 - x ≤ x ^ 2 / (2 * (1 - x / 3)) := by
  have hsum : Summable (fun n : ℕ => x ^ n / (n.factorial : ℝ)) := Real.summable_pow_div_factorial x
  have hExp : Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have hsplit' : (∑' n : ℕ, x ^ n / (n.factorial : ℝ)) =
      1 + x + ∑' n : ℕ, x ^ (n + 2) / ((n + 2).factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
      pow_zero, Nat.factorial_one, pow_one] at hsplit
    linarith
  calc Real.exp x - 1 - x
      = ∑' n : ℕ, x ^ (n + 2) / ((n + 2).factorial : ℝ) := by
        rw [hExp, hsplit']; ring
    _ ≤ ∑' n : ℕ, x ^ 2 * (x / 3) ^ n / 2 := by
        refine Summable.tsum_le_tsum (fun n => ?_) ?_ ?_
        · have hfac : (2 : ℝ) * 3 ^ n ≤ ((n + 2).factorial : ℝ) := by
            have h := Nat.factorial_mul_pow_le_factorial (m := 2) (n := n)
            have h' : 2 * 3 ^ n ≤ (n + 2).factorial := by
              simpa [Nat.factorial, add_comm] using h
            exact_mod_cast h'
          have hfacpos : (0 : ℝ) < ((n + 2).factorial : ℝ) := by positivity
          have hpos : (0 : ℝ) < 2 * (3 : ℝ) ^ n := by positivity
          have hxpow : 0 ≤ x ^ (n + 2) := by positivity
          have h3 : (3 : ℝ) ≠ 0 := by norm_num
          rw [show x ^ 2 * (x / 3) ^ n / 2 = x ^ (n + 2) / (2 * (3 : ℝ) ^ n) by
            rw [div_pow]
            field_simp [h3]
            ring]
          exact div_le_div_of_nonneg_left hxpow (by positivity) hfac
        · exact (summable_nat_add_iff 2).2 hsum
        · have hgeom : Summable (fun n : ℕ => (x / 3) ^ n) := by
            apply summable_geometric_of_lt_one
            · positivity
            · rw [div_lt_one (by norm_num : (0 : ℝ) < 3)]
              exact hx3
          have h' : Summable (fun n : ℕ => (x ^ 2 / 2) * (x / 3) ^ n) :=
            hgeom.mul_left (x ^ 2 / 2)
          exact h'.congr fun n => by ring_nf
    _ = x ^ 2 / (2 * (1 - x / 3)) := by
        have hgeom : Summable (fun n : ℕ => (x / 3) ^ n) := by
          apply summable_geometric_of_lt_one
          · positivity
          · rw [div_lt_one (by norm_num : (0 : ℝ) < 3)]
            exact hx3
        calc ∑' n : ℕ, x ^ 2 * (x / 3) ^ n / 2
            = (x ^ 2 / 2) * ∑' n : ℕ, (x / 3) ^ n := by
              rw [← tsum_mul_left]
              refine tsum_congr fun n => ?_
              ring
          _ = (x ^ 2 / 2) * (1 - x / 3)⁻¹ := by
              rw [tsum_geometric_of_lt_one (by positivity)]
              · rw [div_lt_one (by norm_num : (0 : ℝ) < 3)]
                exact hx3
          _ = x ^ 2 / (2 * (1 - x / 3)) := by
              field_simp [show (1 - x / 3 : ℝ) ≠ 0 by
                have : x / 3 < 1 := by
                  rw [div_lt_one (by norm_num : (0 : ℝ) < 3)]
                  exact hx3
                linarith]

/-- The two-sided version of the scalar Taylor bound: for `|u| ≤ r < 3`,
`exp u - 1 - u ≤ u^2 / (2 * (1 - r / 3))`. -/
private lemma exp_sub_one_sub_le_of_abs_le {u r : ℝ} (hur : |u| ≤ r) (hr : r < 3) :
    Real.exp u - 1 - u ≤ u ^ 2 / (2 * (1 - r / 3)) := by
  have hu3 : |u| < 3 := lt_of_le_of_lt hur hr
  have hnonneg := exp_sub_one_sub_le_of_nonneg (abs_nonneg u) hu3
  have hcompare : Real.exp u - 1 - u ≤ Real.exp |u| - 1 - |u| := by
    rcases lt_or_ge u 0 with hu | hu
    · rw [abs_of_neg hu]
      have hsinh : Real.sinh u ≤ u := Real.sinh_le_self_iff.mpr hu.le
      have h2 : Real.exp u - Real.exp (-u) ≤ 2 * u := by
        rw [Real.sinh_eq] at hsinh
        linarith
      linarith
    · rw [abs_of_nonneg hu]
  have hden : |u| ^ 2 / (2 * (1 - |u| / 3)) ≤ u ^ 2 / (2 * (1 - r / 3)) := by
    rw [sq_abs]
    have hpos : 0 < 1 - r / 3 := by linarith
    gcongr
  linarith

/-- **A Bernstein moment-generating-function bound.**  If `X` is centered, bounded by `b`
almost surely and has second moment at most `v`, then for `0 ≤ lam` with `b * lam < 3`,
`mgf X μ lam ≤ exp (v * lam^2 / (2 * (1 - b * lam / 3)))`. -/
lemma mgf_le_exp_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {v b : ℝ}
    (hX : AEMeasurable X μ)
    (hcenter : μ[X] = 0)
    (hvar : ∫ ω, (X ω) ^ 2 ∂μ ≤ v)
    (hbound : ∀ᵐ ω ∂μ, |X ω| ≤ b)
    {lam : ℝ} (hlam : 0 ≤ lam) (hblam : b * lam < 3) :
    mgf X μ lam ≤ Real.exp (v * lam ^ 2 / (2 * (1 - b * lam / 3))) := by
  set c : ℝ := lam ^ 2 / (2 * (1 - b * lam / 3)) with hc_def
  have hden : 0 < 1 - b * lam / 3 := by linarith
  have hc : 0 ≤ c := by
    rw [hc_def]
    positivity
  have hX_exp_meas : AEMeasurable (fun ω => Real.exp (lam * X ω)) μ :=
    (hX.const_mul lam).exp
  have hX_int : Integrable X μ := by
    refine Integrable.of_bound hX.aestronglyMeasurable b ?_
    filter_upwards [hbound] with ω hω using hω
  have hX2_int : Integrable (fun ω => (X ω) ^ 2) μ := by
    refine Integrable.of_bound (hX.pow_const 2).aestronglyMeasurable (b ^ 2) ?_
    filter_upwards [hbound] with ω hω
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hExp_int : Integrable (fun ω => Real.exp (lam * X ω)) μ := by
    refine Integrable.of_bound hX_exp_meas.aestronglyMeasurable (Real.exp (lam * b)) ?_
    filter_upwards [hbound] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hω) hlam)
  have h1_int : Integrable (fun ω => 1 + lam * X ω) μ :=
    (integrable_const 1).add (hX_int.const_mul lam)
  have hpoly_int : Integrable (fun ω => 1 + lam * X ω + c * (X ω) ^ 2) μ :=
    h1_int.add (hX2_int.const_mul c)
  have hpt : ∀ᵐ ω ∂μ, Real.exp (lam * X ω) ≤ 1 + lam * X ω + c * (X ω) ^ 2 := by
    filter_upwards [hbound] with ω hω
    have hscalar := exp_sub_one_sub_le_of_abs_le (u := lam * X ω) (r := b * lam) ?_ hblam
    · have hcval : (lam * X ω) ^ 2 / (2 * (1 - b * lam / 3)) = c * (X ω) ^ 2 := by
        rw [hc_def]
        field_simp [show (1 - b * lam / 3 : ℝ) ≠ 0 by linarith]
      linarith
    · calc |lam * X ω| = lam * |X ω| := by rw [abs_mul, abs_of_nonneg hlam]
        _ ≤ lam * b := mul_le_mul_of_nonneg_left hω hlam
        _ = b * lam := by ring
  have hmono : mgf X μ lam ≤ ∫ ω, (1 + lam * X ω + c * (X ω) ^ 2) ∂μ := by
    rw [mgf]
    exact integral_mono_ae hExp_int hpoly_int hpt
  have hlin1 : ∫ ω, (1 + lam * X ω) ∂μ = 1 + lam * μ[X] := by
    rw [integral_add (integrable_const 1) (hX_int.const_mul lam), integral_const, integral_const_mul]
    simp
  have hlin2 : ∫ ω, 1 + lam * X ω + c * (X ω) ^ 2 ∂μ =
      1 + lam * μ[X] + c * ∫ ω, (X ω) ^ 2 ∂μ := by
    rw [integral_add h1_int (hX2_int.const_mul c), hlin1, integral_const_mul]
  calc mgf X μ lam
      ≤ ∫ ω, 1 + lam * X ω + c * (X ω) ^ 2 ∂μ := hmono
    _ = 1 + lam * μ[X] + c * ∫ ω, (X ω) ^ 2 ∂μ := hlin2
    _ = 1 + c * ∫ ω, (X ω) ^ 2 ∂μ := by rw [hcenter]; ring
    _ ≤ 1 + c * v := by gcongr
    _ ≤ Real.exp (c * v) := by linarith [Real.add_one_le_exp (c * v)]
    _ = Real.exp (v * lam ^ 2 / (2 * (1 - b * lam / 3))) := by
        rw [hc_def]
        congr 1
        ring


/-- **Bernstein's inequality, upper tail.**  For independent, centered random variables
`X i` with `|X i| ≤ b` almost surely and `∫ (X i)^2 ≤ v`, the sum has upper tail
`exp (-t^2 / (2 * (n * v + b * t / 3)))`. -/
theorem bernstein_upper_tail {ι Ω : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {X : ι → Ω → ℝ} {v b : ℝ}
    (hn : 0 < Fintype.card ι) (hv : 0 < v) (hb : 0 ≤ b)
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hcenter : ∀ i, μ[X i] = 0)
    (hvar : ∀ i, ∫ ω, (X i ω) ^ 2 ∂μ ≤ v)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i, X i ω} ≤
      Real.exp (-(t ^ 2) / (2 * ((Fintype.card ι : ℝ) * v + b * t / 3))) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hnpos : 0 < n := by rw [hn_def]; exact_mod_cast hn
  set D : ℝ := n * v + b * t / 3 with hD_def
  have hDpos : 0 < D := by
    rw [hD_def]
    have h1 : 0 < n * v := mul_pos hnpos hv
    have h2 : 0 ≤ b * t / 3 := by positivity
    linarith
  set lam : ℝ := t / D with hlam_def
  have hlam_nonneg : 0 ≤ lam := by rw [hlam_def]; positivity
  have hblam : b * lam < 3 := by
    rw [hlam_def]
    have hmul : b * (t / D) = b * t / D := by ring
    rw [hmul, div_lt_iff₀ hDpos, hD_def]
    have h1 : 0 < n * v := mul_pos hnpos hv
    nlinarith
  have hmgf_sum : mgf (fun ω => ∑ i, X i ω) μ lam = ∏ i, mgf (X i) μ lam := by
    have hfun : (fun ω => ∑ i, X i ω) = (∑ i, X i) := by
      funext ω
      simp
    rw [hfun]
    exact hindep.mgf_sum₀ hmeas Finset.univ (t := lam)
  have hprod : ∏ i : ι, mgf (X i) μ lam ≤
      ∏ i : ι, Real.exp (v * lam ^ 2 / (2 * (1 - b * lam / 3))) := by
    refine Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i _ => ?_
    exact mgf_le_exp_of_abs_le (hmeas i) (hcenter i) (hvar i) (hbound i)
      hlam_nonneg hblam
  have hprod_exp : ∏ i : ι, Real.exp (v * lam ^ 2 / (2 * (1 - b * lam / 3))) =
      Real.exp (n * (v * lam ^ 2 / (2 * (1 - b * lam / 3)))) := by
    rw [Finset.prod_const, ← Real.exp_natCast_mul]
    congr 1
  have hmgf_bound : mgf (fun ω => ∑ i, X i ω) μ lam ≤
      Real.exp (n * (v * lam ^ 2 / (2 * (1 - b * lam / 3)))) := by
    calc mgf (fun ω => ∑ i, X i ω) μ lam
        = ∏ i, mgf (X i) μ lam := hmgf_sum
      _ ≤ ∏ i, Real.exp (v * lam ^ 2 / (2 * (1 - b * lam / 3))) := hprod
      _ = Real.exp (n * (v * lam ^ 2 / (2 * (1 - b * lam / 3)))) := hprod_exp
  have hS_bound : ∀ᵐ ω ∂μ, |∑ i, X i ω| ≤ n * b := by
    filter_upwards [Filter.eventually_all.mpr hbound] with ω hω
    calc |∑ i, X i ω| ≤ ∑ i, |X i ω| := by
          simpa using Finset.abs_sum_le_sum_abs (fun i => X i ω) Finset.univ
      _ ≤ ∑ _i : ι, b := Finset.sum_le_sum (fun i _ => hω i)
      _ = n * b := by simp [hn_def]
  have hS_meas : AEMeasurable (fun ω => ∑ i, X i ω) μ :=
    Finset.aemeasurable_fun_sum Finset.univ (fun i _ => hmeas i)
  have hS_exp_meas : AEMeasurable (fun ω => Real.exp (lam * (∑ i, X i ω))) μ :=
    (hS_meas.const_mul lam).exp
  have hS_exp_int : Integrable (fun ω => Real.exp (lam * (∑ i, X i ω))) μ := by
    refine Integrable.of_bound hS_exp_meas.aestronglyMeasurable
      (Real.exp (lam * (n * b))) ?_
    filter_upwards [hS_bound] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hω) hlam_nonneg)
  have hmarkov := measure_ge_le_exp_mul_mgf (X := fun ω => ∑ i, X i ω) (μ := μ)
    (t := lam) t hlam_nonneg hS_exp_int
  calc μ.real {ω | t ≤ ∑ i, X i ω}
      ≤ Real.exp (-lam * t) * mgf (fun ω => ∑ i, X i ω) μ lam := hmarkov
    _ ≤ Real.exp (-lam * t) *
          Real.exp (n * (v * lam ^ 2 / (2 * (1 - b * lam / 3)))) := by
        gcongr
    _ = Real.exp (-lam * t +
          n * (v * lam ^ 2 / (2 * (1 - b * lam / 3)))) := by
        rw [← Real.exp_add]
    _ = Real.exp (-(t ^ 2) / (2 * D)) := by
        congr 1
        have hden_eq : 1 - b * lam / 3 = n * v / D := by
          rw [hlam_def, hD_def]
          field_simp [hDpos.ne']
          ring
        rw [hden_eq, hlam_def]
        field_simp [hDpos.ne', hnpos.ne', hv.ne']
        ring

/-- **Bernstein's inequality, lower tail.**  This is the upper-tail bound applied to `-X i`. -/
theorem bernstein_lower_tail {ι Ω : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {X : ι → Ω → ℝ} {v b : ℝ}
    (hn : 0 < Fintype.card ι) (hv : 0 < v) (hb : 0 ≤ b)
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hcenter : ∀ i, μ[X i] = 0)
    (hvar : ∀ i, ∫ ω, (X i ω) ^ 2 ∂μ ≤ v)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∑ i, X i ω ≤ -t} ≤
      Real.exp (-(t ^ 2) / (2 * ((Fintype.card ι : ℝ) * v + b * t / 3))) := by
  have hneg_indep : iIndepFun (fun i => fun ω => -(X i ω)) μ :=
    hindep.comp (fun _ : ι => fun x : ℝ => -x) (fun _ => measurable_neg)
  have hneg_meas : ∀ i, AEMeasurable (fun ω => -(X i ω)) μ := fun i => (hmeas i).neg
  have hneg_center : ∀ i, μ[fun ω => -(X i ω)] = 0 := by
    intro i
    rw [integral_neg, hcenter i, neg_zero]
  have hneg_var : ∀ i, ∫ ω, (-(X i ω)) ^ 2 ∂μ ≤ v := by
    intro i
    simpa using hvar i
  have hneg_bound : ∀ i, ∀ᵐ ω ∂μ, |-(X i ω)| ≤ b := by
    intro i
    simpa using hbound i
  have h := bernstein_upper_tail (X := fun i => fun ω => -(X i ω)) hn hv hb
    hneg_indep hneg_meas hneg_center hneg_var hneg_bound (t := t) ht
  have hset : {ω | t ≤ -∑ i, X i ω} = {ω | ∑ i, X i ω ≤ -t} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h' <;> linarith
  simpa [hset] using h

/-- **Bernstein's inequality, two-sided form.** -/
theorem bernstein_two_sided {ι Ω : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {X : ι → Ω → ℝ} {v b : ℝ}
    (hn : 0 < Fintype.card ι) (hv : 0 < v) (hb : 0 ≤ b)
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hcenter : ∀ i, μ[X i] = 0)
    (hvar : ∀ i, ∫ ω, (X i ω) ^ 2 ∂μ ≤ v)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i, X i ω|} ≤
      2 * Real.exp (-(t ^ 2) / (2 * ((Fintype.card ι : ℝ) * v + b * t / 3))) := by
  have hset : {ω | t ≤ |∑ i, X i ω|} =
      {ω | t ≤ ∑ i, X i ω} ∪ {ω | ∑ i, X i ω ≤ -t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    have h := le_total 0 (∑ i, X i ω)
    constructor
    · intro hle
      rcases h with hS | hS
      · rw [abs_of_nonneg hS] at hle
        exact Or.inl hle
      · rw [abs_of_nonpos hS] at hle
        exact Or.inr (by linarith)
    · intro hle
      rcases hle with hle | hle
      · have hS : 0 ≤ ∑ i, X i ω := le_trans ht hle
        rwa [abs_of_nonneg hS]
      · have hS : ∑ i, X i ω ≤ 0 := le_trans hle (by linarith)
        rw [abs_of_nonpos hS]
        linarith
  calc μ.real {ω | t ≤ |∑ i, X i ω|}
      = μ.real ({ω | t ≤ ∑ i, X i ω} ∪ {ω | ∑ i, X i ω ≤ -t}) := by rw [hset]
    _ ≤ μ.real {ω | t ≤ ∑ i, X i ω} + μ.real {ω | ∑ i, X i ω ≤ -t} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(t ^ 2) / (2 * ((Fintype.card ι : ℝ) * v + b * t / 3))) +
        Real.exp (-(t ^ 2) / (2 * ((Fintype.card ι : ℝ) * v + b * t / 3))) := by
        exact add_le_add (bernstein_upper_tail hn hv hb hindep hmeas hcenter hvar hbound ht)
          (bernstein_lower_tail hn hv hb hindep hmeas hcenter hvar hbound ht)
    _ = 2 * Real.exp (-(t ^ 2) / (2 * ((Fintype.card ι : ℝ) * v + b * t / 3))) := by
        linarith

/-- **Bernstein's inequality for identically distributed variables.**  The hypotheses are
imposed only at a reference index `j`; identical distribution transfers them to every `i`. -/
theorem bernstein_upper_tail_iid {ι Ω : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {X : ι → Ω → ℝ} {v b : ℝ}
    (hn : 0 < Fintype.card ι) (hv : 0 < v) (hb : 0 ≤ b)
    (hindep : iIndepFun X μ) (j : ι)
    (hident : ∀ i, IdentDistrib (X i) (X j) μ μ)
    (hcenter : μ[X j] = 0)
    (hvar : ∫ ω, (X j ω) ^ 2 ∂μ ≤ v)
    (hbound : ∀ᵐ ω ∂μ, |X j ω| ≤ b)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i, X i ω} ≤
      Real.exp (-(t ^ 2) / (2 * ((Fintype.card ι : ℝ) * v + b * t / 3))) := by
  have hmeas : ∀ i, AEMeasurable (X i) μ := fun i => (hident i).aemeasurable_fst
  have hcenter' : ∀ i, μ[X i] = 0 := by
    intro i
    have h := (hident i).integral_eq
    rwa [hcenter] at h
  have hvar' : ∀ i, ∫ ω, (X i ω) ^ 2 ∂μ ≤ v := by
    intro i
    have hsq : IdentDistrib (fun ω => (X i ω) ^ 2) (fun ω => (X j ω) ^ 2) μ μ :=
      (hident i).comp (u := fun x : ℝ => x ^ 2) (by fun_prop)
    have h := hsq.integral_eq
    rw [h]
    exact hvar
  have hbound' : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ b := by
    intro i
    have hp : MeasurableSet {x : ℝ | |x| ≤ b} :=
      measurableSet_le continuous_abs.measurable measurable_const
    exact (hident i).symm.ae_snd (p := fun x : ℝ => |x| ≤ b) hp hbound
  exact bernstein_upper_tail hn hv hb hindep hmeas hcenter' hvar' hbound' ht

end CoulombR3.Section1.Prob
