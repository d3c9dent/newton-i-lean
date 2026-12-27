import Mathlib
import CoulombR3.Section1.Defs
import CoulombR3.Section1.Calculus

/-!
# Section 1.2.3: First Moment Estimate

Formalization of Section 1.2.3 (`eq:firstmoment`) of
*The mean-field limit for the three-dimensional Coulomb system with independent initial data*:

- `integral_gronwall`: Integral Gronwall inequality for any integrable weight `w ≥ 0`, proved via
  Picard iteration and `integral_mul_add_mul_of_integral` without requiring continuity of `w`.
- `first_moment_estimate_forward`: Forward-in-time estimate on `[a, b]` (`b - a ≤ 1`) under either
  `M_a ≤ C` or `M_c ≤ C` for some `c`.
- `first_moment_estimate_backward`: Backward-in-time estimate on `[t₀, a]` (`a - t₀ ≤ 1`), deduced
  by time reversal `τ ↦ 2a - τ`.
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section1

/-! ### Integral Gronwall inequality for integrable weights -/

/-- Power-integral identity for an indefinite integral `W(t) = ∫_a^t w(s) ds`:
`W(t)^(n + 1) = (n + 1) * ∫_a^t w(s) * W(s)^n ds`. -/
lemma integral_mul_primitive_pow {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume a b) :
    let W : ℝ → ℝ := fun t => ∫ s in a..t, w s
    ∀ n : ℕ, ∀ t ∈ Icc a b,
      IntervalIntegrable (fun s => w s * W s ^ n) volume a t ∧
      W t ^ (n + 1) = ((n : ℝ) + 1) * ∫ s in a..t, w s * W s ^ n := by
  intro W n
  have hW_cont : ContinuousOn W (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hw left_mem_uIcc
    rwa [uIcc_of_le hab] at h
  have hW_int : ∀ n : ℕ, ∀ t ∈ Icc a b, IntervalIntegrable (fun s => w s * W s ^ n) volume a t := by
    intro m t ht
    have hwt : IntervalIntegrable w volume a t :=
      hw.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact ht))
    have hW_u : ContinuousOn (fun s => W s ^ m) (uIcc a t) := by
      rw [uIcc_of_le ht.1]
      exact (hW_cont.mono (Icc_subset_Icc le_rfl ht.2)).pow m
    exact hwt.mul_continuousOn hW_u
  induction n with
  | zero =>
    intro t ht
    refine ⟨hW_int 0 t ht, ?_⟩
    simp [W]
  | succ n ih =>
    intro t ht
    refine ⟨hW_int (n + 1) t ht, ?_⟩
    have hwt : IntervalIntegrable w volume a t :=
      hw.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact ht))
    have hpow_int : IntervalIntegrable (fun s => ((n : ℝ) + 1) * (w s * W s ^ n)) volume a t :=
      (hW_int n t ht).const_mul _
    have hW0 : W a = 0 := by simp [W]
    have hpow0 : W a ^ (n + 1) = 0 := by rw [hW0, zero_pow (Nat.succ_ne_zero n)]
    have hibp := integral_mul_add_mul_of_integral ht.1
      (f := W) (g := fun s => W s ^ (n + 1)) (f' := w) (g' := fun s => ((n : ℝ) + 1) * (w s * W s ^ n))
      hwt hpow_int
      (fun s hs => by simp [W])
      (fun s hs => by
        rw [hpow0, sub_zero, intervalIntegral.integral_const_mul]
        exact (ih s (Icc_subset_Icc le_rfl ht.2 hs)).2)
    rw [hpow0, hW0, mul_zero, sub_zero] at hibp
    have hring : ∀ s, w s * W s ^ (n + 1) + W s * (((n : ℝ) + 1) * (w s * W s ^ n)) =
        (((n + 1 : ℕ) : ℝ) + 1) * (w s * W s ^ (n + 1)) := by
      intro s; push_cast; ring
    simp_rw [hring] at hibp
    rw [intervalIntegral.integral_const_mul] at hibp
    have hlhs : W t ^ (n + 2) = W t * W t ^ (n + 1) := by ring
    rw [hlhs, hibp]

/-- Integral Gronwall inequality: if `φ` is bounded and `w ≥ 0` is integrable on `[a, b]`,
and `φ t ≤ A + ∫_a^t w s * φ s ds` for all `t ∈ [a, b]` (with `w * φ` integrable),
then `φ t ≤ A * exp (∫_a^t w s ds)` for all `t ∈ [a, b]`. -/
theorem integral_gronwall {a b A : ℝ} (hab : a ≤ b) (hA : 0 ≤ A)
    {w φ : ℝ → ℝ}
    (hw_int : IntervalIntegrable w volume a b)
    (hw_nn : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, φ t ≤ M)
    (hwφ_int : IntervalIntegrable (fun t => w t * φ t) volume a b)
    (hgron : ∀ t ∈ Icc a b, φ t ≤ A + ∫ s in a..t, w s * φ s) :
    ∀ t ∈ Icc a b, φ t ≤ A * Real.exp (∫ s in a..t, w s) := by
  let W : ℝ → ℝ := fun t => ∫ s in a..t, w s
  have hW_nn : ∀ t ∈ Icc a b, 0 ≤ W t := fun t ht =>
    intervalIntegral.integral_nonneg ht.1 fun s hs => hw_nn s (Icc_subset_Icc le_rfl ht.2 hs)
  rcases hφ_bdd with ⟨M, hM_nn, hM_le⟩
  have hiter : ∀ n : ℕ, ∀ t ∈ Icc a b,
      φ t ≤ A * (∑ j ∈ Finset.range n, W t ^ j / (j.factorial : ℝ)) +
        M * (W t ^ n / (n.factorial : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      exact hM_le t ht
    | succ n ih =>
      intro t ht
      have hmono : ∫ s in a..t, w s * φ s ≤
          ∫ s in a..t, (A * (∑ j ∈ Finset.range n, w s * W s ^ j / (j.factorial : ℝ)) +
            M * (w s * W s ^ n / (n.factorial : ℝ))) := by
        have hint_lhs : IntervalIntegrable (fun s => w s * φ s) volume a t :=
          hwφ_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact ht))
        have hint_j : ∀ j : ℕ, IntervalIntegrable (fun s => w s * W s ^ j / (j.factorial : ℝ)) volume a t :=
          fun j => ((integral_mul_primitive_pow hab hw_int j t ht).1).div_const _
        have hint_sum : IntervalIntegrable
            (fun s => ∑ j ∈ Finset.range n, w s * W s ^ j / (j.factorial : ℝ)) volume a t := by
          classical
          have hgen : ∀ s_set : Finset ℕ,
              IntervalIntegrable (fun s => ∑ j ∈ s_set, w s * W s ^ j / (j.factorial : ℝ)) volume a t := by
            intro s_set
            induction s_set using Finset.induction_on with
            | empty => simp
            | insert c s_rem hc ihs => simpa only [Finset.sum_insert hc] using (hint_j c).add ihs
          exact hgen (Finset.range n)
        have hint_rhs := (hint_sum.const_mul A).add ((hint_j n).const_mul M)
        refine intervalIntegral.integral_mono_on ht.1 hint_lhs hint_rhs fun s hs => ?_
        have hs_ab : s ∈ Icc a b := Icc_subset_Icc le_rfl ht.2 hs
        have h1 := mul_le_mul_of_nonneg_left (ih s hs_ab) (hw_nn s hs_ab)
        have hcalc : w s * (A * (∑ j ∈ Finset.range n, W s ^ j / (j.factorial : ℝ)) +
              M * (W s ^ n / (n.factorial : ℝ))) =
            A * (∑ j ∈ Finset.range n, w s * W s ^ j / (j.factorial : ℝ)) +
              M * (w s * W s ^ n / (n.factorial : ℝ)) := by
          rw [mul_add, ← mul_assoc, mul_comm (w s) A, mul_assoc, Finset.mul_sum]
          congr 1
          · congr 1; refine Finset.sum_congr rfl fun j _ => by ring
          · ring
        rwa [hcalc] at h1
      -- Evaluate each `∫_a^t w s * W s ^ j / j! ds = W t ^ (j + 1) / (j + 1)!`.
      have heval_j : ∀ j : ℕ,
          ∫ s in a..t, (w s * W s ^ j / (j.factorial : ℝ)) = W t ^ (j + 1) / ((j + 1).factorial : ℝ) := by
        intro j
        rw [intervalIntegral.integral_div]
        have hpow := (integral_mul_primitive_pow hab hw_int j t ht).2
        have hfac : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hpos1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hpos2 : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
        rw [hfac, hpow]
        field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
        rfl
      have hint_j : ∀ j : ℕ, IntervalIntegrable (fun s => w s * W s ^ j / (j.factorial : ℝ)) volume a t :=
        fun j => ((integral_mul_primitive_pow hab hw_int j t ht).1).div_const _
      have hint_sum : IntervalIntegrable
          (fun s => ∑ j ∈ Finset.range n, w s * W s ^ j / (j.factorial : ℝ)) volume a t := by
        classical
        have hgen : ∀ s_set : Finset ℕ,
            IntervalIntegrable (fun s => ∑ j ∈ s_set, w s * W s ^ j / (j.factorial : ℝ)) volume a t := by
          intro s_set
          induction s_set using Finset.induction_on with
          | empty => simp
          | insert c s_rem hc ihs => simpa only [Finset.sum_insert hc] using (hint_j c).add ihs
        exact hgen (Finset.range n)
      have hsum_eval :
          ∫ s in a..t, (∑ j ∈ Finset.range n, w s * W s ^ j / (j.factorial : ℝ)) =
          ∑ j ∈ Finset.range n, W t ^ (j + 1) / ((j + 1).factorial : ℝ) := by
        classical
        have hgen : ∀ s_set : Finset ℕ,
            ∫ s in a..t, (∑ j ∈ s_set, w s * W s ^ j / (j.factorial : ℝ)) =
            ∑ j ∈ s_set, W t ^ (j + 1) / ((j + 1).factorial : ℝ) := by
          intro s_set
          induction s_set using Finset.induction_on with
          | empty => simp
          | insert c s_rem hc ihs =>
            have hrem : IntervalIntegrable
                (fun s => ∑ j ∈ s_rem, w s * W s ^ j / (j.factorial : ℝ)) volume a t := by
              clear ihs hc
              induction s_rem using Finset.induction_on with
              | empty => simp
              | insert d s2 hd ih2 => simpa only [Finset.sum_insert hd] using (hint_j d).add ih2
            simp_rw [Finset.sum_insert hc]
            rw [intervalIntegral.integral_add (hint_j c) hrem, heval_j c, ihs]
        exact hgen (Finset.range n)
      rw [intervalIntegral.integral_add (hint_sum.const_mul A) ((hint_j n).const_mul M),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hsum_eval, heval_j n] at hmono
      have hrange : ∑ j ∈ Finset.range (n + 1), W t ^ j / (j.factorial : ℝ) =
          1 + ∑ j ∈ Finset.range n, W t ^ (j + 1) / ((j + 1).factorial : ℝ) := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      have h1 := (hgron t ht).trans (add_le_add le_rfl hmono)
      rw [hrange]; linarith
  intro t ht
  have h1 : ∀ n : ℕ, φ t ≤ A * Real.exp (W t) + M * (W t ^ n / (n.factorial : ℝ)) := by
    intro n
    have hsum_le : ∑ j ∈ Finset.range n, W t ^ j / (j.factorial : ℝ) ≤ Real.exp (W t) :=
      Real.sum_le_exp_of_nonneg (hW_nn t ht) n
    exact (hiter n t ht).trans (add_le_add (mul_le_mul_of_nonneg_left hsum_le hA) le_rfl)
  have htend : Filter.Tendsto (fun n : ℕ => A * Real.exp (W t) + M * (W t ^ n / (n.factorial : ℝ)))
      Filter.atTop (nhds (A * Real.exp (W t))) := by
    have h0 : Filter.Tendsto (fun n : ℕ => W t ^ n / (n.factorial : ℝ)) Filter.atTop (nhds 0) :=
      (Real.summable_pow_div_factorial (W t)).tendsto_atTop_zero
    simpa using (tendsto_const_nhds.add (h0.const_mul M))
  exact ge_of_tendsto htend (Filter.Eventually.of_forall h1)

/-! ### Section 1.2.3: First moment estimate (`eq:firstmoment`) -/

/-- Forward-in-time first moment estimate \eqref{eq:firstmoment} on `[a, b]` with `b - a ≤ 1`.
Part (1) assumes `M_a ≤ C`; Part (2) assumes `M_c ≤ C` for some `c : ℝ`. -/
theorem first_moment_estimate_forward {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {a b C E₀ : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1) (hC : 0 ≤ C) (hE₀ : 0 ≤ E₀)
    {x v g F : ℝ → E} {b_wt : ℝ → ℝ}
    (hv_int : IntervalIntegrable v volume a b)
    (hF_int : IntervalIntegrable F volume a b)
    (hb_int : IntervalIntegrable b_wt volume a b)
    (hb_nn : ∀ t ∈ Icc a b, 0 ≤ b_wt t)
    (hx_eq : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, x t - x s = ∫ u in s..t, v u)
    (hv_eq : ∀ t ∈ Icc a b, v t = v a + (g t - g a) + ∫ u in a..t, F u)
    (hF_le : ∀ t ∈ Icc a b, ‖F t‖ ≤ b_wt t * ‖x t‖)
    (hE₀_bound : ∀ t ∈ Icc a b, ‖v a‖ + ‖g t - g a‖ ≤ E₀) :
    let B : ℝ := ∫ t in a..b, b_wt t
    -- Line 1 of \eqref{eq:firstmoment}: `M_a ≤ C`
    ((∫ t in a..b, |t - a| * b_wt t ≤ C) →
      (∀ t ∈ Icc a b, ‖v t‖ ≤ (1 + C * Real.exp C) * E₀ + Real.exp C * B * ‖x a‖) ∧
      (∫ t in a..b, ‖F t‖ ≤ C * Real.exp C * E₀ + Real.exp C * B * ‖x a‖)) ∧
    -- Line 2 of \eqref{eq:firstmoment}: `M_c ≤ C` for some `c`
    (∀ c : ℝ, (∫ t in a..b, |t - c| * b_wt t ≤ C) →
      (∀ t ∈ Icc a b, ‖v t‖ ≤ (2 + C) * Real.exp (2 * C) * (1 + B) * (E₀ + ‖x a‖)) ∧
      (∫ t in a..b, ‖F t‖ ≤ (2 + C) * Real.exp (2 * C) * (1 + B) * (E₀ + ‖x a‖))) := by
  intro B
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hab hb_nn
  -- Helper for Line 1 on any subinterval `[a₁, b₁] ⊆ [a, b]` with `v` bounded by `E₁ + ∫_{a₁}^t ‖F‖`.
  have hline1 : ∀ {a₁ b₁ E₁ : ℝ}, a₁ ≤ b₁ → a₁ ∈ Icc a b → b₁ ∈ Icc a b → 0 ≤ E₁ →
      (∀ t ∈ Icc a₁ b₁, ‖v t‖ ≤ E₁ + ∫ u in a₁..t, ‖F u‖) →
      (∫ t in a₁..b₁, |t - a₁| * b_wt t ≤ C) →
      (∀ t ∈ Icc a₁ b₁, ‖v t‖ ≤ (1 + C * Real.exp C) * E₁ + Real.exp C * (∫ u in a₁..b₁, b_wt u) * ‖x a₁‖) ∧
      (∫ t in a₁..b₁, ‖F t‖ ≤ C * Real.exp C * E₁ + Real.exp C * (∫ u in a₁..b₁, b_wt u) * ‖x a₁‖) := by
    intro a₁ b₁ E₁ ha₁b₁ ha₁ hb₁ hE₁ hv_le hMa
    have hsub : Icc a₁ b₁ ⊆ Icc a b := Icc_subset_Icc ha₁.1 hb₁.2
    let B₁ : ℝ := ∫ t in a₁..b₁, b_wt t
    let φ : ℝ → ℝ := fun t => ∫ u in a₁..t, ‖F u‖
    have hF_sub : IntervalIntegrable F volume a₁ b₁ :=
      hF_int.mono_set (by rw [uIcc_of_le ha₁b₁, uIcc_of_le hab]; exact hsub)
    have hb_sub : IntervalIntegrable b_wt volume a₁ b₁ :=
      hb_int.mono_set (by rw [uIcc_of_le ha₁b₁, uIcc_of_le hab]; exact hsub)
    have hφ_cont : ContinuousOn φ (Icc a₁ b₁) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hF_sub.norm left_mem_uIcc
      rwa [uIcc_of_le ha₁b₁] at h
    have hφ_mono : ∀ s ∈ Icc a₁ b₁, ∀ t ∈ Icc a₁ b₁, s ≤ t → φ s ≤ φ t := by
      intro s hs t ht hst
      unfold φ
      rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le ht.1]
      exact setIntegral_mono_set
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
          (hF_sub.norm.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le ha₁b₁]; exact ht))))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ => norm_nonneg _)
        (Filter.Eventually.of_forall (Ioc_subset_Ioc_right hst))
    have hx_le : ∀ t ∈ Icc a₁ b₁, ‖x t‖ ≤ ‖x a₁‖ + (t - a₁) * (E₁ + φ t) := by
      intro t ht
      have hdiff := hx_eq a₁ ha₁ t (hsub ht)
      have hv_sub : IntervalIntegrable v volume a₁ t :=
        hv_int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc ha₁.1 (ht.2.trans hb₁.2))
      have h1 : ‖x t - x a₁‖ ≤ (t - a₁) * (E₁ + φ t) := by
        rw [hdiff]
        calc ‖∫ u in a₁..t, v u‖
            ≤ ∫ u in a₁..t, ‖v u‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
          _ ≤ ∫ _u in a₁..t, (E₁ + φ t) :=
              intervalIntegral.integral_mono_on ht.1 hv_sub.norm intervalIntegrable_const fun u hu => by
                have hu1 : u ∈ Icc a₁ b₁ := Icc_subset_Icc le_rfl ht.2 hu
                linarith [hv_le u hu1, hφ_mono u hu1 t ht hu.2]
          _ = (t - a₁) * (E₁ + φ t) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      have : x t = x a₁ + (x t - x a₁) := by abel
      rw [this]
      linarith [norm_add_le (x a₁) (x t - x a₁)]
    let w : ℝ → ℝ := fun t => (t - a₁) * b_wt t
    have hw_int : IntervalIntegrable w volume a₁ b₁ := by
      have hcont : ContinuousOn (fun t : ℝ => t - a₁) (uIcc a₁ b₁) := continuousOn_id.sub continuousOn_const
      exact hb_sub.continuousOn_mul hcont
    have hw_nn : ∀ t ∈ Icc a₁ b₁, 0 ≤ w t := fun t ht =>
      mul_nonneg (sub_nonneg.mpr ht.1) (hb_nn t (hsub ht))
    have hwφ_int : IntervalIntegrable (fun t => w t * φ t) volume a₁ b₁ := by
      have hφ_u : ContinuousOn φ (uIcc a₁ b₁) := by rwa [uIcc_of_le ha₁b₁]
      exact hw_int.mul_continuousOn hφ_u
    have hgron_hyp : ∀ t ∈ Icc a₁ b₁, φ t ≤ (B₁ * ‖x a₁‖ + C * E₁) + ∫ s in a₁..t, w s * φ s := by
      intro t ht
      have hF_t : IntervalIntegrable (fun s => ‖F s‖) volume a₁ t :=
        hF_sub.norm.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le ha₁b₁]; exact ht))
      have hb_t : IntervalIntegrable b_wt volume a₁ t :=
        hb_sub.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le ha₁b₁]; exact ht))
      have hw_t : IntervalIntegrable w volume a₁ t :=
        hw_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le ha₁b₁]; exact ht))
      have hwφ_t : IntervalIntegrable (fun s => w s * φ s) volume a₁ t :=
        hwφ_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le ha₁b₁]; exact ht))
      have hrhs_int : IntervalIntegrable
          (fun s => b_wt s * ‖x a₁‖ + w s * E₁ + w s * φ s) volume a₁ t :=
        ((hb_t.mul_const _).add (hw_t.mul_const _)).add hwφ_t
      have hmono : φ t ≤ ∫ s in a₁..t, (b_wt s * ‖x a₁‖ + w s * E₁ + w s * φ s) := by
        refine intervalIntegral.integral_mono_on ht.1 hF_t hrhs_int fun s hs => ?_
        have hs1 : s ∈ Icc a₁ b₁ := Icc_subset_Icc le_rfl ht.2 hs
        have h1 := (hF_le s (hsub hs1)).trans
          (mul_le_mul_of_nonneg_left (hx_le s hs1) (hb_nn s (hsub hs1)))
        have hcalc : b_wt s * (‖x a₁‖ + (s - a₁) * (E₁ + φ s)) =
            b_wt s * ‖x a₁‖ + w s * E₁ + w s * φ s := by unfold w; ring
        rwa [hcalc] at h1
      rw [intervalIntegral.integral_add ((hb_t.mul_const _).add (hw_t.mul_const _)) hwφ_t,
        intervalIntegral.integral_add (hb_t.mul_const _) (hw_t.mul_const _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const] at hmono
      have hbt_le : ∫ s in a₁..t, b_wt s ≤ B₁ := by
        unfold B₁
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ha₁b₁]
        exact setIntegral_mono_set
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha₁b₁).mp hb_sub)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hb_nn s (hsub (Ioc_subset_Icc_self hs)))
          (Filter.Eventually.of_forall (Ioc_subset_Ioc_right ht.2))
      have hwt_le : ∫ s in a₁..t, w s ≤ C := by
        have h1 : ∫ s in a₁..t, w s ≤ ∫ s in a₁..b₁, w s := by
          rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ha₁b₁]
          exact setIntegral_mono_set
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha₁b₁).mp hw_int)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hw_nn s (Ioc_subset_Icc_self hs))
            (Filter.Eventually.of_forall (Ioc_subset_Ioc_right ht.2))
        have h2 : ∫ s in a₁..b₁, w s = ∫ s in a₁..b₁, |s - a₁| * b_wt s := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le ha₁b₁] at hs
          simp only [w, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith
      have h1 : (∫ s in a₁..t, b_wt s) * ‖x a₁‖ ≤ B₁ * ‖x a₁‖ :=
        mul_le_mul_of_nonneg_right hbt_le (norm_nonneg _)
      have h2 : (∫ s in a₁..t, w s) * E₁ ≤ C * E₁ :=
        mul_le_mul_of_nonneg_right hwt_le hE₁
      linarith
    have hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a₁ b₁, φ t ≤ M :=
      ⟨φ b₁, intervalIntegral.integral_nonneg ha₁b₁ fun _ _ => norm_nonneg _,
        fun t ht => hφ_mono t ht b₁ ⟨ha₁b₁, le_rfl⟩ ht.2⟩
    have hA_nn : 0 ≤ B₁ * ‖x a₁‖ + C * E₁ :=
      add_nonneg (mul_nonneg (intervalIntegral.integral_nonneg ha₁b₁ fun s hs => hb_nn s (hsub hs)) (norm_nonneg _))
        (mul_nonneg hC hE₁)
    have hφ_b₁ : φ b₁ ≤ (B₁ * ‖x a₁‖ + C * E₁) * Real.exp C := by
      have h1 := integral_gronwall ha₁b₁ hA_nn hw_int hw_nn hφ_bdd hwφ_int hgron_hyp b₁ ⟨ha₁b₁, le_rfl⟩
      have h2 : ∫ s in a₁..b₁, w s ≤ C := by
        have heq : ∫ s in a₁..b₁, w s = ∫ s in a₁..b₁, |s - a₁| * b_wt s := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le ha₁b₁] at hs; simp only [w, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hA_nn)
    refine ⟨fun t ht => ?_, by linarith⟩
    have h1 := hv_le t ht
    have h2 := hφ_mono t ht b₁ ⟨ha₁b₁, le_rfl⟩ ht.2
    linarith
  -- Deduce Part (1) directly from `hline1`.
  have hv_le_a : ∀ t ∈ Icc a b, ‖v t‖ ≤ E₀ + ∫ u in a..t, ‖F u‖ := by
    intro t ht
    rw [hv_eq t ht]
    calc ‖v a + (g t - g a) + ∫ u in a..t, F u‖
        ≤ ‖v a + (g t - g a)‖ + ‖∫ u in a..t, F u‖ := norm_add_le _ _
      _ ≤ (‖v a‖ + ‖g t - g a‖) + ∫ u in a..t, ‖F u‖ :=
          add_le_add (norm_add_le _ _) (intervalIntegral.norm_integral_le_integral_norm ht.1)
      _ ≤ E₀ + ∫ u in a..t, ‖F u‖ := add_le_add (hE₀_bound t ht) le_rfl
  refine ⟨hline1 hab ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hE₀ hv_le_a, ?_⟩
  -- Part (2): `M_c ≤ C` for some `c : ℝ`.
  intro c hMc
  -- Project `c` onto `[a, b]`: `c' = max a (min c b) ∈ [a, b]`, with `|t - c'| ≤ |t - c|` on `[a, b]`.
  let c' : ℝ := max a (min c b)
  have hc'_mem : c' ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have habs_le : ∀ t ∈ Icc a b, |t - c'| ≤ |t - c| := by
    intro t ht
    by_cases hca : c < a
    · have hc'_eq : c' = a := by
        unfold c'; rw [min_eq_left (hca.le.trans hab), max_eq_left hca.le]
      rw [hc'_eq, abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (by linarith [ht.1])]
      linarith
    · push Not at hca
      by_cases hcb : b < c
      · have hc'_eq : c' = b := by
          unfold c'; rw [min_eq_right hcb.le, max_eq_right hab]
        rw [hc'_eq, abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (by linarith [ht.2])]
        linarith
      · push Not at hcb
        have hc'_eq : c' = c := by
          unfold c'; rw [min_eq_left hcb, max_eq_right hca]
        rw [hc'_eq]
  have hMc'_int : IntervalIntegrable (fun t => |t - c'| * b_wt t) volume a b := by
    have hcont : ContinuousOn (fun t : ℝ => |t - c'|) (uIcc a b) :=
      (continuousOn_id.sub continuousOn_const).abs
    exact hb_int.continuousOn_mul hcont
  have hMc_int : IntervalIntegrable (fun t => |t - c| * b_wt t) volume a b := by
    have hcont : ContinuousOn (fun t : ℝ => |t - c|) (uIcc a b) :=
      (continuousOn_id.sub continuousOn_const).abs
    exact hb_int.continuousOn_mul hcont
  have hMc' : ∫ t in a..b, |t - c'| * b_wt t ≤ C := by
    have h1 := intervalIntegral.integral_mono_on hab hMc'_int hMc_int fun t ht =>
      mul_le_mul_of_nonneg_right (habs_le t ht) (hb_nn t ht)
    exact h1.trans hMc
  -- Step 2a: On `[a, c']`, Gronwall on `‖x t‖` gives `‖x t‖ ≤ (‖x a‖ + E₀) * exp C`.
  have hx_ac' : ∀ t ∈ Icc a c', ‖x t‖ ≤ (‖x a‖ + E₀) * Real.exp C := by
    have hsub1 : Icc a c' ⊆ Icc a b := Icc_subset_Icc le_rfl hc'_mem.2
    let w1 : ℝ → ℝ := fun u => (c' - u) * b_wt u
    have hw1_int : IntervalIntegrable w1 volume a c' := by
      have hcont : ContinuousOn (fun u : ℝ => c' - u) (uIcc a c') := continuousOn_const.sub continuousOn_id
      exact (hb_int.mono_set (by rw [uIcc_of_le hc'_mem.1, uIcc_of_le hab]; exact hsub1)).continuousOn_mul hcont
    have hw1_nn : ∀ u ∈ Icc a c', 0 ≤ w1 u := fun u hu =>
      mul_nonneg (sub_nonneg.mpr hu.2) (hb_nn u (hsub1 hu))
    have hx_cont : ContinuousOn (fun t => ‖x t‖) (Icc a c') := by
      have h1 := intervalIntegral.continuousOn_primitive_interval'
        (hv_int.mono_set (by rw [uIcc_of_le hc'_mem.1, uIcc_of_le hab]; exact hsub1)) left_mem_uIcc
      rw [uIcc_of_le hc'_mem.1] at h1
      have h2 : ContinuousOn x (Icc a c') := by
        refine ((continuousOn_const (c := x a)).add h1).congr fun t ht => ?_
        have := hx_eq a ⟨le_rfl, hab⟩ t (hsub1 ht)
        change x t = x a + ∫ u in a..t, v u
        rw [← this]; abel
      exact h2.norm
    have hwx_int : IntervalIntegrable (fun u => w1 u * ‖x u‖) volume a c' := by
      have hx_u : ContinuousOn (fun u => ‖x u‖) (uIcc a c') := by rwa [uIcc_of_le hc'_mem.1]
      exact hw1_int.mul_continuousOn hx_u
    have hx_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a c', ‖x t‖ ≤ M := by
      obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ⟨le_rfl, hc'_mem.1⟩⟩ hx_cont
      exact ⟨‖x tM‖, norm_nonneg _, fun t ht => htM ht⟩
    have hgron1 : ∀ t ∈ Icc a c', ‖x t‖ ≤ (‖x a‖ + E₀) + ∫ u in a..t, w1 u * ‖x u‖ := by
      intro t ht
      have hsub_t : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl (ht.2.trans hc'_mem.2)
      have hv_t : IntervalIntegrable v volume a t :=
        hv_int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact hsub_t)
      have hF_t : IntervalIntegrable F volume a t :=
        hF_int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact hsub_t)
      have hφ_t_cont : ContinuousOn (fun s => ∫ u in a..s, ‖F u‖) (Icc a t) := by
        have h := intervalIntegral.continuousOn_primitive_interval' hF_t.norm left_mem_uIcc
        rwa [uIcc_of_le ht.1] at h
      -- Integration by parts: `∫_a^t (∫_a^s ‖F u‖ du) ds = ∫_a^t (t - u) ‖F u‖ du`.
      have hdouble : ∫ s in a..t, (∫ u in a..s, ‖F u‖) = ∫ u in a..t, (t - u) * ‖F u‖ := by
        have hibp := integral_mul_add_mul_of_integral ht.1
          (f := fun s => t - s) (g := fun s => ∫ u in a..s, ‖F u‖)
          (f' := fun _ => -1) (g' := fun u => ‖F u‖)
          intervalIntegrable_const hF_t.norm
          (fun s _ => by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
          (fun s _ => by simp)
        simp only [sub_self, zero_mul, intervalIntegral.integral_same, mul_zero, sub_zero,
          neg_one_mul] at hibp
        have hint1 : IntervalIntegrable (fun s => -(∫ u in a..s, ‖F u‖)) volume a t :=
          hφ_t_cont.neg.intervalIntegrable_of_Icc ht.1
        have hint2 : IntervalIntegrable (fun s => (t - s) * ‖F s‖) volume a t :=
          hF_t.norm.continuousOn_mul (continuousOn_const.sub continuousOn_id)
        rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_neg] at hibp
        linarith
      have h1 : ‖x t - x a‖ ≤ (t - a) * E₀ + ∫ u in a..t, (t - u) * ‖F u‖ := by
        rw [hx_eq a ⟨le_rfl, hab⟩ t (hsub1 ht)]
        calc ‖∫ s in a..t, v s‖
            ≤ ∫ s in a..t, ‖v s‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
          _ ≤ ∫ s in a..t, (E₀ + ∫ u in a..s, ‖F u‖) :=
              intervalIntegral.integral_mono_on ht.1 hv_t.norm
                (intervalIntegrable_const.add (hφ_t_cont.intervalIntegrable_of_Icc ht.1))
                fun s hs => hv_le_a s (hsub_t hs)
          _ = (t - a) * E₀ + ∫ s in a..t, (∫ u in a..s, ‖F u‖) := by
              rw [intervalIntegral.integral_add intervalIntegrable_const
                (hφ_t_cont.intervalIntegrable_of_Icc ht.1),
                intervalIntegral.integral_const, smul_eq_mul]
          _ = (t - a) * E₀ + ∫ u in a..t, (t - u) * ‖F u‖ := by rw [hdouble]
      have h2 : ∫ u in a..t, (t - u) * ‖F u‖ ≤ ∫ u in a..t, w1 u * ‖x u‖ := by
        have hint_lhs : IntervalIntegrable (fun u => (t - u) * ‖F u‖) volume a t :=
          hF_t.norm.continuousOn_mul (continuousOn_const.sub continuousOn_id)
        have hint_rhs : IntervalIntegrable (fun u => w1 u * ‖x u‖) volume a t :=
          hwx_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hc'_mem.1]; exact ht))
        refine intervalIntegral.integral_mono_on ht.1 hint_lhs hint_rhs fun u hu => ?_
        have hu_ab : u ∈ Icc a b := hsub_t hu
        have htu : t - u ≤ c' - u := by linarith [ht.2]
        calc (t - u) * ‖F u‖
            ≤ (c' - u) * ‖F u‖ := mul_le_mul_of_nonneg_right htu (norm_nonneg _)
          _ ≤ (c' - u) * (b_wt u * ‖x u‖) :=
              mul_le_mul_of_nonneg_left (hF_le u hu_ab) (sub_nonneg.mpr (hu.2.trans ht.2))
          _ = w1 u * ‖x u‖ := by unfold w1; ring
      have hta : (t - a) * E₀ ≤ E₀ := by
        have : t - a ≤ 1 := by linarith [ht.2, hc'_mem.2, hlen]
        nlinarith
      have : x t = x a + (x t - x a) := by abel
      rw [this]
      linarith [norm_add_le (x a) (x t - x a)]
    intro t ht
    have h1 := integral_gronwall hc'_mem.1 (add_nonneg (norm_nonneg _) hE₀)
      hw1_int hw1_nn hx_bdd hwx_int hgron1 t ht
    have h2 : ∫ u in a..t, w1 u ≤ C := by
      have hle1 : ∫ u in a..t, w1 u ≤ ∫ u in a..c', w1 u := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hc'_mem.1]
        exact setIntegral_mono_set
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc'_mem.1).mp hw1_int)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => hw1_nn u (Ioc_subset_Icc_self hu))
          (Filter.Eventually.of_forall (Ioc_subset_Ioc_right ht.2))
      have hle2 : ∫ u in a..c', w1 u = ∫ u in a..c', |u - c'| * b_wt u := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le hc'_mem.1] at hu
        have hneg : u - c' ≤ 0 := sub_nonpos.mpr hu.2
        simp only [w1, abs_of_nonpos hneg, neg_sub]
      have hle3 : ∫ u in a..c', |u - c'| * b_wt u ≤ ∫ u in a..b, |u - c'| * b_wt u := by
        rw [intervalIntegral.integral_of_le hc'_mem.1, intervalIntegral.integral_of_le hab]
        exact setIntegral_mono_set
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hMc'_int)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
            mul_nonneg (abs_nonneg _) (hb_nn u (Ioc_subset_Icc_self hu)))
          (Filter.Eventually.of_forall (Ioc_subset_Ioc_right hc'_mem.2))
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (add_nonneg (norm_nonneg _) hE₀))
  -- Deduce `∫_a^{c'} ‖F‖ ≤ B * exp C * (‖x a‖ + E₀)` and bounds at `c'`.
  have hF_ac' : ∫ u in a..c', ‖F u‖ ≤ B * Real.exp C * (‖x a‖ + E₀) := by
    have hsub1 : Icc a c' ⊆ Icc a b := Icc_subset_Icc le_rfl hc'_mem.2
    have hF_sub1 : IntervalIntegrable (fun u => ‖F u‖) volume a c' :=
      hF_int.norm.mono_set (by rw [uIcc_of_le hc'_mem.1, uIcc_of_le hab]; exact hsub1)
    have hb_sub1 : IntervalIntegrable b_wt volume a c' :=
      hb_int.mono_set (by rw [uIcc_of_le hc'_mem.1, uIcc_of_le hab]; exact hsub1)
    have h1 := intervalIntegral.integral_mono_on hc'_mem.1 hF_sub1
      (hb_sub1.mul_const ((‖x a‖ + E₀) * Real.exp C)) fun u hu =>
        (hF_le u (hsub1 hu)).trans (mul_le_mul_of_nonneg_left (hx_ac' u hu) (hb_nn u (hsub1 hu)))
    rw [intervalIntegral.integral_mul_const] at h1
    have hB1 : ∫ u in a..c', b_wt u ≤ B := by
      unfold B
      rw [intervalIntegral.integral_of_le hc'_mem.1, intervalIntegral.integral_of_le hab]
      exact setIntegral_mono_set
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hb_int)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => hb_nn u (Ioc_subset_Icc_self hu))
        (Filter.Eventually.of_forall (Ioc_subset_Ioc_right hc'_mem.2))
    have h2 : (∫ u in a..c', b_wt u) * ((‖x a‖ + E₀) * Real.exp C) ≤
        B * ((‖x a‖ + E₀) * Real.exp C) :=
      mul_le_mul_of_nonneg_right hB1 (by positivity)
    linarith [show B * ((‖x a‖ + E₀) * Real.exp C) = B * Real.exp C * (‖x a‖ + E₀) by ring]
  -- Step 2b: Apply `hline1` on `[c', b]` starting from `c'`.
  let E₁ : ℝ := E₀ + B * Real.exp C * (‖x a‖ + E₀)
  have hE₁_nn : 0 ≤ E₁ := by positivity
  have hv_le_c' : ∀ t ∈ Icc c' b, ‖v t‖ ≤ E₁ + ∫ u in c'..t, ‖F u‖ := by
    intro t ht
    have ht_ab : t ∈ Icc a b := ⟨hc'_mem.1.trans ht.1, ht.2⟩
    have hadd_F : ∫ u in a..t, ‖F u‖ = (∫ u in a..c', ‖F u‖) + ∫ u in c'..t, ‖F u‖ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hF_int.norm.mono_set (by rw [uIcc_of_le hc'_mem.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hc'_mem.2))
        (hF_int.norm.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc hc'_mem.1 ht.2))).symm
    have h1 := hv_le_a t ht_ab
    rw [hadd_F] at h1
    unfold E₁; linarith
  have hMc'_right : ∫ t in c'..b, |t - c'| * b_wt t ≤ C := by
    have h1 : ∫ t in c'..b, |t - c'| * b_wt t ≤ ∫ t in a..b, |t - c'| * b_wt t := by
      rw [intervalIntegral.integral_of_le hc'_mem.2, intervalIntegral.integral_of_le hab]
      exact setIntegral_mono_set
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hMc'_int)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
          mul_nonneg (abs_nonneg _) (hb_nn u (Ioc_subset_Icc_self hu)))
        (Filter.Eventually.of_forall (Ioc_subset_Ioc_left hc'_mem.1))
    exact h1.trans hMc'
  obtain ⟨hv_right, hF_right⟩ := hline1 hc'_mem.2 hc'_mem ⟨hab, le_rfl⟩ hE₁_nn hv_le_c' hMc'_right
  have hB_right : ∫ u in c'..b, b_wt u ≤ B := by
    unfold B
    rw [intervalIntegral.integral_of_le hc'_mem.2, intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_set
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hb_int)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => hb_nn u (Ioc_subset_Icc_self hu))
      (Filter.Eventually.of_forall (Ioc_subset_Ioc_left hc'_mem.1))
  have hxc'_le : ‖x c'‖ ≤ (‖x a‖ + E₀) * Real.exp C := hx_ac' c' ⟨hc'_mem.1, le_rfl⟩
  have hexp_ge1 : 1 ≤ Real.exp C := Real.one_le_exp hC
  have hexp2 : Real.exp (2 * C) = Real.exp C * Real.exp C := by
    rw [two_mul, Real.exp_add]
  have hE₁_le : E₁ ≤ Real.exp C * (1 + B) * (E₀ + ‖x a‖) := by
    unfold E₁
    have h1 : E₀ ≤ Real.exp C * (E₀ + ‖x a‖) := by nlinarith [norm_nonneg (x a)]
    nlinarith [norm_nonneg (x a), Real.exp_pos C]
  have hBxc'_le : Real.exp C * (∫ u in c'..b, b_wt u) * ‖x c'‖ ≤
      Real.exp (2 * C) * B * (E₀ + ‖x a‖) := by
    have h1 : (∫ u in c'..b, b_wt u) * ‖x c'‖ ≤ B * ((‖x a‖ + E₀) * Real.exp C) :=
      mul_le_mul hB_right hxc'_le (norm_nonneg _) hB_nn
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos C).le
    rw [hexp2]
    linarith [show Real.exp C * (B * ((‖x a‖ + E₀) * Real.exp C)) =
      Real.exp C * Real.exp C * B * (E₀ + ‖x a‖) by ring,
      show Real.exp C * ((∫ u in c'..b, b_wt u) * ‖x c'‖) =
      Real.exp C * (∫ u in c'..b, b_wt u) * ‖x c'‖ by ring]
  -- Combine `[a, c']` and `[c', b]`.
  refine ⟨fun t ht => ?_, ?_⟩
  · rcases le_total t c' with htc' | hc't
    · have h1 := hv_le_a t ht
      have h2 : ∫ u in a..t, ‖F u‖ ≤ ∫ u in a..c', ‖F u‖ := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hc'_mem.1]
        exact setIntegral_mono_set
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc'_mem.1).mp
            (hF_int.norm.mono_set (by rw [uIcc_of_le hc'_mem.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hc'_mem.2)))
          (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ => norm_nonneg _)
          (Filter.Eventually.of_forall (Ioc_subset_Ioc_right htc'))
      have h3 : ‖v t‖ ≤ E₁ := by unfold E₁; linarith
      have h4 : Real.exp C ≤ Real.exp (2 * C) := Real.exp_le_exp.mpr (by linarith)
      have h5 : (1 : ℝ) ≤ 2 + C := by linarith
      have hnn : 0 ≤ (1 + B) * (E₀ + ‖x a‖) := by positivity
      have h45 : Real.exp C ≤ (2 + C) * Real.exp (2 * C) := by nlinarith [Real.exp_pos C]
      calc ‖v t‖ ≤ Real.exp C * (1 + B) * (E₀ + ‖x a‖) := h3.trans hE₁_le
        _ ≤ (2 + C) * Real.exp (2 * C) * (1 + B) * (E₀ + ‖x a‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h45 (by positivity)) (by positivity)
    · have h1 := hv_right t ⟨hc't, ht.2⟩
      have h2 : (1 + C * Real.exp C) * E₁ ≤
          (1 + C) * Real.exp (2 * C) * (1 + B) * (E₀ + ‖x a‖) := by
        have hstep1 : 1 + C * Real.exp C ≤ (1 + C) * Real.exp C := by nlinarith
        have hstep2 := mul_le_mul hstep1 hE₁_le hE₁_nn (by positivity)
        rw [hexp2]
        linarith [show (1 + C) * Real.exp C * (Real.exp C * (1 + B) * (E₀ + ‖x a‖)) =
          (1 + C) * (Real.exp C * Real.exp C) * (1 + B) * (E₀ + ‖x a‖) by ring]
      have h3 : Real.exp (2 * C) * B * (E₀ + ‖x a‖) ≤
          Real.exp (2 * C) * (1 + B) * (E₀ + ‖x a‖) := by
        have hnn : 0 ≤ Real.exp (2 * C) * (E₀ + ‖x a‖) := by positivity
        nlinarith
      linarith
  · have hadd : ∫ t in a..b, ‖F t‖ = (∫ t in a..c', ‖F t‖) + ∫ t in c'..b, ‖F t‖ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hF_int.norm.mono_set (by rw [uIcc_of_le hc'_mem.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hc'_mem.2))
        (hF_int.norm.mono_set (by rw [uIcc_of_le hc'_mem.2, uIcc_of_le hab]; exact Icc_subset_Icc hc'_mem.1 le_rfl))).symm
    rw [hadd]
    have h1 : B * Real.exp C * (‖x a‖ + E₀) ≤ Real.exp (2 * C) * (1 + B) * (E₀ + ‖x a‖) := by
      have hle : Real.exp C ≤ Real.exp (2 * C) := Real.exp_le_exp.mpr (by linarith)
      have hnn : 0 ≤ E₀ + ‖x a‖ := by positivity
      nlinarith
    have h2 : C * Real.exp C * E₁ ≤ C * Real.exp (2 * C) * (1 + B) * (E₀ + ‖x a‖) := by
      have hstep := mul_le_mul_of_nonneg_left hE₁_le (mul_nonneg hC (Real.exp_pos C).le)
      rw [hexp2]
      linarith [show C * Real.exp C * (Real.exp C * (1 + B) * (E₀ + ‖x a‖)) =
        C * (Real.exp C * Real.exp C) * (1 + B) * (E₀ + ‖x a‖) by ring]
    have h3 : Real.exp (2 * C) * B * (E₀ + ‖x a‖) ≤ Real.exp (2 * C) * (1 + B) * (E₀ + ‖x a‖) := by
      have hnn : 0 ≤ Real.exp (2 * C) * (E₀ + ‖x a‖) := by positivity
      nlinarith
    linarith

/-- Backward-in-time first moment estimate \eqref{eq:firstmoment} on `[t₀, a]` with `a - t₀ ≤ 1`,
obtained from `first_moment_estimate_forward` by time reversal `τ ↦ 2a - τ`. -/
theorem first_moment_estimate_backward {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {t₀ a C E₀ : ℝ} (hta : t₀ ≤ a) (hlen : a - t₀ ≤ 1) (hC : 0 ≤ C) (hE₀ : 0 ≤ E₀)
    {x v g F : ℝ → E} {b_wt : ℝ → ℝ}
    (hv_int : IntervalIntegrable v volume t₀ a)
    (hF_int : IntervalIntegrable F volume t₀ a)
    (hb_int : IntervalIntegrable b_wt volume t₀ a)
    (hb_nn : ∀ t ∈ Icc t₀ a, 0 ≤ b_wt t)
    (hx_eq : ∀ s ∈ Icc t₀ a, ∀ t ∈ Icc t₀ a, x t - x s = ∫ u in s..t, v u)
    (hv_eq : ∀ t ∈ Icc t₀ a, v t = v a + (g t - g a) + ∫ u in a..t, F u)
    (hF_le : ∀ t ∈ Icc t₀ a, ‖F t‖ ≤ b_wt t * ‖x t‖)
    (hE₀_bound : ∀ t ∈ Icc t₀ a, ‖v a‖ + ‖g t - g a‖ ≤ E₀) :
    let B : ℝ := ∫ t in t₀..a, b_wt t
    ((∫ t in t₀..a, |t - a| * b_wt t ≤ C) →
      (∀ t ∈ Icc t₀ a, ‖v t‖ ≤ (1 + C * Real.exp C) * E₀ + Real.exp C * B * ‖x a‖) ∧
      (∫ t in t₀..a, ‖F t‖ ≤ C * Real.exp C * E₀ + Real.exp C * B * ‖x a‖)) ∧
    (∀ c : ℝ, (∫ t in t₀..a, |t - c| * b_wt t ≤ C) →
      (∀ t ∈ Icc t₀ a, ‖v t‖ ≤ (2 + C) * Real.exp (2 * C) * (1 + B) * (E₀ + ‖x a‖)) ∧
      (∫ t in t₀..a, ‖F t‖ ≤ (2 + C) * Real.exp (2 * C) * (1 + B) * (E₀ + ‖x a‖))) := by
  intro B
  let b : ℝ := 2 * a - t₀
  have hab : a ≤ b := by unfold b; linarith
  have hlen' : b - a ≤ 1 := by unfold b; linarith
  let x' : ℝ → E := fun τ => x (2 * a - τ)
  let v' : ℝ → E := fun τ => -v (2 * a - τ)
  let g' : ℝ → E := fun τ => -g (2 * a - τ)
  let F' : ℝ → E := fun τ => F (2 * a - τ)
  let b' : ℝ → ℝ := fun τ => b_wt (2 * a - τ)
  have hmap : ∀ τ ∈ Icc a b, 2 * a - τ ∈ Icc t₀ a := fun τ hτ =>
    ⟨by unfold b at hτ; linarith [hτ.2], by linarith [hτ.1]⟩
  have hv'_int : IntervalIntegrable v' volume a b := by
    have h := (hv_int.comp_sub_left (2 * a)).neg
    have h2 : 2 * a - a = a := by ring
    rw [h2] at h
    exact h.symm
  have hF'_int : IntervalIntegrable F' volume a b := by
    have h := hF_int.comp_sub_left (2 * a)
    have h2 : 2 * a - a = a := by ring
    rw [h2] at h
    exact h.symm
  have hb'_int : IntervalIntegrable b' volume a b := by
    have h := hb_int.comp_sub_left (2 * a)
    have h2 : 2 * a - a = a := by ring
    rw [h2] at h
    exact h.symm
  have hB_eq : ∫ τ in a..b, b' τ = B := by
    have h := intervalIntegral.integral_comp_sub_left b_wt (2 * a) (a := a) (b := b)
    have h1 : 2 * a - b = t₀ := by unfold b; ring
    have h2 : 2 * a - a = a := by ring
    rw [h1, h2] at h
    exact h
  have hF_eq_int : ∫ τ in a..b, ‖F' τ‖ = ∫ t in t₀..a, ‖F t‖ := by
    have h := intervalIntegral.integral_comp_sub_left (fun t => ‖F t‖) (2 * a) (a := a) (b := b)
    have h1 : 2 * a - b = t₀ := by unfold b; ring
    have h2 : 2 * a - a = a := by ring
    rw [h1, h2] at h
    exact h
  have hfwd := first_moment_estimate_forward (x := x') (v := v') (g := g') (F := F') (b_wt := b')
    hab hlen' hC hE₀ hv'_int hF'_int hb'_int
    (fun τ hτ => hb_nn (2 * a - τ) (hmap τ hτ))
    (fun s hs t ht => by
      have h1 := hx_eq (2 * a - s) (hmap s hs) (2 * a - t) (hmap t ht)
      have h2 := intervalIntegral.integral_comp_sub_left v (2 * a) (a := s) (b := t)
      rw [intervalIntegral.integral_symm (2 * a - s) (2 * a - t)] at h2
      have h3 : ∫ u in s..t, -v (2 * a - u) = -(∫ u in s..t, v (2 * a - u)) :=
        intervalIntegral.integral_neg
      simp only [x', v', h1, h3, h2, neg_neg])
    (fun t ht => by
      have h1 := hv_eq (2 * a - t) (hmap t ht)
      have h2 := intervalIntegral.integral_comp_sub_left F (2 * a) (a := a) (b := t)
      have h3 : 2 * a - a = a := by ring
      rw [h3, intervalIntegral.integral_symm a (2 * a - t)] at h2
      simp only [v', g', F', h3, h1, h2]
      abel)
    (fun t ht => hF_le (2 * a - t) (hmap t ht))
    (fun t ht => by
      have h1 : 2 * a - a = a := by ring
      simp only [v', g', h1, norm_neg]
      have : -g (2 * a - t) - -g a = -(g (2 * a - t) - g a) := by abel
      rw [this, norm_neg]
      exact hE₀_bound (2 * a - t) (hmap t ht))
  have hxa : ‖x' a‖ = ‖x a‖ := by simp [x', show 2 * a - a = a by ring]
  rw [hB_eq, hF_eq_int, hxa] at hfwd
  refine ⟨fun hMa => ?_, fun c hMc => ?_⟩
  · have hMa' : ∫ τ in a..b, |τ - a| * b' τ ≤ C := by
      have h := intervalIntegral.integral_comp_sub_left (fun t => |t - a| * b_wt t) (2 * a) (a := a) (b := b)
      have h1 : 2 * a - b = t₀ := by unfold b; ring
      have h2 : 2 * a - a = a := by ring
      rw [h1, h2] at h
      have heq : ∫ τ in a..b, |τ - a| * b' τ = ∫ τ in a..b, |2 * a - τ - a| * b_wt (2 * a - τ) := by
        refine intervalIntegral.integral_congr fun τ _ => ?_
        have : |2 * a - τ - a| = |τ - a| := by
          rw [show 2 * a - τ - a = -(τ - a) by ring, abs_neg]
        simp [b', this]
      rw [heq, h]; exact hMa
    obtain ⟨hv1, hF1⟩ := hfwd.1 hMa'
    refine ⟨fun t ht => ?_, hF1⟩
    have hτ : 2 * a - t ∈ Icc a b := ⟨by linarith [ht.2], by unfold b; linarith [ht.1]⟩
    have h := hv1 (2 * a - t) hτ
    simpa [v', show 2 * a - (2 * a - t) = t by ring] using h
  · have hMc' : ∫ τ in a..b, |τ - (2 * a - c)| * b' τ ≤ C := by
      have h := intervalIntegral.integral_comp_sub_left (fun t => |t - c| * b_wt t) (2 * a) (a := a) (b := b)
      have h1 : 2 * a - b = t₀ := by unfold b; ring
      have h2 : 2 * a - a = a := by ring
      rw [h1, h2] at h
      have heq : ∫ τ in a..b, |τ - (2 * a - c)| * b' τ =
          ∫ τ in a..b, |2 * a - τ - c| * b_wt (2 * a - τ) := by
        refine intervalIntegral.integral_congr fun τ _ => ?_
        have : |2 * a - τ - c| = |τ - (2 * a - c)| := by
          rw [show 2 * a - τ - c = -(τ - (2 * a - c)) by ring, abs_neg]
        simp [b', this]
      rw [heq, h]; exact hMc
    obtain ⟨hv2, hF2⟩ := hfwd.2 (2 * a - c) hMc'
    refine ⟨fun t ht => ?_, hF2⟩
    have hτ : 2 * a - t ∈ Icc a b := ⟨by linarith [ht.2], by unfold b; linarith [ht.1]⟩
    have h := hv2 (2 * a - t) hτ
    simpa [v', show 2 * a - (2 * a - t) = t by ring] using h

end Section1
end CoulombR3
