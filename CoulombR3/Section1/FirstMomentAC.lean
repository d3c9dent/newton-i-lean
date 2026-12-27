import CoulombR3.Section1.FirstMoment
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
open MeasureTheory Set Filter
open scoped Interval
namespace CoulombR3.Section1

private theorem ac_increment {a b : ℝ} (hab : a ≤ b) {x v : ℝ → R3}
    (hac : AbsolutelyContinuousOnInterval x a b)
    (hv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (v t) t)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    IntervalIntegrable v volume s t ∧ x t - x s = ∫ u in s..t, v u := by
  let L : R3 ≃L[ℝ] (Fin 3 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let p : Fin 3 → R3 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  rw [← uIcc_of_le hab] at hv hs ht
  have sub := uIcc_subset_uIcc hs ht
  have coord (i : Fin 3) := ((p i).lipschitzWith.comp_absolutelyContinuousOnInterval hac).mono sub
  have eq (i : Fin 3) : deriv (p i ∘ x) =ᵐ[volume.restrict (Ι s t)] (fun u => p i (v u)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (uIoc_subset_uIcc.trans sub) hv] with r hr
    exact ((p i).hasFDerivAt.comp_hasDerivAt r hr).deriv
  have hi : IntervalIntegrable v volume s t := by
    rw [intervalIntegrable_iff,IntegrableOn,← L.integrable_comp_iff,integrable_pi_iff]
    intro i
    exact intervalIntegrable_iff.mp ((coord i).intervalIntegrable_deriv.congr_ae (eq i))
  refine ⟨hi,L.injective ?_⟩
  funext i
  change p i (x t - x s) = p i (∫ u in s..t, v u)
  rw [map_sub,← (p i).intervalIntegral_comp_comm hi,
    ← intervalIntegral.integral_congr_ae_restrict (eq i)]
  exact (coord i).integral_deriv_eq_sub.symm

private theorem force_int {a b : ℝ} (hab : a ≤ b) {x F : ℝ → R3} {w : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval x a b)
    (hf : AEStronglyMeasurable F (volume.restrict (Icc a b)))
    (hw : IntervalIntegrable w volume a b)
    (h : ∀ t ∈ Icc a b, ‖F t‖ ≤ w t * ‖x t‖) :
    IntervalIntegrable F volume a b := by
  have hx := hac.continuousOn.norm
  rw [uIcc_of_le hab] at hx
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hw ⊢
  apply Integrable.mono' (hw.mul_continuousOn hx isCompact_Icc) hf
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact h t ht

theorem first_moment_estimate_forward_ac
    {a b C E₀ : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1) (hC : 0 ≤ C) (hE₀ : 0 ≤ E₀)
    {x v g F : ℝ → R3} {b_wt : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval x a b)
    (hv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (v t) t)
    (hf : AEStronglyMeasurable F (volume.restrict (Icc a b)))
    (hb_int : IntervalIntegrable b_wt volume a b)
    (hb_nn : ∀ t ∈ Icc a b, 0 ≤ b_wt t)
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
  exact first_moment_estimate_forward hab hlen hC hE₀
    (ac_increment hab hac hv ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩).1
    (force_int hab hac hf hb_int hF_le) hb_int hb_nn
    (fun _ hs _ ht => (ac_increment hab hac hv hs ht).2) hv_eq hF_le hE₀_bound

theorem first_moment_estimate_backward_ac
    {t₀ a C E₀ : ℝ} (hta : t₀ ≤ a) (hlen : a - t₀ ≤ 1) (hC : 0 ≤ C) (hE₀ : 0 ≤ E₀)
    {x v g F : ℝ → R3} {b_wt : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval x t₀ a)
    (hv : ∀ᵐ t ∂volume.restrict (Icc t₀ a), HasDerivAt x (v t) t)
    (hf : AEStronglyMeasurable F (volume.restrict (Icc t₀ a)))
    (hb_int : IntervalIntegrable b_wt volume t₀ a)
    (hb_nn : ∀ t ∈ Icc t₀ a, 0 ≤ b_wt t)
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
  exact first_moment_estimate_backward hta hlen hC hE₀
    (ac_increment hta hac hv ⟨le_rfl,hta⟩ ⟨hta,le_rfl⟩).1
    (force_int hta hac hf hb_int hF_le) hb_int hb_nn
    (fun _ hs _ ht => (ac_increment hta hac hv hs ht).2) hv_eq hF_le hE₀_bound
end CoulombR3.Section1
