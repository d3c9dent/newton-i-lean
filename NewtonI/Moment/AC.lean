import CoulombR3.Section1.FirstMomentAC

/-! The coordinate FTC and force-integrability proofs below are copied
from CoulombR3.Section1.FirstMomentAC. Their original declarations are
private. The two original one-centre theorems remain shared. -/
open MeasureTheory Set Filter
open scoped Interval
open CoulombR3.Section1
namespace NewtonI.Moment

theorem ac_increment {a b : ℝ} (hab : a ≤ b) {x v : ℝ → R3}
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

theorem force_int {a b : ℝ} (hab : a ≤ b) {x F : ℝ → R3} {w : ℝ → ℝ}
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

alias firstmoment_forward := CoulombR3.Section1.first_moment_estimate_forward_ac
alias firstmoment_backward := CoulombR3.Section1.first_moment_estimate_backward_ac

end NewtonI.Moment
