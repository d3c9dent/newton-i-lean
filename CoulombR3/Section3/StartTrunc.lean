import CoulombR3.Section3.StartVolume
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Start
open Section1 Section2 SimpleGraph Counting
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : ExtendedBackground}


lemma trunc_num (hR : 1 ≤ R) (ha : 0 < A) (ht : 1 ≤ t) :
    ENNReal.ofReal (nearFee A R * (1/t)) +
      ENNReal.ofReal (farFee A R / t * (2 + Real.log (R/(1/t)) / Real.log 2)) ≤
      ENNReal.ofReal (truncFee A R * (1 + Real.log t) / t) := by
  have rp : 0 < R := by linarith
  have tp : 0 < t := by linarith
  have lr := Real.log_nonneg hR
  have lt := Real.log_nonneg ht
  have ln := Real.log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨p,q,_⟩ := fees hR ha
  have e : Real.log (R / (1/t)) = Real.log R + Real.log t := by
    rw [one_div,div_inv_eq_mul,Real.log_mul rp.ne' tp.ne']
  rw [e,←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have eq : 2 + (Real.log R + Real.log t) / Real.log 2 ≤
      (2 + (Real.log R+1)/Real.log 2) * (1+Real.log t) := by
    field_simp
    nlinarith
  unfold truncFee
  have g := mul_le_mul_of_nonneg_left eq q
  rw [mul_one_div, div_mul_eq_mul_div, ←add_div, div_le_div_iff_of_pos_right tp]
  nlinarith [mul_nonneg p lt]

lemma truncated_vol (N : ℝ) (hR : 1 ≤ R) (ha : 0 < A) (ht : 1 ≤ t) :
    (∫⁻ z in box R, tail N A t z) ≤ ENNReal.ofReal (truncFee A R * (1+Real.log t) / t) := by
  have cover : FreePin.ball R ⊆ FreePin.ball (1/t) ∪ FreePin.ann (1/t) R := by
    intro x hx
    simp [FreePin.ball,FreePin.ann] at hx ⊢
    exact (le_total ‖x‖ t⁻¹).imp_right fun a => ⟨a,hx⟩
  rw [box_fubini (tail_meas N A t)]
  refine (lintegral_mono_set cover).trans ((lintegral_union_le _ _ _).trans ?_)
  have f (z : PhasePoint) : tail N A t z ≤ ENNReal.ofReal (Y N A z) := by
    unfold tail; split <;> simp
  refine (add_le_add (nearby hR ha (by positivity : 0 < 1/t) f)
    (faraway N hR ha ht)).trans (trunc_num hR ha ht)

end
end CoulombR3.Section3.Start
