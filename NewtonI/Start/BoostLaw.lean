import NewtonI.Start.Boost
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartBoostLaw.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


theorem boosted_law (F : NewtonBackground) (hN : 1 < N) (hl : 1 ≤ Real.log N)
    (ha : 0 < A) (x : Pt) :
    (∫⁻ y, ENNReal.ofReal (boosted F N A (x-y)) ∂law F) ≤
      ENNReal.ofReal (boostFee F A / (N*Real.log N)) := by
  have lp := Real.log_pos hN
  have np : 0 < N := by linarith
  obtain ⟨a,b⟩ := pay_nn F ha
  let t := rootLevel N heavy
  have tp : 1 ≤ t := (root_est hN.le hl (b:=heavy) (by norm_num [heavy]) (by norm_num [heavy])).1
  have me : Measurable (fun y => ENNReal.ofReal (boosted F N A (x-y))) :=
    (boosted_meas F N A).ennreal_ofReal.comp (measurable_const.sub measurable_id)
  have mt : Measurable (fun y => truncated F N A t (x-y)) :=
    (truncated_meas F N A t).comp (measurable_const.sub measurable_id)
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr
    (by positivity : 0 < N*Real.log N)) ENNReal.ofReal_ne_top).mp
  rw [←lintegral_const_mul _ me, ←ENNReal.ofReal_mul (by positivity),
    mul_div_cancel₀ _ (by positivity),boostFee,ENNReal.ofReal_add a (by positivity)]
  refine (lintegral_mono (μ:=law F) (fun y => boost_point F hN A (x-y))).trans ?_
  rw [lintegral_add_right _ (mt.const_mul _),lintegral_const_mul _ mt]
  apply add_le_add (mean_law F N ha x)
  refine (mul_le_mul_right (tail_law F N ha tp x) _).trans ?_
  rw [←ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (boost_num F hN.le hl ha)

theorem initial_law (F : NewtonBackground) (_hN : 1 ≤ N) (ha : 0 < A) (x : Pt) :
    (∫⁻ y, ENNReal.ofReal (weight F N A (x-y)) ∂law F) ≤
      ENNReal.ofReal (payMean F A / (N*Real.log N)) := by
  have a := (pay_nn F ha).1
  simp_rw [weight,div_eq_mul_inv,ENNReal.ofReal_mul (energy_nn _ _ ha _)]
  rw [lintegral_mul_const _ (by exact (energy_meas F N A).ennreal_ofReal.comp (measurable_const.sub measurable_id)),ENNReal.ofReal_mul a]
  exact mul_le_mul_left (mean_law F N ha x) _

end
end NewtonI.Start
