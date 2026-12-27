import NewtonI.Start.Crowd
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartDecay.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


theorem pattern_limit (F : NewtonBackground) (A b : ℝ) (k j : ℕ)
    (strict : (k:ℝ) < (j:ℝ)*(3*(1+b)/2)) :
    Tendsto (fun N : ℝ => N^k * chance F N A b ^ j) atTop (𝓝 0) := by
  have small := ((tendsto_const_nhds (x:=3 * payTail F A)).div_atTop
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).pow j
  have q := tendsto_rpow_neg_atTop (sub_pos.mpr strict)
  have u := small.mul q
  rw [mul_zero] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [Function.comp_apply,chance,mul_pow]
  rw [←Real.rpow_natCast x k,←Real.rpow_mul_natCast hx.le]
  rw [show -(j*(3*(1+b)/2)-k:ℝ) = k + -(3*(1+b)/2)*j by ring,Real.rpow_add hx]
  ring

theorem event_limit (F : NewtonBackground) {b σ : ℝ} (A : ℝ) (hb : 0 < b)
    (hs : σ ≤ 1/10) :
    Tendsto (fun N : ℝ => eventFee F N A b σ) atTop (𝓝 0) := by
  have a := pattern_limit F A b 3 2 (by push_cast; linarith)
  have d := pattern_limit F A (1-3*σ) 2 1 (by push_cast; linarith)
  have e := pattern_limit F A heavy 4 3 (by norm_num [heavy])
  have t := a.add (d.add (e.const_mul 3))
  simp only [mul_zero,zero_add,pow_one] at t
  apply t.congr
  intro x
  unfold eventFee
  ring

end
end NewtonI.Start
