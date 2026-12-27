import NewtonI.Start.Calibration
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartBoost.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


def heavy : ℝ := -1/100
def premium : ℝ := 1/20

def boosted (F : NewtonBackground) (N A : ℝ) (z : Pt) :=
  weight F N A z * (if N^heavy ≤ weight F N A z then N^premium else 1)
def boostFee (F : NewtonBackground) (A : ℝ) := payMean F A + 9 * payTail F A

lemma boosted_meas (F : NewtonBackground) (N A : ℝ) : Measurable (boosted F N A) :=
  (weight_meas F N A).mul (Measurable.ite (measurableSet_le measurable_const (weight_meas F N A))
    measurable_const measurable_const)

lemma boosted_neg (F : NewtonBackground) (N A : ℝ) (z : Pt) :
    boosted F N A (-z) = boosted F N A z := by simp [boosted,weight_neg]

lemma boosted_nn (hN : 1 ≤ N) (ha : 0 < A) (F : NewtonBackground) (z : Pt) :
    0 ≤ boosted F N A z := mul_nonneg (weight_nn hN ha F z) (by split <;> positivity)

lemma boost_num (F : NewtonBackground) (hN : 1 ≤ N) (hl : 1 ≤ Real.log N) (ha : 0 < A) :
    N^premium * (payTail F A * (1+Real.log (rootLevel N heavy)) / rootLevel N heavy) ≤
      9 * payTail F A := by
  have np : 0 < N := by linarith
  have pn := (pay_nn F ha).2
  obtain ⟨e,l⟩ := root_est hN hl (b:=heavy) (by norm_num [heavy]) (by norm_num [heavy])
  have h : Real.log N ≤ 3*N^(1/3:ℝ) := by
    have q := Real.log_le_sub_one_of_pos (by positivity : 0 < N^(1/3:ℝ))
    rw [Real.log_rpow np] at q
    linarith
  have k : N^premium * N^(1/3:ℝ) ≤ rootLevel N heavy := by
    rw [←Real.rpow_add np]
    refine (Real.rpow_le_rpow_of_exponent_le hN
      (show premium + 1/3 ≤ (1+heavy)/2 by norm_num [premium,heavy])).trans ?_
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr hl)
  rw [←mul_div_assoc,div_le_iff₀ (by linarith : 0 < rootLevel N heavy)]
  calc
    _ ≤ N^premium * (payTail F A * (9*N^(1/3:ℝ))) := by gcongr; linarith
    _ = 9 * payTail F A * (N^premium * N^(1/3:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left k (by positivity)

lemma boost_point (F : NewtonBackground) (hN : 1 < N) (A : ℝ) (z : Pt) :
    ENNReal.ofReal (N*Real.log N) * ENNReal.ofReal (boosted F N A z) ≤
      ENNReal.ofReal (energy F N A z) +
      ENNReal.ofReal (N^premium) * truncated F N A (rootLevel N heavy) z := by
  have np : 0 < N := by linarith
  have lp := Real.log_pos hN
  simp only [boosted,weight_iff hN,truncated,root_sq hN.le]
  rw [weight,←ENNReal.ofReal_mul (by positivity),
    ←mul_assoc,mul_div_cancel₀ _ (by positivity)]
  split
  next h =>
    rw [mul_comm,ENNReal.ofReal_mul (by positivity)]
    exact le_add_self
  next => simp

end
end NewtonI.Start
