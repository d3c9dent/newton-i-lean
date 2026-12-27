import NewtonI.Start.Expectation
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartCalibration.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


variable {b : ℝ}

def level (N b : ℝ) := N * Real.log N * N^b
def rootLevel (N b : ℝ) := Real.sqrt (Real.log N) * N^((1+b)/2)
def weight (F : NewtonBackground) (N A : ℝ) (z : Pt) := energy F N A z / (N*Real.log N)
def chance (F : NewtonBackground) (N A b : ℝ) :=
  (3 * payTail F A / Real.sqrt (Real.log N)) * N ^ (-(3*(1+b)/2))

lemma weight_meas (F : NewtonBackground) (N A : ℝ) : Measurable (weight F N A) :=
  (energy_meas F N A).div_const _
lemma weight_neg (F : NewtonBackground) (N A : ℝ) (z : Pt) :
    weight F N A (-z) = weight F N A z := by simp [weight,energy_neg]
lemma weight_nn (hN : 1 ≤ N) (ha : 0 < A) (F : NewtonBackground) (z : Pt) :
    0 ≤ weight F N A z :=
  div_nonneg (energy_nn F N ha _) (mul_nonneg (by linarith) (Real.log_nonneg hN))

lemma weight_iff (hN : 1 < N) (F : NewtonBackground) (A b : ℝ) (z : Pt) :
    N^b ≤ weight F N A z ↔ level N b ≤ energy F N A z := by
  rw [weight,le_div_iff₀ (mul_pos (by linarith) (Real.log_pos hN)),mul_comm,level]

lemma root_sq (hN : 1 ≤ N) (b : ℝ) : rootLevel N b ^ 2 = level N b := by
  have np : 0 < N := by linarith
  rw [rootLevel,mul_pow,Real.sq_sqrt (Real.log_nonneg hN),←Real.rpow_mul_natCast np.le]
  push_cast
  rw [show (1+b)/2 * 2 = 1+b by ring,Real.rpow_add np, Real.rpow_one,level]
  ring

lemma root_est (hN : 1 ≤ N) (hl : 1 ≤ Real.log N) (hb : -1 ≤ b) (bt : b ≤ 1) :
    1 ≤ rootLevel N b ∧ 1 + Real.log (rootLevel N b) ≤ 3 * Real.log N := by
  have np : 0 < N := by linarith
  have lp : 0 < Real.log N := by linarith
  constructor
  · exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hl)
      (Real.one_le_rpow hN (by linarith))
  rw [rootLevel,Real.log_mul (by positivity) (by positivity),Real.log_sqrt lp.le,Real.log_rpow np]
  nlinarith [Real.log_le_sub_one_of_pos lp]

lemma chance_nn (F : NewtonBackground) (hN : 1 ≤ N) (ha : 0 < A) (b : ℝ) :
    0 ≤ chance F N A b := by
  have hn := (pay_nn F ha).2
  unfold chance; positivity

theorem weight_probability (F : NewtonBackground) (hN : 1 ≤ N) (hl : 1 ≤ Real.log N)
    (ha : 0 < A) (hb : -1 ≤ b) (bt : b ≤ 1) (x : Pt) :
    (∫⁻ y, exceed F N A (level N b) (x-y) ∂law F) ≤ ENNReal.ofReal (chance F N A b) := by
  have np : 0 < N := by linarith
  have lp : 0 < Real.log N := by linarith
  have pn := (pay_nn F ha).2
  obtain ⟨e,l⟩ := root_est hN hl hb bt
  rw [←root_sq hN]
  refine (probability_law F N ha e x).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left l pn)
    (by positivity : 0 ≤ (rootLevel N b)^3)).trans (le_of_eq ?_)
  rw [rootLevel,mul_pow,←Real.rpow_mul_natCast np.le,chance,Real.rpow_neg np.le]
  push_cast
  rw [show (1+b)/2 * 3 = 3*(1+b)/2 by ring,
    pow_succ,Real.sq_sqrt lp.le]
  field_simp

end
end NewtonI.Start
