import NewtonI.Physical.Restore

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles
open scoped Classical
set_option maxRecDepth 3200

open CoulombR3.Section2 Prefix

structure Costs (P : LocalTestParams) (N b M : ℝ) (K : ℕ) : Prop where
  sample : 3 ≤ N
  nn : 0 ≤ M
  smooth : 4*M ≤ N^(-(1/2:ℝ)+P.rho/12)
  edgeCharge : 4*((K:ℝ)+1)*charge N b 1 ≤ N^(-(1/2:ℝ)+P.rho/12)
  large : 2 ≤ N^(P.rho/12)

namespace Costs
variable {P : LocalTestParams} {N b M U q β : ℝ} {K : ℕ} (c : Costs P N b M K)

lemma root {x : ℝ} (hn : 0 < N) : Real.sqrt (N^x) = N^(x/2) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hn.le]
  congr 1
  ring

lemma split (hn : 0 < N) (hl : 0 ≤ Real.log N) (b U : ℝ) :
    charge N b U = charge N b 1 * Real.sqrt U := by
  unfold charge
  rw [mul_one,mul_assoc,← Real.sqrt_mul (div_nonneg hl hn.le),div_mul_eq_mul_div]

lemma rho_lt (P : LocalTestParams) : P.rho < 1/1000 := by
  have hs := P.sigma_le_ten_neg10
  norm_num at hs
  unfold LocalTestParams.rho
  linarith
lemma beta_low (P : LocalTestParams) (h : β ≤ P.a/100) : β ≤ P.lamStar := by
  rw [P.a_eq] at h
  linarith [P.hlamStar_lo,P.hlam_pos]

include c
lemma one : 1 ≤ N := by linarith [c.sample]
lemma pos : 0 < N := zero_lt_one.trans_le c.one

lemma estimate (h : 1 ≤ U) :
    2*loss N b M K U ≤ N^(-(1/2:ℝ)+P.rho/12)*Real.sqrt U := by
  have hr : 1 ≤ Real.sqrt U := by simpa using Real.sqrt_le_sqrt h
  rw [loss,split c.pos (log_pos_of_three_le c.sample).le]
  linarith only [mul_le_mul_of_nonneg_right c.edgeCharge (Real.sqrt_nonneg U),
    c.smooth,le_mul_of_one_le_right (Real.rpow_nonneg c.pos.le (-(1/2:ℝ)+P.rho/12)) hr]

lemma power {x : ℝ} (hx : 0 ≤ x) :
    2*loss N b M K (N^x) ≤ N^(-(1/2:ℝ)+P.rho/12+x/2) := by
  rw [Real.rpow_add c.pos,← root c.pos]
  exact c.estimate (Real.one_le_rpow c.one hx)

lemma star : 2*loss N b M K (N^P.lamStar) ≤ N^(-(1/2:ℝ)+P.lamStar) := by
  apply (c.power (show 0 ≤ P.lamStar by linarith [P.hlam_pos,P.hlamStar_lo])).trans
  apply Real.rpow_le_rpow_of_exponent_le c.one
  unfold LocalTestParams.rho LocalTestParams.sigma
  linarith [P.hlam_pos,P.hlamStar_lo]

lemma heavy : 2*loss N b M K (N^(3/10+P.deltaStar)) ≤ N^(-(3/10:ℝ)) := by
  apply (c.power (show 0 ≤ 3/10+P.deltaStar by linarith [P.hdelta_pos])).trans
  apply Real.rpow_le_rpow_of_exponent_le c.one
  have h := P.hlam_lt
  norm_num at h
  linarith [rho_lt P,P.hdelta_lt]

lemma threshold (hq : N^(-(1/3:ℝ)) ≤ q) (hb : β ≤ P.a/100) :
    N^β ≤ N^(1-P.rho)*(2*q)^2 := by
  have hp := Real.rpow_pos_of_pos c.pos (-(1/3:ℝ))
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le
    (show N^(-(1/3:ℝ)) ≤ 2*q by linarith) 2) (Real.rpow_nonneg c.pos.le _))
  rw [← Real.rpow_mul_natCast c.pos.le,← Real.rpow_add c.pos]
  apply Real.rpow_le_rpow_of_exponent_le c.one
  unfold LocalTestParams.a at hb
  push_cast
  linarith [rho_lt P]

lemma shell (hq : N^(-(1/3:ℝ)) ≤ q) :
    2*loss N b M K (N^(1-P.rho)*(2*q)^2) ≤ N^(-P.rho/3)*q := by
  have hp := (Real.rpow_pos_of_pos c.pos _).trans_le hq
  have hl := c.threshold hq (show 0 ≤ P.a/100 from by have := P.a_pos; positivity)
  rw [Real.rpow_zero] at hl
  apply (c.estimate hl).trans
  rw [Real.sqrt_mul (Real.rpow_nonneg c.pos.le _),Real.sqrt_sq (by positivity : 0 ≤ 2*q),
    root c.pos,← mul_assoc,← Real.rpow_add c.pos]
  have he : -(1/2:ℝ)+P.rho/12+(1-P.rho)/2 = -P.rho/3-P.rho/12 := by ring
  rw [he,Real.rpow_sub c.pos,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hp.le
  rw [div_mul_eq_mul_div,div_le_iff₀ (Real.rpow_pos_of_pos c.pos _)]
  exact mul_le_mul_of_nonneg_left c.large (Real.rpow_nonneg c.pos.le _)
end Costs

end
end NewtonI.Physical
