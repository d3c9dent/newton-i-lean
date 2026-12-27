import NewtonI.Weights.Tail

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2

/-! Uniform polynomial losses in the geometric comparison factor and
the enhancement, including the constants of the negative interval. -/

structure Uniform {P : Pulse} (E : Extra P) (τ C : ℝ) : Prop extends Geometry P τ C where
  ℓ : P.ℓ⁻¹ ≤ C
  log : P.L ≤ C
  inv : P.Z⁻¹ ≤ C
  back : P.a⁻¹ ≤ C
  bound : E.R ≤ C

namespace Uniform
variable {P : Pulse} {E : Extra P} {τ C : ℝ} (U : Uniform E τ C)
include U

lemma power (j k : ℕ) (h : j ≤ k) : C^j ≤ C^k := pow_le_pow_right₀ U.one h

lemma Z : P.Z ≤ C :=
  (mul_le_of_le_one_left (log_pos_of_three_le P.sample).le P.cost_one).trans U.log

lemma factor : E.R * P.Z⁻¹ ≤ C^2 := by
  rw [sq]
  exact mul_le_mul U.bound U.inv (inv_pos.mpr P.ZZ).le U.pos.le

lemma convert {α : ℝ} (ha : 0 ≤ α) {x : ℝ} (h : P.Z*x ≤ α) :
    E.R*x ≤ C^2*α := by
  calc
    _ = E.R*P.Z⁻¹*(P.Z*x) := by rw [mul_assoc,inv_mul_cancel_left₀ P.ZZ.ne']
    _ ≤ E.R*P.Z⁻¹*α := mul_le_mul_of_nonneg_left h
      (mul_pos E.R_pos (inv_pos.mpr P.ZZ)).le
    _ ≤ _ := mul_le_mul_of_nonneg_right U.factor ha

lemma base_weight : P.amp τ ≤ 8*C^5*E.w := by
  refine (U.toGeometry.base E).trans ?_
  have hc := U.pos
  linarith [mul_le_mul_of_nonneg_right U.Z (mul_pos (pow_pos hc 4) E.w_pos).le]

lemma raw_upper : P.Z*P.raw.mass ≤ 41*C^4*P.amp τ := by
  have hh := U.toGeometry
  have hc := U.pos
  have ha := hh.AA
  have h₁ : P.ℓ⁻¹*(∫ t in (0:ℝ)..P.s, P.i t) ≤ 8*C^3*P.amp τ := by
    have h := mul_le_mul U.ℓ hh.impulse
      (intervalIntegral.integral_nonneg P.origin fun t _ => P.i_nn t) hc.le
    linarith [mul_le_mul_of_nonneg_right hh.pQ (mul_pos (pow_pos hc 2) ha).le]
  have h₂ : (∫ t in (0:ℝ)..P.s, P.W t) ≤ 32*C^4*P.amp τ := by
    linarith [hh.W_upper,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (log_pos_of_three_le P.sample).le U.log 2)
      (mul_pos (pow_pos hc 2) ha).le]
  rw [P.raw_mass,mul_div_cancel₀ _ P.ZZ.ne']
  linarith [hh.initial_mass,le_mul_of_one_le_left ha.le (one_le_pow₀ U.one (n:=4)),
    mul_le_mul_of_nonneg_right (U.power 3 4 (by decide)) ha.le]

lemma weight_cap : E.w ≤ 41*C^6*P.amp τ := by
  have hc := U.pos
  have ha := U.toGeometry.AA
  exact E.mass_bounds.2.trans ((U.convert (by positivity) U.raw_upper).trans_eq (by ring))

lemma tail_constants :
    (1+C)^2 + 32*P.L^2*C^4 ≤ 36*C^6 ∧ 8*P.ℓ⁻¹*C ≤ 36*C^6 := by
  have hc := U.pos
  constructor
  · linarith [pow_le_pow_left₀ (by positivity) (show 1+C ≤ 2*C by linarith [U.one]) 2,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (log_pos_of_three_le P.sample).le U.log 2)
        (pow_pos hc 4).le,U.power 2 6 (by decide)]
  · linarith [mul_le_mul_of_nonneg_right U.ℓ hc.le,U.power 2 6 (by decide),pow_pos hc 6]

lemma tail {M : ℝ} (hm : 1 ≤ M) :
    E.ω.μ.real (Geometry.outside τ (M*P.width τ)) ≤
      288*C^13*((M^2)⁻¹+P.r τ*P.Q)*E.w := by
  have ha := U.toGeometry.AA
  have hc := U.pos
  have hp := U.toGeometry.pp
  have hq := P.QQ
  have hx : 0 < (M^2)⁻¹+P.r τ*P.Q := by positivity
  have h : P.Z*P.raw.μ.real (Geometry.outside τ (M*P.width τ)) ≤
      36*C^6*((M^2)⁻¹+P.r τ*P.Q)*P.amp τ := by
    apply (U.toGeometry.raw_tail (zero_lt_one.trans_le hm)).trans
    linarith [mul_le_mul_of_nonneg_right U.tail_constants.1
      (show 0 ≤ P.amp τ*(M^2)⁻¹ by positivity),
      mul_le_mul_of_nonneg_right U.tail_constants.2 (show 0 ≤ P.r τ*P.Q*P.amp τ by positivity)]
  apply (E.apply_upper (Geometry.outside_meas _ _)).trans
  apply (U.convert (by positivity) h).trans
  linarith [mul_le_mul_of_nonneg_left U.base_weight
    (show 0 ≤ C^8*((M^2)⁻¹+P.r τ*P.Q) by positivity)]
end Uniform

end
end NewtonI.Weights
