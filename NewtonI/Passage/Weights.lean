import NewtonI.Passage.Integrated
import NewtonI.Weights.Enhance

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

namespace Arc
variable (P : Arc) {t : ℝ}

open Weights

structure Parameters where
  a : ℝ
  A₀ : ℝ
  back : 0 < a
  cost : 0 < A₀
  one : A₀ ≤ 1

lemma sample_three : 3 ≤ (P.n:ℝ) := by
  have h := P.small_mass.trans (pow_le_pow_left₀ P.QQ.le P.Q_one 3)
  have hn : 0 < (P.n:ℝ) := by exact_mod_cast P.sample
  rw [one_pow,m,inv_mul_le_iff₀ hn,mul_one] at h
  linarith [P.b_large,pow_le_pow_right₀ P.b_one (show 1 ≤ 3 by decide)]

lemma cont_q : ContinuousOn P.qAt P.J₀ := by
  have hi : ContinuousOn (fun t => ((P.n:ℝ) * ‖P.y t‖)⁻¹) P.J₀ :=
    (continuousOn_const.mul P.orbit.cy.norm).inv₀ fun _ h =>
      (mul_pos (by exact_mod_cast P.sample : 0 < (P.n:ℝ)) (P.rr h)).ne'
  exact continuousOn_const.inf ((P.orbit.cy.norm.add
    (P.orbit.cu.add P.orbit.cg).norm).add hi.sqrt)

def pulse (A : Parameters) : Pulse where
  n := P.n
  T := P.T
  s := P.s
  a := A.a
  A₀ := A.A₀
  r := P.r
  q := P.qAt
  sample := P.sample_three
  time := P.time
  origin := P.orbit.time
  duration := P.duration
  back := A.back
  cost := A.cost
  cost_one := A.one
  cr := P.orbit.cy.norm
  cq := P.cont_q
  rad _ h := P.rr h
  scale_lower _ h := scale_le_q P.sample (P.rr h) _
  scale_upper _ _ := q_le_one _ _ _

variable (A : Parameters)

lemma pulse_Q : (P.pulse A).Q = P.Q := by
  change q P.n (P.y 0) (P.u 0 + P.g 0) = P.Q
  rw [P.base,add_zero]

lemma pulse_init : (P.pulse A).start = P.m/(P.r 0^2*P.Q^2) := by
  rw [Pulse.start,P.pulse_Q]; rfl

lemma pulse_D : (P.pulse A).dStar.mass = P.m/(P.r 0^2*P.Q) +
    (∫ t in (0:ℝ)..P.s, P.D t) := by
  rw [Pulse.D_mass,P.pulse_Q]; rfl

def V := P.C*(1+Real.sqrt P.θ)
lemma V_ge : P.C ≤ P.V :=
  le_mul_of_one_le_right (by linarith [P.C_large]) (le_add_of_nonneg_right (Real.sqrt_nonneg _))
lemma V_one : 1 ≤ P.V := by linarith [P.V_ge,P.C_large]
lemma V_pos : 0 < P.V := zero_lt_one.trans_le P.V_one
lemma v_uniform (ht : t ∈ P.J₀) : ‖P.v t‖ ≤ P.V*P.Q := by
  have h : 6 * (Real.sqrt P.θ*P.Q) ≤ P.C * (Real.sqrt P.θ*P.Q) :=
    mul_le_mul_of_nonneg_right P.C_large (mul_nonneg (Real.sqrt_nonneg _) P.QQ.le)
  unfold C at h
  unfold V C
  linarith [P.velocity ht,P.fall_max ht,mul_pos P.MM P.QQ,P.fall_pos ht]

lemma radius_inc (ht : t ∈ P.J₀) : P.r t ≤ P.p + P.V*P.Q*|t-P.τ| := by
  have h := (convex_Icc 0 P.s).norm_image_sub_le_of_norm_hasDerivWithin_le P.orbit.dy
    (fun _ hx => P.v_uniform hx) P.nearest ht
  rw [Real.norm_eq_abs,norm_sub_rev] at h
  exact (norm_le_norm_add_norm_sub (P.y P.τ) (P.y t)).trans (add_le_add le_rfl h)

theorem radial_comparable (ht : t ∈ P.J₀) :
    P.p + P.Q*|t-P.τ| ≤ 121*P.r t ∧ P.r t ≤ P.V*(P.p + P.Q*|t-P.τ|) := by
  constructor
  · linarith [P.minimal _ ht,(P.lower ht).1]
  · linarith [P.radius_inc ht,le_mul_of_one_le_left P.pp.le P.V_one]

end Arc

end
end NewtonI.Passage
