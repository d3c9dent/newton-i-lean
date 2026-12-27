import NewtonI.Kepler.Sundman

/-! The physical Kepler orbit and its radial oscillator, with a bounded
tidal force. No chart or choice of a lift is needed. -/
open Set Function MeasureTheory
open scoped RealInnerProductSpace Topology
open CoulombR3.Section1
namespace NewtonI.Kepler
open Pair
noncomputable section
set_option maxHeartbeats 900000

structure Arc where
  T : ℝ
  H : ℝ
  q : ℝ
  K : ℝ
  y : ℝ → R3
  v : ℝ → R3
  F : ℝ → R3
  reg : Regime T H q K y v F

namespace Arc
variable (P : Arc) {t : ℝ}
abbrev I := Icc 0 P.T
def r (t : ℝ) := ‖P.y t‖
def a (t : ℝ) := Real.sqrt (P.r t)
def h := en 1 P.y P.v
def α (t : ℝ) := ⟪P.y t,P.v t⟫
def L (t : ℝ) := P.α t • P.v t - (2/P.r t) • P.y t
def m (t : ℝ) := 2+2*P.h t*P.r t

lemma q1 : 1 ≤ P.q := P.reg.freq
lemma K1 : 1 ≤ P.K := P.reg.large
lemma qpos : 0 < P.q := zero_lt_one.trans_le P.q1
lemma Kpos : 0 < P.K := zero_lt_one.trans_le P.K1
lemma Hnn : 0 ≤ P.H := P.reg.orbit.strength
lemma time : 0 ≤ P.T := P.reg.orbit.time
lemma short : P.T ≤ 1 := P.reg.short
lemma rpos (ht : t ∈ P.I) : 0 < P.r t := P.reg.orbit.pos t ht
lemma apos (ht : t ∈ P.I) : 0 < P.a t := Real.sqrt_pos.mpr (P.rpos ht)
lemma a2 (t : ℝ) : P.a t ^ 2 = P.r t := Real.sq_sqrt (norm_nonneg _)
lemma cy : ContinuousOn P.y P.I := P.reg.orbit.cy
lemma cv : ContinuousOn P.v P.I := P.reg.orbit.cu
lemma cr : ContinuousOn P.r P.I := P.cy.norm
lemma ca : ContinuousOn P.a P.I := P.cr.sqrt
lemma cF : ContinuousOn P.F P.I := P.reg.orbit.cF
lemma ch : ContinuousOn P.h P.I := P.reg.orbit.ce
lemma cα : ContinuousOn P.α P.I := P.cy.inner P.cv
lemma energy (t : ℝ) : ‖P.v t‖^2 = 2*P.h t + 4/P.r t := by
  simpa only [h,r,mul_one,div_eq_mul_inv] using Orbit.energy_exact 1 P.y P.v t

lemma dy (ht : t ∈ P.I) : Sigma (P.r t) P.y (P.r t • P.v t) P.I t :=
  Sigma.of_deriv (P.rpos ht) (P.reg.orbit.dy_zero ht)

lemma dr (ht : t ∈ P.I) : Sigma (P.r t) P.r (P.α t) P.I t := by
  refine ((P.dy ht).norm (P.rpos ht)).eq ?_
  rw [real_inner_smul_right]
  change P.r t * P.α t / P.r t = _
  exact mul_div_cancel_left₀ _ (P.rpos ht).ne'

lemma da (ht : t ∈ P.I) : Sigma (P.r t) P.a (P.α t/(2*P.a t)) P.I t :=
  (P.dr ht).sqrt (P.rpos ht).ne'

lemma dv (ht : t ∈ P.I) :
    Sigma (P.r t) P.v ((-2/P.r t^2) • P.y t + P.r t • P.F t) P.I t := by
  refine (Sigma.of_deriv (P.rpos ht) (P.reg.orbit.du t ht)).eq ?_
  rw [acceleration,coulombK,smul_add,smul_smul,smul_smul]
  have hr := P.rpos ht
  change (P.r t * -(2*1) * (P.r t ^ 3)⁻¹) • P.y t + _ = _
  rw [show P.r t * -(2*1) * (P.r t ^ 3)⁻¹ = -2/P.r t^2 by field_simp]

lemma dh (ht : t ∈ P.I) : Sigma (P.r t) P.h (P.r t * ⟪P.v t,P.F t⟫) P.I t :=
  Sigma.of_deriv (P.rpos ht) (P.reg.orbit.de_zero ht)

lemma dα (ht : t ∈ P.I) :
    Sigma (P.r t) P.α (P.m t + P.r t*⟪P.y t,P.F t⟫) P.I t := by
  refine (Sigma.of_deriv (P.rpos ht) (P.reg.orbit.dvirial ht)).eq ?_
  have hr := P.rpos ht
  change P.r t*(2*P.h t+2*(P.r t)⁻¹+_) = _
  unfold m
  field_simp
  ring

lemma dm (ht : t ∈ P.I) :
    Sigma (P.r t) P.m (2*P.h t*P.α t+2*P.r t^2*⟪P.v t,P.F t⟫) P.I t := by
  refine ((Sigma.const (2:ℝ)).add (((P.dh ht).times 2).mul (P.dr ht))).eq ?_
  ring

lemma dL (ht : t ∈ P.I) :
    Sigma (P.r t) P.L ((2*P.h t*P.r t) • P.v t +
      P.r t • (⟪P.y t,P.F t⟫ • P.v t + P.α t • P.F t)) P.I t := by
  have h := (Sigma.const (2:ℝ)).div (P.dr ht) (P.rpos ht).ne'
  refine (((P.dα ht).smul (P.dv ht)).sub (h.smul (P.dy ht))).eq ?_
  have hr := P.rpos ht
  unfold m
  ext i
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp
  ring

end Arc
end
end NewtonI.Kepler
