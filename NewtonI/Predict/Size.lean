import NewtonI.Predict.Radius

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical RealInnerProductSpace
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Predict
open Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 85000
variable {m ρ R S T a b c d s t u v w k r q p N X Y Z D W M : ℝ} {x y : R3}

open Physical Physical.Trial Physical.Prefix Weights
open scoped Interval
open CoulombR3.Section3.TreeVolume (pre)
variable {A : Cover.Family} {P Q : Trial A} {e : Edge A.n} {bg : Background} {err : ℝ}
  {he : 0 < err} {z : RoughPin}
namespace Hard
variable (L : Hard P bg e t)
include L

lemma spin_time : |min t 0| ≤ width P.N/2 := by
  have y : |min t 0| ≤ |t-P.G.τ e| := by
    rcases le_total t 0 with z|z
    · have h : 0 ≤ P.G.τ e := (P.G.nearest e).1
      rw [min_eq_left z,abs_of_nonpos z,abs_of_nonpos (by linarith only [z,h] : t-P.G.τ e ≤ 0)]
      linarith only [h]
    rw [min_eq_right z,abs_zero]
    exact abs_nonneg _
  have a : 2 * slack bg A ≤ 100 * slack bg A ^ 2 := by nlinarith only [L.big]
  linarith only [y,L.near,L.scale,mul_le_mul_of_nonneg_right a (P.G.hh e).le]

lemma speed :
    ‖P.P.v e.l e.r (max t 0)‖ ≤ 12 * slack bg A ^ 2 * P.G.Q e := by
  have hq := P.G.QQ e
  have hu := L.toBudget.unit
  have hw := L.toBudget.wp
  have he := (P.arc L.stop L.passing).velocity L.anchor
  have hf := (P.arc L.stop L.passing).fall_max L.anchor
  rw [P.arc_Q,P.arc_theta] at hf
  rw [P.arc_Q] at he
  have hm : 0 < A.M := zero_lt_one.trans_le A.mass
  have hv : (3+2*A.H)*(2*A.M) ≤ 10*slack bg A^2 := by
    have x := L.mass
    have y := L.tide
    have ht := A.field.nn
    nlinarith only [mul_le_mul y x hm.le hw.le,x,hu,pow_le_pow_right₀ hu (by decide : 1 ≤ 2)]
  have hh : Real.sqrt (P.G.θ e) ≤ slack bg A^2 :=
    (Real.sqrt_le_iff.mpr ⟨hw.le,(L.theta.trans L.small).trans (by
      simpa using pow_le_pow_right₀ hu (show 1 ≤ 2 by decide))⟩ : Real.sqrt (P.G.θ e) ≤ slack bg A).trans
      (by simpa using pow_le_pow_right₀ hu (show 1 ≤ 2 by decide))
  rw [←P.P.ug]
  refine he.trans ?_
  change (3+2*A.H)*(2*A.M)*P.G.Q e+2*_ ≤ _
  linarith only [mul_le_mul_of_nonneg_right hv hq.le,hf,mul_le_mul_of_nonneg_right hh hq.le]

lemma place : ‖P.P.y e.l e.r (max t 0)‖ ≤ 4*slack bg A*P.G.Q e := by
  have h := (P.arc L.stop L.passing).radius_max L.anchor
  rw [P.arc_Q] at h
  refine h.trans ?_
  change 2*(2*A.M)*_ ≤ _
  linarith only [mul_le_mul_of_nonneg_right L.mass (P.G.QQ e).le]

lemma magnitude :
    ‖(token P e t).2.1‖ + ‖(token P e t).2.2‖ + (∫ u, ‖guess P e t u‖) ≤
      slack bg A ^ 4 * qK P e t := by
  have hw := L.toBudget.wp
  have ho := L.toBudget.unit
  have hn := P.nn
  have hd := L.toBudget.dp
  have hq : 0 < qK P e t := (model P).speed_pos _
  have hi : (∫ u, ‖guess P e t u‖) ≤ 4 * slack bg A ^ 2 * qK P e t := by
    refine L.launch.total.trans (mul_le_mul_of_nonneg_right ?_ hq.le)
    change 4*P.N⁻¹/(P.N⁻¹/(depth P)^2) ≤ _
    rw [show 4*P.N⁻¹/(P.N⁻¹/(depth P)^2) = 4*(depth P)^2 by field_simp]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le L.small 2) (by norm_num)
  have h : ‖(token P e t).2.1‖ ≤
      ‖P.P.y e.l e.r (max t 0)‖ + ‖P.P.v e.l e.r (max t 0)‖ := by
    change ‖P.P.y e.l e.r (max t 0)+min t 0 • P.P.v e.l e.r (max t 0)‖ ≤ _
    refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith only [L.spin_time,L.toBudget.width_small])
  have c : slack bg A ≤ slack bg A ^ 2 := by nlinarith only [ho]
  have b : (172:ℝ) * slack bg A ^ 2 ≤ slack bg A ^ 4 := by
    rw [show slack bg A ^ 4 = slack bg A ^ 2 * slack bg A ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [c,L.big]) (sq_nonneg _)
  change ‖(token P e t).2.1‖ + ‖P.P.v e.l e.r (max t 0)‖ + _ ≤ _
  linarith only [hi,h,L.speed,L.place,mul_le_mul_of_nonneg_right c (P.G.QQ e).le,
    mul_le_mul_of_nonneg_left L.compare.1 (sq_nonneg (slack bg A)),mul_le_mul_of_nonneg_right b hq.le]

end Hard

end
end NewtonI.Predict

