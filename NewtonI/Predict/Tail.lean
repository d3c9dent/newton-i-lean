import NewtonI.Predict.Near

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
lemma tail_calc (B : Budget N D W) (v : 0 < q) (hq : q⁻¹ ≤ N ^ ((1:ℝ)/6)) : 60000 * ((N * q^2 * width N)⁻¹) ≤ width N := by
  have hn := B.np
  have hw := B.wp
  rw [mul_inv_rev,mul_inv_rev,←inv_pow,width,←Real.rpow_neg hn.le,←Real.rpow_neg_one N]
  calc
    _ ≤ W * (N ^ (-(-(1:ℝ)/4)) *
         ((N^((1:ℝ)/6))^2 * N ^ (-1:ℝ))) := by
      have hc : 60000 ≤ W := by linarith only [B.big]
      have := hq
      gcongr
    _ = W ^ 1 * N^(-(5:ℝ)/12) := by
      rw [←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn,←Real.rpow_add hn,pow_one]
      push_cast
      ring_nf
    _ ≤ _ := B.absorb (by decide) (by norm_num)

namespace Hard
variable (L : Hard P bg e t)
include L

lemma tail_unit : 60000 * ((P.N * P.G.Q e^2 * width P.N)⁻¹) ≤ width P.N :=
  tail_calc L.toBudget (P.G.QQ e) L.Qinv

lemma tail_guess :
    (∫ r in {r | width P.N ≤ |r-max t 0|}, ‖guess P e t r‖) ≤ width P.N := by
  have h := L.launch.tail L.toBudget.width_pos L.initial_small
  rw [L.anchor_time] at h
  have q := P.G.QQ e
  have v := L.toBudget.width_pos
  have n := P.nn
  refine h.trans (le_trans ?_ L.tail_unit)
  change 4 * P.N⁻¹ / (qK P e t ^ 2 * width P.N) ≤ _
  refine (div_le_div_of_nonneg_left (by positivity)
    (by positivity : 0 < (P.G.Q e/6)^2*width P.N)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) L.compare.1 2) v.le)).trans ?_
  field_simp
  norm_num

lemma tail_true :
    (∫ r in P.P.J ∩ {r | width P.N / 2 ≤ |r-P.G.τ e|}, ‖P.P.force e.l e.r r‖) ≤
      width P.N := by
  have h := (P.arc L.stop L.passing).impulsetail (half_pos L.toBudget.width_pos)
  rw [P.arc_Q] at h
  have f : (fun r => ‖P.P.force e.l e.r r‖) = (P.arc L.stop L.passing).i := by
    funext r
    rw [Prefix.force,pairForce,norm_smul,norm_neg,
      Real.norm_of_nonneg (by positivity : 0 ≤ (A.n:ℝ)⁻¹),norm_coulombK]; rfl
  rw [f]
  refine h.trans ((mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)).trans
    (le_trans ?_ L.tail_unit))
  have q := P.G.QQ e
  have v := L.toBudget.width_pos
  have n := P.nn
  change 28800 * (P.N*P.G.Q e^2*(width P.N/2))⁻¹ ≤ _
  field_simp
  norm_num

end Hard

end
end NewtonI.Predict


