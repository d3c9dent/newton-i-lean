import NewtonI.Predict.Parameters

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

namespace Budget
variable (B : Budget N D W)
include B
lemma unit : 1 ≤ W := by linarith only [B.big]
lemma np : 0 < N := zero_lt_one.trans_le B.one
lemma wp : 0 < W := zero_lt_one.trans_le B.unit
lemma dp : 0 < D := by linarith only [B.low]

lemma absorb {j : ℕ} (hj : j ≤ 100) (h : 1/1000 + a ≤ b) :
    W^j * N^a ≤ N^b := by
  have hn := B.np
  exact (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ B.unit hj).trans B.pay)
    (Real.rpow_nonneg hn.le a)).trans (by rw [←Real.rpow_add hn]; exact Real.rpow_le_rpow_of_exponent_le B.one h)

lemma plain {j : ℕ} (hj : j ≤ 100) (h : 1/1000 ≤ b) : W^j ≤ N^b :=
  (pow_le_pow_right₀ B.unit hj).trans
    (B.pay.trans (Real.rpow_le_rpow_of_exponent_le B.one h))

lemma width_pos : 0 < width N := Real.rpow_pos_of_pos B.np _
lemma width_small : width N ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos B.one (by norm_num)

lemma cost (hx : 0 ≤ X) (hX : X ≤ 16*(3456002*W+W*(1728002*W)))
    (hY : Y ≤ 16*(3456002*(1+Real.log D))) :
    3*((1+X)*(1+X))*(3*N^(-(3:ℝ)/10))*Real.exp (2*(2+Y+Y)) ≤ width N := by
  have h₁ : 1+X ≤ W^3 := by
    have hw := B.big
    have hs := B.unit
    nlinarith only [hw,hs,hX,mul_le_mul_of_nonneg_right hw (sq_nonneg W),
      pow_le_pow_right₀ hs (show 1 ≤ 2 by decide),one_le_pow₀ hs (n:=2)]
  have h₂ : Real.exp (2*(2+Y+Y)) ≤ W^2 :=
    (Real.exp_le_exp.mpr (by linarith only [hY] :
      2*(2+Y+Y) ≤ 4+221184128*(1+Real.log D))).trans B.loss
  have hw := B.wp
  have hn := B.np
  calc
    _ ≤ 3*(W^3*W^3)*(3*N^(-(3:ℝ)/10))*W^2 := by gcongr
    _ = 9*(W^8*N^(-(3:ℝ)/10)) := by ring
    _ ≤ W*(W^8*N^(-(3:ℝ)/10)) := by gcongr; linarith only [B.big]
    _ = W^9*N^(-(3:ℝ)/10) := by ring
    _ ≤ _ := B.absorb (by decide) (by norm_num)
end Budget

structure Hard (P : Trial A) (bg : Background) (e : Edge A.n) (t : ℝ) : Prop
    extends Prepared P bg where
  stop : P.Stopped
  heavy : P.N ^ (7 / 10 : ℝ) < P.G.w e
  pin : t ∈ edgeSupport P e
  near : |t-P.G.τ e| ≤ slack bg A * P.G.h e

namespace Hard
variable (L : Hard P bg e t)
include L
lemma iso : P.G.isolated P.L e := by
  have h := P.L.hlam_lt
  norm_num at h
  exact (P.proposition_local L.stop).large e
    ((Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [h])).trans L.heavy.le)

lemma passing : P.passing e := by
  refine ⟨L.iso,fun h => L.heavy.not_ge ?_⟩
  have m := P.L.hlam_lt
  norm_num at m
  exact (((P.proposition_local L.stop).fusion _ (P.binary_fuse h)).2.2.1).trans (Real.rpow_le_rpow_of_exponent_le P.one
      (by linarith only [m,P.L.hnu_lt]))

lemma theta : P.G.θ e ≤ depth P := P.penetration L.stop L.passing
lemma K : P.K ≤ slack bg A := P.pin_K_bound L.matchC A.large
lemma C : P.C ≤ slack bg A := (Local.Edges.common_large P.unit_C).trans L.K
lemma anchor : max t 0 ∈ P.P.J := ⟨le_max_right ..,max_le L.pin.2 P.P.origin⟩
lemma centre : |max t 0 - P.G.τ e| ≤ slack bg A * P.G.h e :=
  pos_part_center_le (P.G.nearest e).1 L.near
end Hard

end
end NewtonI.Predict

