import NewtonI.Anchor.Ordinary
import NewtonI.Anchor.Slow
import NewtonI.Predict.Budget

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval RealInnerProductSpace
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open NewtonI.Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false
variable {N M R T S s t u v a a₀ ρ ρ₀ t₁ t₂ c₀ W d D C K Z : ℝ}
  {B : NewtonBackground} {z z' : PhasePoint}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁ : PhasePoint}
open Predict (potential core)
open Restoration TreeVolume TreeVolume.Kick PinMoment
variable {Z₁ Z₂ : ℝ → Pair} {Y₀ τ Δ : ℝ} {z₁ : R3}
open CoulombR3.Section3.Anchor (Response bootstrap)
open Moment Passage
variable {U : Arc} {E Y L : ℝ}
variable {Z₀ : ℝ → Pair}
/-- A logarithmic first moment is paid once in the exponential.
The location of the ordinary pin only enters polynomially. -/
structure Funds (B : NewtonBackground) (N D W : ℝ)  : Prop extends Predict.Budget N D W where
  field : B.L0 ≤ W
  work : Real.exp (4*B.L0) ≤ W

namespace Funds
variable (f : Funds B N D W)
include f
lemma exponential :
    Real.exp (2*(2+momentFee B D+momentFee B D)) ≤ W^7 := by
  have h := pow_le_pow_left₀ (Real.exp_pos _).le f.loss 3
  rw [←Real.exp_nat_mul] at h
  calc
    _ ≤ Real.exp (4*B.L0) * Real.exp (↑(3:ℕ)*(4+221184128*(1+Real.log D))) := by
      rw [←Real.exp_add,Real.exp_le_exp]
      unfold momentFee
      norm_num
      linarith
    _ ≤ W*((W^2)^3) := mul_le_mul f.work h (Real.exp_pos _).le f.wp.le
    _ = _ := by ring

lemma moment : 2+momentFee B D ≤ W^2 ∧ 0 ≤ momentFee B D := by
  have h : 1+Real.log D ≤ D := by
    linarith only [Real.log_le_sub_one_of_pos f.dp]
  constructor
  · unfold momentFee
    linarith only [h,f.big,f.small,f.field,mul_le_mul_of_nonneg_right f.big f.wp.le]
  unfold momentFee
  positivity [B.hL0, Real.log_nonneg (show 1 ≤ D by linarith [f.low])]

lemma initial : 1+startFee B W ≤ W^3 ∧ 0 ≤ startFee B W := by
  constructor
  · unfold startFee
    nlinarith only [f.big,f.field,mul_le_mul_of_nonneg_right f.big (sq_nonneg W),
      le_self_pow₀ f.unit (n:=2) (by decide),one_le_pow₀ f.unit (n:=2)]
  unfold startFee
  positivity [B.hL0,f.wp]

lemma ordinary : ordinaryFee B D W ≤ W^18 := by
  have u : 2+B.L0 ≤ W^2 := by linarith only [f.big,f.field,mul_le_mul_of_nonneg_right f.big f.wp.le]
  have q := f.initial
  have l := f.wp
  calc
    ordinaryFee B D W ≤ 1 + 3*((W^3)*(W^3))*W^7*W^2 := by
      unfold ordinaryFee fast
      have := q.2
      have := q.1
      have := f.exponential
      have := B.hL0
      gcongr
    _ ≤ 4*W^15 := by linarith only [one_le_pow₀ f.unit (n:=15)]
    _ ≤ W^3*W^15 := mul_le_mul_of_nonneg_right
      ((show (4:ℝ) ≤ W by linarith [f.big]).trans (le_self_pow₀ f.unit (by decide))) (by positivity)
    _ = _ := by ring

lemma bound_slow (hk : 1 ≤ K) (v : N*U.Q^3 ≤ K) (m : U.m = N⁻¹) (q : U.θ ≤ D) :
    slowFee B D U ≤ W^18 * K := by
  have z := U.QQ
  have l := U.pp
  have p := f.np
  have r := f.wp
  have nn : 0 ≤ U.θ := by unfold Arc.θ;positivity [U.mm]
  have id : U.Q*U.A = N*U.Q^3 * U.θ^2 := by unfold Arc.A Arc.θ; rw [m]; field_simp
  have a : U.Q*U.A ≤ K*W^2 := by rw [id]; have := q.trans f.small; gcongr
  have j : 1+massFee B U ≤ W^3 * K := by
    have l := le_mul_of_one_le_right (sq_nonneg W) hk
    unfold massFee
    linarith only [a,l,le_self_pow₀ f.unit (n:=2) (by decide), f.field,
      mul_le_mul_of_nonneg_right f.big (mul_nonneg (sq_nonneg W) (zero_le_one.trans hk)),f.big]
  have e : Real.exp (2*momentFee B D) ≤ W^7 :=
    (Real.exp_le_exp.mpr (by linarith only [f.moment.2])).trans f.exponential
  have b := f.moment.1
  have c := f.moment.2
  have w : 0 ≤ U.A := by unfold Arc.A;positivity [U.mm]
  calc
    slowFee B D U ≤ 1+(W^2*W^7*(W^3*K))*3 := by
      unfold slowFee slow multiplier
      have m₀ : 0 ≤ massFee B U := by unfold massFee;positivity [B.hL0]
      gcongr
    _ ≤ 4*W^12*K := by linarith only [one_le_mul_of_one_le_of_one_le (one_le_pow₀ f.unit (n:=12)) hk]
    _ ≤ W^6*W^12*K := by
      have a : 4 ≤ W^6 := (show (4:ℝ) ≤ W by linarith [f.big]).trans (le_self_pow₀ f.unit (by decide))
      gcongr
    _ = _ := by ring
end Funds

end
end NewtonI.Anchor

