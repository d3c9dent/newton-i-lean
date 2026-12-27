import NewtonI.Anchor.Held
import NewtonI.Predict.Centre
import NewtonI.Predict.Load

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
  {B : NewtonBackground} {f : R3 → R3} {z z' : PhasePoint}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁ : PhasePoint}
open Predict (potential core)
open Restoration TreeVolume TreeVolume.Kick PinMoment
variable {Z₁ Z₂ : ℝ → Pair} {Y₀ τ Δ : ℝ} {z₁ : R3}
open CoulombR3.Section3.Anchor (Response bootstrap)
open Moment Passage
variable {U : Arc} {E Y L : ℝ}
lemma unit (a : s ∈ U.J₀) (b : t ∈ U.J₀) : |s-t| ≤ 1 :=
  abs_le.mpr ⟨by linarith [a.1,b.2,U.one],by linarith [b.1,a.2,U.one]⟩

lemma length (a : s ∈ U.J₀) (b : t ∈ U.J₀) : max s t - min s t ≤ 1 :=
  sub_le_self _ (le_min a.1 b.1) |>.trans ((max_le a.2 b.2).trans U.one)

def load (B : NewtonBackground) (a : s ∈ U.J₀) (b : t ∈ U.J₀) :
    Load (min s t) (max s t) where
  c := U.τ
  f u := B.L0 + 3 * (Predict.fee U a b).f u
  order := min_le_max
  nn u m := add_nonneg B.hL0 (mul_nonneg (by norm_num) ((Predict.fee U a b).nn u m))
  integrable := intervalIntegrable_const.add ((Predict.fee U a b).integrable.const_mul _)

lemma load_bound (B : NewtonBackground) (a : s ∈ U.J₀) (b : t ∈ U.J₀) (w : v ∈ U.J₀) :
    (load B a b).M v ≤ B.L0 + 3*(Predict.fee U a b).M v := by
  let f := Predict.fee U a b
  have i : IntervalIntegrable (fun u => |u-v| * B.L0) volume (min s t) (max s t) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have j : IntervalIntegrable (fun u => |u-v| * f.f u) volume (min s t) (max s t) :=
    f.integrable.continuousOn_mul (by fun_prop)
  change (∫ u in min s t..max s t, |u-v| *(B.L0+3*f.f u)) ≤ B.L0+3*f.M v
  simp_rw [show ∀ u, |u-v| *(B.L0+3*f.f u) = |u-v| *B.L0+3*(|u-v| *f.f u) from fun u => by ring]
  rw [intervalIntegral.integral_add i (j.const_mul _), intervalIntegral.integral_const_mul]
  refine add_le_add ?_ le_rfl
  have h := intervalIntegral.integral_mono_on min_le_max i (intervalIntegrable_const (c:=B.L0))
    (fun u h => mul_le_of_le_one_left B.hL0 (unit (uIcc_subset_Icc a b h) w))
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  exact h.trans (mul_le_of_le_one_left B.hL0 (length a b))

lemma load_mass (B : NewtonBackground) (a : s ∈ U.J₀) (b : t ∈ U.J₀) :
    (∫ u in uIcc s t, (load B a b).f u) ≤ B.L0 + 48*(1728002*U.Q*U.A) := by
  change (∫ u in Icc (min s t) (max s t), B.L0+3*(16*U.D u)) ≤ _
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le min_le_max]
  have i := (U.cD.mono (uIcc_subset_Icc a b)).intervalIntegrable_of_Icc (μ:=volume) min_le_max
  rw [intervalIntegral.integral_add intervalIntegrable_const ((i.const_mul _).const_mul _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_mono_interval (le_min a.1 b.1) min_le_max
    (max_le a.2 b.2) (Eventually.of_forall U.D_nonneg) (U.cD.intervalIntegrable_of_Icc (μ:=volume) U.zero.2)
  exact add_le_add (mul_le_of_le_one_left B.hL0 (length a b)) (by linarith only [h.trans U.D_upper])

lemma controls (B : NewtonBackground) (a : s ∈ U.J₀) (b : t ∈ U.J₀)
    (m : U.m = N⁻¹) (w : U.r v = ‖sep y‖) :
    strength B N y ≤ (load B a b).f v := by
  change _ ≤ B.L0 + 3*(16*U.D v)
  have hp := U.D_nonneg v
  rw [strength, mul_inv, ←w,←m, ←Arc.D]
  linarith only [hp]

end
end NewtonI.Anchor

