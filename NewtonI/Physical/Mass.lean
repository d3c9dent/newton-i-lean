import NewtonI.Physical.Comparison

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles
open scoped Classical
set_option maxRecDepth 3200

namespace Prefix
variable {A : Cover.Family} (P : Prefix A) {t : ℝ} {i j k : Fin A.n}

open Binary
variable {e : ℝ}

lemma time_cost {f : ℝ → ℝ} {z : ℝ} (hf : ContinuousOn f P.J)
    (hz : 0 ≤ z) (h : ∀ u ∈ P.J, f u ≤ z) :
    (∫ t in (0:ℝ)..P.s, f t) ≤ z := by
  apply (intervalIntegral.integral_mono_on P.origin (hf.intervalIntegrable_of_Icc P.origin)
    intervalIntegrable_const h).trans
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  exact mul_le_of_le_one_left hz (P.duration.trans A.D.B.hT_le_one)

theorem binary_mass (h : i ≠ j) (hv : select i j P.x ∈ A.valid) (hc : P.Controlled i j e)
    (he : e/A.S ≤ A.δ) :
    P.I i j ≤ A.S*A.b^40 ∧ (P.pulse h).dStar.mass ≤ 2*A.b^60 := by
  let Y := P.pulse h
  have hs : 0 < A.S := A.D.hs
  refine ⟨P.time_cost Y.ci (mul_pos hs (pow_pos A.bp 40)).le
    (fun _ hu => (P.integrand_le h hv hc he hu).1),?_⟩
  have hd : Y.dStar.pos ≤ A.b^60 := P.time_cost Y.cD (pow_pos A.bp _).le
    (fun _ hu => (P.integrand_le h hv hc he hu).2)
  have hr : A.S ≤ Y.r 0*A.b^20 := A.scale.le.trans ((P.track h hv hc he).lower _ P.zero)
  have hq : A.S ≤ Y.Q := A.scale.le.trans (Y.scale_lower _ P.zero)
  have h0 : Y.dStar.init ≤ A.b^40 := by
    rw [Y.initial_D,div_le_iff₀ (mul_pos (pow_pos (Y.rad _ Y.zero) 2) Y.QQ)]
    have hh : A.S^3 ≤ (Y.r 0*A.b^20)^2*Y.Q :=
      (show A.S^3 = A.S^2 * A.S by ring).le.trans (mul_le_mul (pow_le_pow_left₀ hs.le hr 2)
        hq hs.le (sq_nonneg _))
    rw [mul_pow,← pow_mul,show 20*2 = (40:ℕ) from rfl] at hh
    rw [show Y.m = A.S^3 from (congrArg (fun x : ℝ => x^3)
      (show A.S = Pair.scale A.n from A.scale) |>.trans (scale_cube A.n)).symm]
    linarith only [hh]
  change Y.dStar.mass ≤ _
  rw [Y.dStar.total Y.origin Y.dd]
  linarith only [hd,h0,pow_le_pow_right₀ A.b1 (by decide : 40 ≤ 60)]

lemma amp_binary {Y : Pulse} {b C τ : ℝ} (U : Tracked Y b C) (ht : τ ∈ Y.J) :
    Y.amp τ ≤ b^40*Y.S⁻¹ := by
  have hr := Y.rad τ ht
  have hq := Y.QQ
  have hs := Y.SS
  have hh := mul_le_mul (U.lower _ ht) (Y.scale_lower _ Y.zero) hs.le
    (mul_nonneg hr.le (by positivity))
  have hh' := pow_le_pow_left₀ (mul_pos hs hs).le hh 2
  rw [mul_pow,mul_pow,mul_pow,← pow_mul b,show 20*2 = (40:ℕ) from rfl] at hh'
  rw [Pulse.amp,← show Y.S^3 = Y.m from scale_cube _,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) hs]
  linarith only [hh']

end Prefix

end
end NewtonI.Physical
