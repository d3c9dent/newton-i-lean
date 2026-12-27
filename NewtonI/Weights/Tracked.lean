import NewtonI.Weights.Density

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2

/-! Geometry needed from a tracked binary. No count of its revolutions
appears in the hypotheses or conclusion. -/
structure Tracked (P : Pulse) (b B : ℝ) : Prop where
  one : 1 ≤ b
  bound : 1 ≤ B
  short : P.s ≤ 1
  lower : ∀ t ∈ P.J, P.S ≤ P.r t*b^20
  upper : ∀ t ∈ P.J, P.r t ≤ B*P.S
  speed : ∀ t ∈ P.J, P.q t ≤ B*P.S

namespace Tracked
variable {P : Pulse} {b B C τ t : ℝ} (U : Tracked P b B)

include U

lemma low (ht : t ∈ P.J) (hc : B*b^20 ≤ C) : B*P.S ≤ C*P.r t := by
  linarith [mul_le_mul_of_nonneg_left (U.lower t ht) (zero_le_one.trans U.bound),
    mul_le_mul_of_nonneg_right hc (P.rad _ ht).le]

lemma depth (ht : τ ∈ P.J) : P.depth τ ≤ b^20 := by
  have hr := P.rad _ ht
  have hq := P.QQ
  have hs := P.SS
  have hb := zero_lt_one.trans_le U.one
  have h : P.m ≤ P.r τ*b^20*P.Q^2 := by
    rw [← show P.S^3 = P.m from Pair.scale_cube _]
    exact le_trans (by exact le_of_eq (by ring) : P.S^3 ≤ P.S*P.S^2) (mul_le_mul (U.lower _ ht)
      (pow_le_pow_left₀ hs.le (P.scale_lower _ P.zero) _) (sq_nonneg _) (by positivity))
  rw [Pulse.depth,div_le_iff₀ (by positivity),← div_eq_mul_inv,div_le_iff₀ hr]
  linarith

theorem geometry (ht : τ ∈ P.J) (hmin : ∀ t ∈ P.J, P.r τ ≤ P.r t)
    (hc : B*b^20 ≤ C) (hc' : 2 ≤ C) : Geometry P τ C := by
  have hB := (le_mul_of_one_le_right (zero_le_one.trans U.bound)
    (one_le_pow₀ U.one (n:=20))).trans hc
  have he := zero_le_one.trans U.bound
  have h₁ (x) (hx : x ∈ P.J) : B*P.S ≤ C*P.q x :=
    mul_le_mul hB (P.scale_lower x hx) P.SS.le (by linarith)
  refine ⟨hc',ht,hmin,(U.upper _ P.zero).trans (h₁ _ P.zero),
    (U.depth ht).trans ((le_mul_of_one_le_left (by positivity) U.bound).trans hc),?_,?_,
    fun _ hx => (U.speed _ P.zero).trans (h₁ _ hx),
    fun _ hx => (U.speed _ hx).trans (h₁ _ P.zero)⟩
  · intro x hx
    have hv : |x-τ| ≤ 1 := abs_le.mpr
      ⟨by linarith [ht.2,hx.1,U.short],by linarith [ht.1,hx.2,U.short]⟩
    exact (mul_le_of_le_one_right P.QQ.le hv).trans ((U.speed _ P.zero).trans (U.low hx hc))
  · intro x hx
    exact ((U.upper _ hx).trans (U.low ht hc)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg P.QQ.le (abs_nonneg _)))
        (by linarith))

lemma impulse :
    (∫ t in (0:ℝ)..P.s, P.i t) ≤ P.S*b^40 := by
  have h (x) (hx : x ∈ P.J) : P.i x ≤ P.S*b^40 := by
    have hp := P.rad _ hx
    have hs := P.SS
    rw [Pulse.i,← show P.S^3 = P.m from Pair.scale_cube _]
    field_simp
    linarith [pow_le_pow_left₀ hs.le (U.lower _ hx) 2]
  have he := intervalIntegral.integral_mono_on (μ:=volume) P.origin (P.ci.intervalIntegrable_of_Icc P.origin)
    intervalIntegrable_const h
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at he
  exact he.trans (mul_le_of_le_one_left (mul_nonneg P.SS.le (by positivity)) U.short)
end Tracked

end
end NewtonI.Weights
