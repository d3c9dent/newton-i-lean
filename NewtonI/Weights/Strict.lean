import NewtonI.Weights.Cube

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

set_option maxRecDepth 3800
open CoulombR3.Section2

open Pair
namespace Pulse
variable (P : Pulse) {t : ℝ}

variable {b C : ℝ}

lemma factor (E : Extra P) :
    0 < P.Z*E.w/P.N := div_pos (mul_pos P.ZZ E.w_pos) P.nn

lemma binary_base (E : Extra P) (hb : 0 < b) (hr : P.r 0 ≤ P.Q) (hq : P.Q ≤ P.S*b) :
    (P.S/b^2)^2 ≤ P.Z*E.w/P.N := by
  have hs := P.SS
  have hn := P.nn
  have hi : P.start ≤ P.Z * E.w := by
    rw [mul_comm]; exact (div_le_iff₀ P.ZZ).mp E.start_le
  have hl : P.r 0^2*P.Q^2 ≤ (P.S*b)^2*(P.S*b)^2 :=
    mul_le_mul (pow_le_pow_left₀ (P.rad _ P.zero).le (hr.trans hq) _)
      (pow_le_pow_left₀ P.QQ.le hq _) (sq_nonneg _) (sq_nonneg _)
  have hp := mul_pos (pow_pos (P.rad _ P.zero) 2) (pow_pos P.QQ 2)
  have h : P.m/((P.S*b)^2*(P.S*b)^2) ≤ P.Z*E.w :=
    (div_le_div_of_nonneg_left P.mm.le hp hl).trans hi
  apply le_trans _ (div_le_div_of_nonneg_right h hn.le)
  rw [div_eq_mul_inv _ P.N,show P.N⁻¹ = P.S^3 from (scale_cube _).symm,
    show P.m = P.S^3 from (scale_cube _).symm]
  apply le_of_eq
  field_simp

theorem binary_strict (E : Extra P) (hb : 2 ≤ b) (hr : P.r 0 ≤ P.Q)
    (hq : P.Q ≤ P.S*b) (hi : P.I ≤ P.S*b^40) :
    P.I < b^100*Real.sqrt (P.Z*E.w/P.N) := by
  have hp : 0 < b := by linarith
  have hs := P.SS
  have hh := Real.sqrt_le_sqrt (P.binary_base E hp hr hq)
  rw [Real.sqrt_sq (by positivity : 0 ≤ P.S/b^2)] at hh
  apply hi.trans_lt
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hh (pow_pos hp _).le)
  field_simp
  exact one_lt_pow₀ (by linarith) (by decide)

theorem strict (E : Extra P) (hb : 0 < b) (hc : 0 ≤ C) (h : 64*C < b^200)
    (hd : ∀ j, P.distBound (dyad j) C (P.J ∩ P.shell j)) :
    P.I < b^100*Real.sqrt (P.Z*E.w/P.N) := by
  have hi := P.square hc hd measurableSet_Icc (Subset.refl _)
  have hw := E.W_le
  rw [intervalIntegral.integral_of_le P.origin,← integral_Icc_eq_integral_Ioc] at hw
  have h₁ : P.I^2 ≤ 64*C*(P.Z*E.w/P.N) := by
    rw [P.I_eq,mul_div_assoc']
    exact hi.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) P.nn.le)
  have h₂ := h₁.trans_lt (mul_lt_mul_of_pos_right h (P.factor E))
  by_contra! hn
  have h₃ := pow_le_pow_left₀ (by positivity : 0 ≤ b^100*Real.sqrt (P.Z*E.w/P.N)) hn 2
  rw [mul_pow,Real.sq_sqrt (P.factor E).le,← pow_mul,show 100*2 = (200:ℕ) from rfl] at h₃
  exact h₂.not_ge h₃

end Pulse

end
end NewtonI.Weights
