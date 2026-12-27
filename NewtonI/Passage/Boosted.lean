import NewtonI.Passage.Height
import NewtonI.Weights.Multiplier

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
lemma amplitude : P.A = P.n * P.Q^2 * P.θ^2 := by
  have hn : 0 < (P.n:ℝ) := by exact_mod_cast P.sample
  have hp := P.pp
  have hq := P.QQ
  unfold Arc.A θ
  field_simp

lemma width : P.h = ((P.n:ℝ) * P.Q^3 * P.θ)⁻¹ := by
  have hn : 0 < (P.n:ℝ) := by exact_mod_cast P.sample
  have hp := P.pp
  have hq := P.QQ
  unfold h θ
  field_simp

lemma deep_start (hd : 1 ≤ P.θ) : 2*P.p < P.r 0 := by
  by_contra! hh
  have h₁ : P.m * P.p⁻¹ ≤ 2 * (P.m * (P.r 0)⁻¹) := by
    have hp := P.pp
    have hr := P.rr P.zero
    have hn : 0 < (P.n:ℝ) := by exact_mod_cast P.sample
    field_simp
    linarith
  have h₂ := (le_div_iff₀ (pow_pos P.QQ 2)).mp hd
  linarith [P.initial_E,pow_pos P.QQ 2]

lemma deep_V (hd : 1 ≤ P.θ) : P.V^2 ≤ 4*P.C^2*P.θ := by
  have h := Real.one_le_sqrt.mpr hd
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Real.sqrt P.θ)
    (show 1+Real.sqrt P.θ ≤ 2*Real.sqrt P.θ by linarith) 2
  rw [mul_pow,Real.sq_sqrt P.θ_pos.le] at he
  rw [V,mul_pow]
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg P.C)]

/-- (boosted) uses only the positive mass, so the initial term cannot
spuriously activate the enhancement. -/
theorem boosted (a₀ : Parameters) (hd : 1 ≤ P.θ) :
    (P.n:ℝ)*P.Q^2*P.θ/(32*P.C^2) ≤ (P.pulse a₀).Z*(P.pulse a₀).raw.pos := by
  apply le_trans _ (P.visit_raw a₀ (P.deep_start hd))
  have hv := P.V_pos
  have hc : 0 < P.C := by linarith [P.C_large]
  have hθ := P.θ_pos
  apply le_trans _ (div_le_div_of_nonneg_left P.A_pos.le
    (show 0 < 8*P.V^2 by positivity) (mul_le_mul_of_nonneg_left (P.deep_V hd) (by norm_num)))
  rw [P.amplitude]
  field_simp
  linarith

theorem boost_active (a₀ : Parameters) {c D : ℝ} (hd : 1 ≤ P.θ)
    (hc : P.Q < (P.n:ℝ)^(-c))
    (hn : (P.n:ℝ)^(0.08:ℝ) * (P.pulse a₀).Z * (32*P.C^2) ≤ (P.n:ℝ)*P.S^2) :
    (P.pulse a₀).multiplier P.b c D = 1+(P.n:ℝ)^D := by
  apply (P.pulse a₀).mult_high
  · rw [Pulse.slow,P.pulse_Q]
    exact ⟨P.outside,hc⟩
  rw [← mul_le_mul_iff_right₀ (P.pulse a₀).ZZ]
  apply le_trans _ (P.boosted a₀ hd)
  rw [le_div_iff₀ (show 0 < 32*P.C^2 by have := P.C_large; nlinarith)]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ P.SS.le P.nonbinary.le 2)
    (Nat.cast_nonneg P.n : (0:ℝ) ≤ P.n)
  change (P.pulse a₀).Z*(P.n:ℝ)^(0.08:ℝ)*(32*P.C^2) ≤ _
  linarith [le_mul_of_one_le_right (show 0 ≤ (P.n:ℝ)*P.Q^2 by positivity) hd]

end Arc

end
end NewtonI.Passage
