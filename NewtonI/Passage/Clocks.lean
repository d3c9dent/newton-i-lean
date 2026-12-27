import NewtonI.Passage.Densities

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

namespace Arc
variable (P : Arc) {t : ℝ}

/-! Times separating the flat, parabolic and ballistic bounds. -/

def peri := Real.sqrt (P.p^3/P.m)
def cross := P.m / P.Q^3
lemma peri_pos : 0 < P.peri := Real.sqrt_pos_of_pos (div_pos (pow_pos P.pp _) P.mm)
lemma cross_pos : 0 < P.cross := div_pos P.mm (pow_pos P.QQ _)
lemma peri_sq : P.peri^2 = P.p^3/P.m := Real.sq_sqrt (div_pos (pow_pos P.pp _) P.mm).le

lemma ratio : (P.cross/P.peri)^2 = P.θ^3 := by
  have hn : 0 < (P.n:ℝ) := by exact_mod_cast P.sample
  have hp := P.pp
  have hq := P.QQ
  rw [div_pow,P.peri_sq,cross,θ]
  field_simp

lemma clocks (h : 1 ≤ P.θ) : P.peri ≤ P.cross := by
  have h₁ : 1 ≤ P.cross/P.peri := by
    apply le_of_sq_le_sq _ (div_pos P.cross_pos P.peri_pos).le
    rw [P.ratio,one_pow]
    exact one_le_pow₀ h
  simpa using (le_div_iff₀ P.peri_pos).mp h₁

lemma log_ratio : Real.log (P.cross/P.peri) = 3/2*Real.log P.θ := by
  have he := congrArg Real.log P.ratio
  rw [Real.log_pow,Real.log_pow] at he
  norm_num at he
  linarith

lemma flat_eq : P.m/P.p^2 * P.peri = P.Q * Real.sqrt P.θ := by
  have hn : 0 < (P.n:ℝ) := by exact_mod_cast P.sample
  have hp := P.pp
  have hq := P.QQ
  apply (pow_left_inj₀ (mul_nonneg (div_nonneg P.mm.le (sq_nonneg _)) P.peri_pos.le)
    (mul_nonneg hq.le (Real.sqrt_nonneg _)) (show 2 ≠ (0:ℕ) by decide)).mp
  rw [mul_pow,mul_pow,P.peri_sq,Real.sq_sqrt P.θ_pos.le,θ]
  field_simp

lemma S_power {d : ℝ} (hd : 0 < d) :
    (P.S * d^((-1:ℝ)/3))^3 = P.m/d := by
  rw [mul_pow,show P.S^3 = P.m from scale_cube _,← Real.rpow_mul_natCast hd.le,
    show (-1:ℝ)/3*↑(3:ℕ) = -1 by norm_num,Real.rpow_neg_one,div_eq_mul_inv]

lemma peri_eq : P.S * P.peri^((-1:ℝ)/3) = P.Q * Real.sqrt P.θ := by
  rw [← P.flat_eq]
  have hn : 0 < (P.n:ℝ) := by exact_mod_cast P.sample
  have hp := P.pp
  have hc := P.peri_pos
  have hs := P.SS
  apply (pow_left_inj₀ (show 0 ≤ P.S*P.peri^((-1:ℝ)/3) by positivity)
    (show 0 ≤ P.m/P.p^2*P.peri by positivity) (show 3 ≠ (0:ℕ) by decide)).mp
  rw [P.S_power hc,mul_pow,div_eq_iff hc.ne']
  rw [mul_assoc,← pow_succ,show P.peri^4 = (P.peri^2)^2 by ring,P.peri_sq]
  field_simp

lemma linear_eq : P.m/P.p^2 * P.h = P.Q * P.θ := by
  have hp := P.pp
  have hq := P.QQ
  unfold h θ
  field_simp

lemma moment_eq : P.peri*(P.m/P.p^3)*P.peri = 1 := by
  have hn : 0 < (P.n:ℝ) := by exact_mod_cast P.sample
  have hp := P.pp
  rw [mul_comm P.peri, mul_assoc,←sq,P.peri_sq]
  field_simp

lemma linear_moment_eq : P.h*(P.m/P.p^3)*P.h = P.θ := by
  have hp := P.pp
  have hq := P.QQ
  unfold h θ
  field_simp

end Arc

end
end NewtonI.Passage
