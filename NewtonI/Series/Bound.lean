import NewtonI.Series.Tail

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Series
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3500
variable {ι : Type*} {k m : ℕ} {S : Finset ι} {w : ι → ℝ} {N c L ξ z : ℝ}

structure Sizes (N c ξ : ℝ) : Prop where
  n : 3 ≤ N
  cpos : 0 < c
  cle : c ≤ 1
  x : 0 < ξ
  xl : ξ ≤ 1
  log : 1 ≤ c*Real.log N

def Star (w : ι → ℝ) (S : Finset ι) (N c ξ : ℝ) :=
  ∀ k, elementary w S k ≤ N^ξ * surcharge c N k

namespace Sizes
variable (h : Sizes N c ξ)
include h
lemma positive : 0 < N := by linarith [h.n]
lemma large : 1 ≤ N^ξ := Real.one_le_rpow (by linarith [h.n]) h.x.le
lemma step : Real.exp (-4/c) ≤ 1/2 := by
  rw [neg_div,Real.exp_neg,inv_eq_one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have hc : 1 ≤ 4/c := (le_div_iff₀ h.cpos).mpr (by linarith [h.cle])
  linarith [Real.add_one_le_exp (4/c)]

lemma end_cost : N^ξ * Real.exp ((⌈c*Real.log N⌉₊:ℝ)*(-4/c)) ≤ 1/2 := by
  have le : (⌈c*Real.log N⌉₊:ℝ)*(-4/c) ≤ -(2*Real.log N) := by
    rw [← mul_div_assoc,div_le_iff₀ h.cpos]
    linarith [h.log,Nat.le_ceil (c*Real.log N)]
  have hn := h.positive
  have hi : N^ξ ≤ N := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [h.n] : 1 ≤ N) h.xl
  refine (mul_le_mul hi (Real.exp_le_exp.mpr le) (Real.exp_pos _).le hn.le).trans ?_
  rw [Real.exp_neg,two_mul,Real.exp_add,Real.exp_log hn]
  field_simp
  linarith [h.n]

lemma last_pos : 1 ≤ ⌈c*Real.log N⌉₊ := by
  exact_mod_cast h.log.trans (Nat.le_ceil _)

theorem product (hw : ∀ i, 0 ≤ w i) (hs : Star w S N c ξ) (hz : 0 ≤ z) (hu : z ≤ scale c) :
    ∏ i ∈ S, (1+z*w i) ≤ 4*N^ξ := by
  have cmp (k : ℕ) (h₁ : 1 ≤ k) (h₂ : k ≤ ⌈c*Real.log N⌉₊) :
      elementary (fun i => z*w i) S k ≤ N^ξ * Real.exp ((k:ℝ)*(-4/c)) := by
    rw [mul]
    apply (mul_le_mul_of_nonneg_left (hs k) (pow_nonneg hz k)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (scale_price h.cpos h.log hz hu h₁ h₂) (zero_le_one.trans h.large)
  apply tail (m:=⌈c*Real.log N⌉₊) (fun i => mul_nonneg hz (hw i)) (zero_le_one.trans h.large)
  · intro k hk
    by_cases he : k = 0
    · rw [he,zero,pow_zero,mul_one];exact h.large
    apply (cmp k (by omega) hk.le).trans
    rw [Real.exp_natCast_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le h.step _)
      (zero_le_one.trans h.large)
  exact (cmp _ h.last_pos le_rfl).trans h.end_cost

lemma sum (hs : Star w S N c ξ) : ∑ j ∈ S, w j ≤ Real.exp (4/c) * N^ξ := by
  rw [← one]
  refine (hs 1).trans ?_
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans h.large)
  apply Real.exp_le_exp.mpr
  have hl := h.log
  have hn := Real.log_pos (by linarith [h.n] : 1 < N)
  have hc := h.cpos
  norm_num
  field_simp
  nlinarith

end Sizes

end
end NewtonI.Series
