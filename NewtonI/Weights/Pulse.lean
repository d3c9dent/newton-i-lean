import NewtonI.Weights.Comparison
import NewtonI.Pair.Initial

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2

/-! Common data of an edge, prior to any local test. The interval [0,s]
is a regular prefix. The stamp length uses the full time T. -/
open Pair
structure Pulse where
  n : ℕ
  T : ℝ
  s : ℝ
  a : ℝ
  A₀ : ℝ
  r : ℝ → ℝ
  q : ℝ → ℝ
  sample : 3 ≤ (n:ℝ)
  time : 0 < T
  origin : 0 ≤ s
  duration : s ≤ T
  back : 0 < a
  cost : 0 < A₀
  cost_one : A₀ ≤ 1
  cr : ContinuousOn r (Icc 0 s)
  cq : ContinuousOn q (Icc 0 s)
  rad : ∀ t ∈ Icc 0 s, 0 < r t
  scale_lower : ∀ t ∈ Icc 0 s, scale n ≤ q t
  scale_upper : ∀ t ∈ Icc 0 s, q t ≤ 1

namespace Pulse
variable (P : Pulse) {t : ℝ}
abbrev J := Icc 0 P.s
abbrev N := (P.n:ℝ)
abbrev m := P.N⁻¹
abbrev Q := P.q 0
abbrev S := scale P.n
abbrev L := Real.log P.N
abbrev Z := P.A₀*P.L
abbrev ℓ := blockLen P.T P.N
def d := min P.a (P.r 0 / P.Q)
def qHat (t : ℝ) := P.q (max t 0)
def rHat (t : ℝ) := P.r (max t 0)
abbrev i (t : ℝ) := P.m*(P.r t^2)⁻¹
abbrev D (t : ℝ) := P.m*(P.r t^3)⁻¹
def W (t : ℝ) := ((1 + |Real.log (P.q t)|)^2 / P.q t)*P.D t
def start := P.m/(P.r 0^2 * P.Q^2)
def rate (t : ℝ) := P.ℓ⁻¹ * P.i t + P.W t
lemma nn : 0 < P.N := by linarith [P.sample]
lemma mm : 0 < P.m := inv_pos.mpr P.nn
lemma SS : 0 < P.S := scale_pos (by exact_mod_cast P.nn)
lemma LL : 1 < P.L := one_lt_log_of_three_le P.sample
lemma ZZ : 0 < P.Z := mul_pos P.cost (log_pos_of_three_le P.sample)
lemma length : 0 < P.ℓ := blockLen_pos P.time P.sample
lemma zero : (0:ℝ) ∈ P.J := ⟨le_rfl,P.origin⟩
lemma qq (ht : t ∈ P.J) : 0 < P.q t := P.SS.trans_le (P.scale_lower t ht)
lemma QQ : 0 < P.Q := P.qq P.zero
lemma dd : 0 < P.d := lt_min P.back (div_pos (P.rad _ P.zero) P.QQ)
lemma initial : 0 < P.start := div_pos P.mm
  (mul_pos (pow_pos (P.rad _ P.zero) _) (pow_pos P.QQ _))
lemma ci : ContinuousOn P.i P.J :=
  continuousOn_const.mul ((P.cr.pow 2).inv₀ fun _ h => (pow_pos (P.rad _ h) 2).ne')
lemma cD : ContinuousOn P.D P.J :=
  continuousOn_const.mul ((P.cr.pow 3).inv₀ fun _ h => (pow_pos (P.rad _ h) 3).ne')
lemma cW : ContinuousOn P.W P.J :=
  (((continuousOn_const.add (P.cq.log fun _ h => (P.qq h).ne').abs).pow 2).div P.cq
    fun _ h => (P.qq h).ne').mul P.cD
lemma crate : ContinuousOn P.rate P.J := (continuousOn_const.mul P.ci).add P.cW
lemma i_nn (t : ℝ) : 0 ≤ P.i t := mul_nonneg P.mm.le (by positivity)
lemma D_nn (ht : t ∈ P.J) : 0 ≤ P.D t :=
  mul_nonneg P.mm.le (inv_pos.mpr (pow_pos (P.rad t ht) 3)).le
lemma W_nn (ht : t ∈ P.J) : 0 ≤ P.W t :=
  mul_nonneg (div_nonneg (sq_nonneg _) (P.qq ht).le) (P.D_nn ht)
lemma rate_nn (ht : t ∈ P.J) : 0 ≤ P.rate t :=
  add_nonneg (mul_nonneg (inv_pos.mpr P.length).le (P.i_nn _)) (P.W_nn ht)

def dStar : Density P.s P.d where
  init := P.start*P.Q
  f := P.D
  nn := (mul_pos P.initial P.QQ).le
  cont := P.cD
  nonneg _ h := P.D_nn h

def raw : Density P.s P.d where
  init := P.start / P.Z
  f t := P.rate t / P.Z
  nn := (div_pos P.initial P.ZZ).le
  cont := P.crate.div_const _
  nonneg _ h := div_nonneg (P.rate_nn h) P.ZZ.le

lemma initial_D : P.dStar.init = P.m/(P.r 0^2*P.Q) := by
  change P.start*P.Q = _
  have h := P.QQ
  unfold start
  field_simp

lemma qD (ht : t ∈ P.J) : P.D t ≤ P.q t * P.W t := by
  rw [W,← mul_assoc,mul_div_cancel₀ _ (P.qq ht).ne']
  exact le_mul_of_one_le_left (P.D_nn ht) (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
lemma D_W (ht : t ∈ P.J) : P.D t ≤ P.W t :=
  (P.qD ht).trans (mul_le_of_le_one_left (P.W_nn ht) (P.scale_upper _ ht))
lemma W_rate (_ht : t ∈ P.J) : P.W t ≤ P.rate t :=
  le_add_of_nonneg_left (mul_nonneg (inv_pos.mpr P.length).le (P.i_nn _))
lemma log_le (ht : t ∈ P.J) : |Real.log (P.q t)| ≤ P.L := by
  have h := Real.log_le_log P.SS (P.scale_lower _ ht)
  rw [S,scale,Real.log_rpow P.nn] at h
  rw [abs_of_nonpos (Real.log_nonpos (P.qq ht).le (P.scale_upper _ ht))]
  linarith [P.LL]
lemma W_upper (ht : t ∈ P.J) : P.W t ≤ (4*P.L^2/P.q t)*P.D t := by
  apply mul_le_mul_of_nonneg_right _ (P.D_nn ht)
  apply div_le_div_of_nonneg_right _ (P.qq ht).le
  linarith [pow_le_pow_left₀ (show 0 ≤ 1+|Real.log (P.q t)| by positivity)
    (show 1+|Real.log (P.q t)| ≤ 2*P.L by linarith [P.log_le ht,P.LL]) 2]
end Pulse

end
end NewtonI.Weights
