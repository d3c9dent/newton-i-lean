import NewtonI.Transfer.Volterra
import NewtonI.Transfer.Augment
import NewtonI.Linear.Phase

/-! Inserting bounded position couplings in a weighted response
estimate. Only the integral of the square of the weight is charged. -/
open MeasureTheory Set Function
open scoped Topology
namespace NewtonI.Transfer
open Linear
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {T c C s t B M : ℝ} {Ω : ℝ → ℝ}

structure Weighted (S : Linear.System 0 T E) (Ω : ℝ → ℝ) (C : ℝ) : Prop where
  short : T ≤ 1
  nn : 0 ≤ C
  cont : ContinuousOn Ω (Icc 0 T)
  one : ∀ t ∈ Icc 0 T, 1 ≤ Ω t
  impulse : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ z : E,
    ‖S.response t s z‖ ≤ C*|t-s| * Ω t*Ω s*‖z‖

namespace Weighted
variable {S : Linear.System 0 T E} (W : Weighted S Ω C)

include W in
lemma pos (h : t ∈ Icc 0 T) : 0 < Ω t := zero_lt_one.trans_le (W.one t h)

include W
lemma op (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖S.response t s‖ ≤ C*|t-s| * Ω t*Ω s := by
  have := W.pos hs; have := W.pos ht; have := W.nn
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (W.impulse s hs t ht)

lemma cost (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hB : 0 ≤ B) (hM : (∫ u in Icc 0 T, Ω u^2) ≤ M) :
    accum s (fun u => C*B*Ω u^2) t ≤ C*B*M := by
  rw [accum,integral_const_mul]
  have hi : IntegrableOn (fun u => Ω u^2) (Icc 0 T) volume := (W.cont.pow 2).integrableOn_Icc
  have h := setIntegral_mono_set (f:=fun u => Ω u^2) hi
    (Filter.Eventually.of_forall (fun u => sq_nonneg _)) (Filter.Eventually.of_forall
      (fun _ h => uIcc_subset_Icc hs ht h))
  exact mul_le_mul_of_nonneg_left (h.trans hM) (mul_nonneg W.nn hB)

lemma compare (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hB : 0 ≤ B) (hM : (∫ u in Icc 0 T, Ω u^2) ≤ M)
    {x : ℝ → E} (hx : ContinuousOn x (uIcc s t)) (hc : 0 ≤ c)
    (hh : ∀ u ∈ uIcc s t, ‖x u‖ ≤ Ω u*(c + accum s (fun v => C*B*Ω v*‖x v‖) u)) :
    ‖x t‖ ≤ Ω t*(c*Real.exp (C*B*M)) := by
  have hi := uIcc_subset_Icc hs ht
  have hw := W.cont.mono hi
  have hf : ContinuousOn (fun v => C*B*Ω v*‖x v‖) (uIcc s t) :=
    (continuousOn_const.mul hw).mul hx.norm
  have hg : ContinuousOn (fun v => C*B*Ω v^2) (uIcc s t) :=
    continuousOn_const.mul (hw.pow 2)
  apply (hh _ right_mem_uIcc).trans
  apply mul_le_mul_of_nonneg_left _ (W.pos ht).le
  refine (integral_compare hf hg ?_).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (W.cost hs ht hB hM)) hc)
  intro u hu
  have h := mul_le_mul_of_nonneg_left (hh u hu)
    (mul_nonneg (mul_nonneg W.nn hB) (W.pos (hi hu)).le)
  linarith only [h]

lemma driven (ht : t ∈ Icc 0 T)
    (L : ℝ → Endo E) (hL : ∀ v ∈ Icc 0 T, ‖L v‖ ≤ B)
    (v : ℝ) (hv : v ∈ Icc 0 T) (x : E) :
    ‖S.response t v (L v x)‖ ≤ Ω t * (C*B*Ω v*‖x‖) := by
  have h₁ := (W.impulse v hv t ht (L v x)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right W.nn (unit_segment W.short hv ht)) (W.pos ht).le)
      (W.pos hv).le) (norm_nonneg _))
  apply h₁.trans
  apply (mul_le_mul_of_nonneg_left (((L v).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hL _ hv) (norm_nonneg x)))
    (mul_nonneg (mul_nonneg W.nn (W.pos ht).le) (W.pos hv).le)).trans
  exact le_of_eq (by ring)

end Weighted
end
end NewtonI.Transfer
