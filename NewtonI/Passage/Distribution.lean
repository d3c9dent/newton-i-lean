import NewtonI.Passage.Geometry
import NewtonI.Weights.Cost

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

lemma fall_time (ht : t ∈ P.J₀) : P.fall t * |t-P.τ| ≤ 60*P.r t := by
  have hp := P.rr ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,P.fall_sq,sq_abs,mul_right_comm,← div_eq_mul_inv,div_le_iff₀ hp]
  linarith only [(P.lower ht).2,pow_pos hp 3]

/-- A one-step combination of the two radial laws avoids splitting
according to whether the incident or the instantaneous scale is larger. -/
theorem scale_time (ht : t ∈ P.J₀) : P.qAt t * |t-P.τ| ≤ 150*P.C*P.r t := by
  have hq : P.qAt t = min 1 (P.r t + ‖P.v t‖ + P.fall t) := scale_eq P.n
  have he : P.qAt t ≤ P.C*P.Q + 3*P.fall t := by
    rw [hq]
    apply (min_le_right _ _).trans
    unfold Arc.C
    linarith only [P.velocity ht,P.radius_max ht,mul_pos P.MM P.QQ]
  have h₁ := mul_le_mul_of_nonneg_right he (abs_nonneg (t-P.τ))
  have hc : 0 ≤ P.C := by linarith [P.C_large]
  linarith only [h₁,P.fall_time ht,mul_le_mul_of_nonneg_left (P.lower ht).1 hc,
    mul_le_mul_of_nonneg_right P.C_large (P.rr ht).le]

theorem distfn (a : Parameters) (j : ℕ) :
    (P.pulse a).distBound (dyad j) (600*P.C) (P.J₀ ∩ (P.pulse a).shell j) := by
  intro b hb
  have hc : 0 ≤ P.C := by linarith [P.C_large]
  have hu := dyad_pos j
  let d := 300*P.C*b/dyad j
  apply (measure_mono (t:=Icc (P.τ-d) (P.τ+d)) ?_).trans_eq
  · rw [Real.volume_Icc]
    congr 1
    unfold d
    ring
  · intro t ht
    have ht' : t ∈ P.J₀ := ht.1.1
    have hr : P.r t ≤ b := ht.2
    have hq : dyad j/2 < P.qAt t :=
      (((P.pulse a).scale_in_shell ht').mp ht.1.2).1
    have he : |t-P.τ| ≤ d := by
      rw [show d = _ from rfl,le_div_iff₀ hu]
      linarith only [P.scale_time ht',mul_le_mul_of_nonneg_left hr hc,
        mul_le_mul_of_nonneg_right hq.le (abs_nonneg (t-P.τ))]
    exact ⟨by linarith [(abs_le.mp he).1],by linarith [(abs_le.mp he).2]⟩

end Arc

end
end NewtonI.Passage
