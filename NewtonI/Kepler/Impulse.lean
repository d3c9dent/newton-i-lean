import NewtonI.Kepler.Absorption

/-! Uniform weighted position response to a velocity impulse. -/
open Set Function
open scoped RealInnerProductSpace
namespace NewtonI.Kepler
noncomputable section
set_option maxHeartbeats 1000000
namespace Arc
variable (P : Arc) {s t : ℝ}
def shortCost (K : ℝ) := 12*(16*K^2)^4*tideCost K*smallTime K
def cost (K : ℝ) := shortCost K + longCost K * (1+largeTime K)
lemma shortCost_eq : shortCost P.K = 12*P.C^4*tideCost P.K*smallTime P.K := rfl
lemma shortCost_pos : 0 < shortCost P.K := by
  rw [P.shortCost_eq]; have := P.Cpos; have := P.tide_pos; have := P.smallTime_pos; positivity
lemma cost_pos : 0 < cost P.K :=
  add_pos P.shortCost_pos (mul_pos P.long_pos (add_pos one_pos P.largeTime_pos))
lemma ω_pos (ht : t ∈ P.I) : 0 < P.ω t := zero_lt_one.trans_le (P.ω_one ht)
lemma short_speed (ht : t ∈ P.I) (hb : P.Brief s t) :
    1+P.elapsed s t*‖P.v t‖ ≤ P.C*P.ω t := by
  rw [ω,mul_add,mul_one]
  refine add_le_add P.C1 ?_
  rw [← div_eq_mul_inv,le_div_iff₀ (mul_pos P.qpos (P.apos ht))]
  have h := mul_le_mul (P.brief_q hb) (P.speed ht)
    (mul_nonneg (P.apos ht).le (norm_nonneg _)) zero_le_one
  linarith only [h]
end Arc
namespace Variation
open Arc
variable {P : Arc} (V : Variation P) {t : ℝ} (h : V.d V.s = 0)

lemma input_weight (hb : P.Brief V.s t) :
    P.width V.s t*V.input ≤ P.ω V.s*‖V.e V.s‖ := by
  apply (mul_le_mul_of_nonneg_right (P.short_weight V.start hb) V.input_nn).trans
  rw [mul_comm (P.a V.s),mul_assoc,V.input_eq]

include h
lemma local_displacement (ht : t ∈ P.I) (hb : P.Brief V.s t) :
    ‖V.d t‖ ≤ 12*P.C^4*P.width V.s t*V.budget t*P.elapsed V.s t*P.ω t := by
  let M := 6*P.width V.s t*V.budget t
  have hm (v) (hv : v ∈ uIcc V.s t) : V.peak v ≤ M := V.peak_control h ht hb hv
  have hM := (V.peak_nn _).trans (hm t right_mem_uIcc)
  have he := P.elapsed_nn V.s t
  have hc := P.Cpos
  have h₁ := (V.local_positions h ht right_mem_uIcc hm).1
  have h₂ := mul_le_mul_of_nonneg_right (V.local_clock h ht right_mem_uIcc hm)
    (norm_nonneg (P.v t))
  have h₃ := mul_le_mul_of_nonneg_left (P.short_speed ht hb)
    (show 0 ≤ 2*P.C^3*M*P.elapsed V.s t by positivity)
  unfold M at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃,V.d_le t]

theorem impulse_short (ht : t ∈ P.I) (hb : P.Brief V.s t) :
    ‖V.d t‖ ≤ shortCost P.K * |t-V.s| * P.ω t * P.ω V.s * ‖V.e V.s‖ := by
  apply (V.local_displacement h ht hb).trans
  have he := P.elapsed_nn V.s t
  have hc := P.Cpos
  have hw := P.width_pos V.start t
  have hi := V.input_nn
  have hh := P.smallTime_pos
  have h₁ := mul_le_mul (V.input_weight hb) (P.short_duration V.start ht hb)
    (by positivity) (mul_nonneg (P.ω_pos V.start).le (norm_nonneg _))
  have h₂ := P.ω_pos ht
  have h₃ := P.tide_pos
  rw [budget,P.shortCost_eq]
  linarith only [mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ P.C^4*tideCost P.K*P.ω t)]

theorem impulse (ht : t ∈ P.I) :
    ‖V.d t‖ ≤ Arc.cost P.K * |t-V.s| * P.ω t * P.ω V.s * ‖V.e V.s‖ := by
  have ht' := P.ω_pos ht
  have hs' := P.ω_pos V.start
  have ha := P.long_pos
  have hb := P.shortCost_pos
  have hc := P.largeTime_pos
  by_cases he : P.Brief V.s t
  · apply (V.impulse_short h ht he).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (abs_nonneg _))
        ht'.le) hs'.le) (norm_nonneg _)
  apply (V.impulse_long h ht).trans
  have h₁ := P.long_duration V.start ht he
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ hs'.le
  apply mul_le_mul_of_nonneg_right _ ht'.le
  rw [Arc.cost]
  linarith only [mul_le_mul_of_nonneg_left h₁ ha.le,
    mul_nonneg hb.le (abs_nonneg (t-V.s))]

end Variation
end
end NewtonI.Kepler
