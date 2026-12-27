import NewtonI.Passage.Absorb

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

namespace Arc
variable (P : Arc) {t : ℝ}

def Far := 3*P.T*‖P.u 0‖ ≤ P.r 0
def a := Real.sqrt (2*en P.m P.y P.u 0)

lemma fast_speed (hf : ¬ P.Far) : P.Q/2 ≤ ‖P.u 0‖ := by
  unfold Far at hf
  linarith [P.incident,mul_le_mul_of_nonneg_right P.short (norm_nonneg (P.u 0)),P.QQ]

lemma energy_base (hf : ¬ P.Far) : P.a^2 = 2*en P.m P.y P.u 0 := by
  rw [a,Real.sq_sqrt]
  unfold en energy
  linarith [P.initial_E,pow_le_pow_left₀ (div_nonneg P.QQ.le (by norm_num)) (P.fast_speed hf) 2,
    sq_nonneg P.Q]

lemma a_lower (hf : ¬ P.Far) : P.Q/3 ≤ P.a := by
  apply le_of_sq_le_sq _ (show 0 ≤ P.a from Real.sqrt_nonneg _)
  rw [P.energy_base hf]
  unfold en energy
  linarith [P.initial_E,pow_le_pow_left₀ (div_nonneg P.QQ.le (by norm_num)) (P.fast_speed hf) 2,
    sq_nonneg P.Q]

lemma a_positive (hf : ¬ P.Far) : 0 < P.a :=
  lt_of_lt_of_le (div_pos P.QQ (by norm_num)) (P.a_lower hf)

lemma a_upper (hf : ¬ P.Far) : P.a ≤ P.M * P.Q := by
  apply le_trans _ P.v₀
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [P.energy_base hf]
  unfold en energy
  linarith [mul_nonneg P.mm.le (inv_nonneg.mpr (P.rr P.zero).le)]

lemma fast_test (hf : ¬ P.Far) :
    WorkTest P.s P.m P.H P.T P.a P.G P.y P.u P.g := by
  have ha := P.a_positive hf
  have hq := P.QQ
  have hT := P.time
  have h₁ := P.a_lower hf
  have h₂ := pow_le_pow_left₀ (div_nonneg hq.le (by norm_num)) h₁ 2
  refine ⟨P.time,P.duration,P.window,ha,by linarith [P.energy_base hf],?_,?_,
    P.primitive,by linarith [P.G_small],by change 2*P.G*P.I ≤ _; linarith [P.G_I,sq_nonneg P.Q]⟩
  · have hv : ‖P.u 0‖ ≤ 31/30*P.a := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Orbit.energy_exact P.m P.y P.u 0,← P.energy_base hf]
      linarith [P.initial_E,sq_nonneg P.Q]
    unfold Far at hf
    linarith [mul_le_mul_of_nonneg_left hv hT.le]
  · rw [div_le_iff₀ (by positivity : 0 < P.T*P.a^3)]
    have h₃ : P.Q^3 ≤ 27*P.a^3 := by linarith [pow_le_pow_left₀ (by positivity) h₁ 3]
    have h₄ : 10^8 ≤ P.T*P.b^3 := by
      linarith [P.large,mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ P.b_one (show 1 ≤ 3 by decide)) hT.le]
    linarith [mul_le_mul_of_nonneg_left P.small_mass hT.le,mul_le_mul_of_nonneg_left h₃ hT.le,
      mul_le_mul_of_nonneg_left h₄ P.mm.le,P.mm]

lemma physical_difference (ht : t ∈ P.J₀) :
    |energy P.m (P.y t) (P.v t) - en P.m P.y P.u t| ≤ P.Q^2/100000 := by
  have he : P.u t = P.v t - P.g t := (add_sub_cancel_right _ _).symm
  have hh : en P.m P.y P.u t =
      energy P.m (P.y t) (P.v t) + ‖P.g t‖^2/2 - ⟪P.v t,P.g t⟫ := by
    unfold en energy
    rw [he,norm_sub_sq_real]
    ring
  have hg := pow_le_pow_left₀ (norm_nonneg _) ((P.primitive _ ht).trans P.G_small) 2
  have hi : |⟪P.v t,P.g t⟫| ≤ P.Q^2/10^6 := by
    rw [← Real.norm_eq_abs]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (P.primitive _ ht) (norm_nonneg _)).trans
      (P.G_product ((P.v_bound ht).trans P.budget_bound))
  rw [hh]
  rcases abs_le.mp hi with ⟨h₁,h₂⟩
  exact abs_le.mpr (by constructor <;> linarith [sq_nonneg P.Q,sq_nonneg ‖P.g t‖])

theorem positive_energy (hf : ¬ P.Far) (ht : t ∈ P.J₀) :
    P.Q^2/30 ≤ energy P.m (P.y t) (P.v t) ∧
    energy P.m (P.y t) (P.v t) ≤ (P.M * P.Q)^2 := by
  have he := (P.orbit.workgain (P.fast_test hf) ht).2.1
  have hl := pow_le_pow_left₀ (div_nonneg P.QQ.le (by norm_num)) (P.a_lower hf) 2
  have hu := pow_le_pow_left₀ (P.a_positive hf).le (P.a_upper hf) 2
  rcases abs_le.mp (P.physical_difference ht) with ⟨hg₁,hg₂⟩
  rcases abs_lt.mp he with ⟨he₁,he₂⟩
  constructor <;> linarith [P.energy_base hf,sq_nonneg P.Q]

end Arc

end
end NewtonI.Passage
