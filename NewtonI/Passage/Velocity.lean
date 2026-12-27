import NewtonI.Passage.Radial

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

namespace Arc
variable (P : Arc) {t : ℝ}

lemma fall_sq (t : ℝ) : P.fall t ^ 2 = P.m*(P.r t)⁻¹ :=
  Real.sq_sqrt (mul_nonneg P.mm.le (by positivity))

lemma fall_pos (ht : t ∈ P.J₀) : 0 < P.fall t :=
  Real.sqrt_pos_of_pos (mul_pos P.mm (inv_pos.mpr (P.rr ht)))

lemma θ_pos : 0 < P.θ := div_pos (mul_pos P.mm (inv_pos.mpr P.pp)) (pow_pos P.QQ _)
lemma A_pos : 0 < P.A := div_pos P.mm (mul_pos (pow_pos P.pp _) (pow_pos P.QQ _))
lemma h_pos : 0 < P.h := div_pos P.pp P.QQ

lemma fall_max (ht : t ∈ P.J₀) : P.fall t ≤ Real.sqrt P.θ * P.Q := by
  have he : 0 ≤ Real.sqrt P.θ * P.Q := mul_nonneg (Real.sqrt_nonneg _) P.QQ.le
  apply le_of_sq_le_sq _ he
  rw [P.fall_sq,mul_pow,Real.sq_sqrt P.θ_pos.le,θ,div_mul_cancel₀ _ (pow_pos P.QQ _).ne']
  exact mul_le_mul_of_nonneg_left (inv_anti₀ P.pp (P.minimal _ ht)) P.mm.le

lemma fast_v (hf : ¬ P.Far) (ht : t ∈ P.J₀) :
    P.Q/4 ≤ ‖P.v t‖ ∧ ‖P.v t‖ ≤ 2*P.M*P.Q + 2*P.fall t := by
  obtain ⟨hl,hu⟩ := P.positive_energy hf ht
  unfold energy at hl hu
  have h₁ := P.fall_pos ht
  have h₂ := mul_pos P.MM P.QQ
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith [mul_pos P.mm (inv_pos.mpr (P.rr ht)),sq_nonneg P.Q]
  · apply le_of_sq_le_sq _ (by linarith)
    linarith [P.fall_sq t,mul_pos h₂ h₁,sq_nonneg (P.M*P.Q)]

theorem velocity (ht : t ∈ P.J₀) :
    ‖P.v t‖ ≤ (3+2*P.H)*P.M*P.Q + 2*P.fall t := by
  by_cases hf : P.Far
  · linarith [P.far_speed hf ht,P.fall_pos ht]
  · linarith [(P.fast_v hf ht).2,mul_nonneg P.HH (mul_pos P.MM P.QQ).le,mul_pos P.MM P.QQ]

lemma radius_max (ht : t ∈ P.J₀) : P.r t ≤ 2*P.M*P.Q := by
  by_cases hf : P.Far
  · linarith [(P.far_radius hf ht).2,P.r₀]
  · linarith [(P.orbit.workgain (P.fast_test hf) ht).1,
      mul_le_mul_of_nonneg_right P.short (P.a_positive hf).le,P.a_upper hf,mul_pos P.MM P.QQ]

def C := (6+2*P.H)*P.M

lemma C_large : 6 ≤ P.C := by
  unfold C
  linarith [P.support,mul_nonneg P.HH P.MM.le]

theorem speed_scale (ht : t ∈ P.J₀) :
    P.T*P.Q/2 ≤ P.qAt t ∧ P.qAt t ≤ P.C*(1+Real.sqrt P.θ)*P.Q := by
  have hq : P.qAt t = min 1 (P.r t + ‖P.v t‖ + P.fall t) := scale_eq P.n
  rw [hq]
  constructor
  · apply le_min
    · linarith [mul_le_mul_of_nonneg_left P.Q_one P.time.le,P.short]
    by_cases hf : P.Far
    · linarith [P.far_base hf,(P.far_radius hf ht).1,norm_nonneg (P.v t),P.fall_pos ht]
    · linarith [(P.fast_v hf ht).1,mul_le_mul_of_nonneg_right P.short P.QQ.le,P.QQ,P.rr ht,
        P.fall_pos ht]
  · apply le_trans (min_le_right _ _)
    have h : 6* (Real.sqrt P.θ * P.Q) ≤ P.C * (Real.sqrt P.θ * P.Q) :=
      mul_le_mul_of_nonneg_right P.C_large (mul_nonneg (Real.sqrt_nonneg _) P.QQ.le)
    unfold C at *
    linarith [P.velocity ht,P.radius_max ht,P.fall_max ht,P.fall_pos ht,mul_pos P.MM P.QQ]

end Arc

end
end NewtonI.Passage
