import NewtonI.Weights.Uniform

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2

namespace Uniform
variable {P : Pulse} {E : Extra P} {τ C t : ℝ} (U : Uniform E τ C)
include U

lemma negative_duration : P.width τ ≤ C^2*P.d := by
  have hq := P.QQ
  have hc := U.pos
  have he : P.width τ ≤ P.r 0/P.Q :=
    div_le_div_of_nonneg_right (U.minimal _ P.zero) P.QQ.le
  rw [Pulse.d,mul_min_of_nonneg _ _ (sq_nonneg _)]
  apply he.trans
  refine le_min ?_ (le_mul_of_one_le_left (div_nonneg (P.rad _ P.zero).le hq.le)
    (one_le_pow₀ U.one))
  apply ((div_le_iff₀ hq).mpr U.initial).trans
  have h : 1 ≤ C*P.a := (inv_le_iff_one_le_mul₀ P.back).mp U.back
  linarith [mul_le_mul_of_nonneg_left h hc.le]

lemma flat_i (ht : t ∈ P.J) : P.i t * P.width τ ≤ C*P.amp τ := by
  have hp := U.pp
  have hq := P.QQ
  have he : P.i t ≤ P.m*(P.r τ^2)⁻¹ :=
    mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hp 2)
      (pow_le_pow_left₀ hp.le (U.minimal _ ht) 2)) P.mm.le
  calc
    _ ≤ P.m*(P.r τ^2)⁻¹ * P.width τ := mul_le_mul_of_nonneg_right he U.hh.le
    _ = P.r τ*P.Q*P.amp τ := by unfold Pulse.width Pulse.amp; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right U.pQ U.AA.le

lemma flat_D (ht : t ∈ P.J) : P.D t * P.width τ ≤ P.Q*P.amp τ := by
  have hp := U.pp
  have hq := P.QQ
  have he : P.D t ≤ P.m*(P.r τ^3)⁻¹ :=
    mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hp 3)
      (pow_le_pow_left₀ hp.le (U.minimal _ ht) 3)) P.mm.le
  exact (mul_le_mul_of_nonneg_right he U.hh.le).trans_eq (by
    unfold Pulse.width Pulse.amp; field_simp)

lemma flat_W (ht : t ∈ P.J) : P.W t * P.width τ ≤ 4*C^3*P.amp τ := by
  have hp := U.pp
  have hq := P.QQ
  have hc := U.pos
  have ha := U.AA
  calc
    _ ≤ 4*P.L^2*C/P.Q*P.D t*P.width τ :=
      mul_le_mul_of_nonneg_right (U.W_cap ht) U.hh.le
    _ ≤ 4*P.L^2*C/P.Q*(P.Q*P.amp τ) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (U.flat_D ht) (by positivity)
    _ = 4*P.L^2*C*P.amp τ := by field_simp
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (log_pos_of_three_le P.sample).le U.log 2) (mul_pos hc ha).le]

lemma flat_pos (ht : t ∈ P.J) : P.rate t * P.width τ ≤ 5*C^3*P.amp τ := by
  have hi := mul_le_mul U.ℓ (U.flat_i ht) (mul_nonneg (P.i_nn _) U.hh.le) U.pos.le
  unfold Pulse.rate
  linarith [U.flat_W ht,mul_le_mul_of_nonneg_right (U.power 2 3 (by decide)) U.AA.le]

theorem density_bound {A : Set ℝ} (ha : MeasurableSet A) :
    E.ω.μ A ≤ ENNReal.ofReal (40*C^10*E.w/P.width τ) * volume A := by
  have hc := U.pos
  have hw := E.w_pos
  have hd := U.hh
  have ha' := U.AA
  have h : C^2*(5*C^3*P.amp τ) ≤ 40*C^10*E.w := by
    linarith [mul_le_mul_of_nonneg_left U.base_weight (pow_pos hc 5).le]
  apply E.ω.bound ha P.dd (by positivity)
  · rw [le_div_iff₀ hd]
    apply le_trans _ h
    change E.Λ*(P.start/P.Z)/P.d*P.width τ ≤ _
    have he : E.Λ*P.Z⁻¹ ≤ C^2 :=
      (mul_le_mul_of_nonneg_right E.Λ_upper (inv_pos.mpr P.ZZ).le).trans U.factor
    have h' := (div_le_iff₀ P.dd).mpr U.negative_duration
    calc
      _ = (E.Λ*P.Z⁻¹)*(P.width τ/P.d)*P.start := by ring
      _ ≤ C^2*C^2*P.amp τ := mul_le_mul
        (mul_le_mul he h' (div_nonneg hd.le P.dd.le) (sq_nonneg _))
        U.initial_mass P.initial.le (by positivity)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right (U.power 4 5 (by decide)) ha'.le, mul_pos (pow_pos hc 5) ha']
  · intro t ht
    rw [le_div_iff₀ hd]
    apply (mul_le_mul_of_nonneg_right (E.upper ht) hd.le).trans
    change E.R*(P.rate t/P.Z)*P.width τ ≤ _
    calc
      _ = E.R*P.Z⁻¹*(P.rate t*P.width τ) := by ring
      _ ≤ _ := (mul_le_mul U.factor (U.flat_pos ht)
        (mul_nonneg (P.rate_nn ht) hd.le) (sq_nonneg _)).trans h

end Uniform

end
end NewtonI.Weights
