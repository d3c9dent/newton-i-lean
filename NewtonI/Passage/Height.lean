import NewtonI.Passage.Visit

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
variable (a₀ : Parameters)

lemma start_le : (P.pulse a₀).start ≤ P.A := by
  rw [P.pulse_init,Arc.A]
  exact div_le_div_of_nonneg_left P.mm.le
    (mul_pos (pow_pos P.pp _) (pow_pos P.QQ _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ P.pp.le (P.minimal _ P.zero) 2)
      (sq_nonneg _))

lemma D_lower : P.Q * P.A / (8*P.V) ≤ (P.pulse a₀).dStar.mass := by
  by_cases h : 2*P.p < P.r 0
  · apply (P.visit_D h).trans
    exact (P.pulse a₀).dStar.pos_le P.orbit.time (P.pulse a₀).dd
  apply le_trans _ ((P.pulse a₀).dStar.init_le P.orbit.time (P.pulse a₀).dd)
  have hq := P.QQ
  have hp := P.pp
  have hv := P.V_pos
  have hr := P.rr P.zero
  have hn : 0 < (P.n:ℝ) := by exact_mod_cast P.sample
  rw [Pulse.initial_D,P.pulse_Q]
  change _ ≤ P.m/(P.r 0^2*P.Q)
  unfold Arc.A
  field_simp
  linarith [pow_le_pow_left₀ hr.le (le_of_not_gt h) 2,
    mul_le_mul_of_nonneg_right P.V_one (sq_nonneg P.p),sq_nonneg P.p]

lemma D_height :
    P.Q*P.A/(8*P.V) ≤ (P.pulse a₀).dStar.mass ∧
      (P.pulse a₀).dStar.mass ≤ 1728003*P.Q*P.A := by
  refine ⟨P.D_lower a₀,?_⟩
  rw [(P.pulse a₀).dStar.total P.orbit.time (P.pulse a₀).dd]
  change (P.pulse a₀).start*(P.pulse a₀).Q + (∫ t in (0:ℝ)..P.s, P.D t) ≤ _
  rw [P.pulse_Q]
  linarith [P.D_upper,mul_le_mul_of_nonneg_right (P.start_le a₀) P.QQ.le]

lemma qHat_bound {v : ℝ} (hv : v ≤ P.s) : (P.pulse a₀).qHat v ≤ P.V * P.Q :=
  (P.speed_scale (show max v 0 ∈ P.J₀ from
    ⟨le_max_right _ _,max_le hv P.orbit.time⟩)).2

lemma raw_lower : P.A / (8*P.V^2) ≤ (P.pulse a₀).Z * (P.pulse a₀).raw.mass := by
  have h := (P.D_lower a₀).trans ((P.pulse a₀).dStar_bound MeasurableSet.univ
    (mul_pos P.V_pos P.QQ).le (fun _ ht => P.qHat_bound a₀ ht.2.2))
  apply (mul_le_mul_iff_right₀ (mul_pos P.V_pos P.QQ)).mp
  have hv := P.V_pos
  exact (show P.V*P.Q*(P.A/(8*P.V^2)) = P.Q*P.A/(8*P.V) by field_simp).le.trans
    (h.trans_eq (by ring))

lemma W_bound (ht : t ∈ P.J₀) :
    (P.pulse a₀).W t ≤ (8*(P.pulse a₀).L^2/(P.T*P.Q))*P.D t := by
  apply ((P.pulse a₀).W_upper ht).trans
  apply mul_le_mul_of_nonneg_right _ (P.D_nonneg _)
  refine (div_le_div_of_nonneg_left (by positivity) (half_pos (mul_pos P.time P.QQ))
    (P.speed_scale ht).1).trans_eq ?_
  ring

lemma W_total :
    (∫ t in (0:ℝ)..P.s, (P.pulse a₀).W t) ≤
      (13824016*(P.pulse a₀).L^2/P.T)*P.A := by
  have hq := P.QQ
  have ht := P.time
  have he := intervalIntegral.integral_mono_on (μ:=volume) P.orbit.time
    ((P.pulse a₀).cW.intervalIntegrable_of_Icc P.orbit.time)
    ((P.cD.intervalIntegrable_of_Icc P.orbit.time).const_mul _)
      (fun _ h => P.W_bound a₀ h)
  rw [intervalIntegral.integral_const_mul] at he
  apply he.trans
  exact (mul_le_mul_of_nonneg_left P.D_upper (by positivity)).trans_eq (by field_simp; ring)

lemma I_height : P.I ≤ 28802*(P.p*P.Q)*P.A := by
  have hp := P.pp
  have hq := P.QQ
  apply P.impulse_upper.trans
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg (by norm_num) P.QQ.le)).trans_eq
    (by unfold θ Arc.A; field_simp)

def coefficient := 1 + (P.pulse a₀).ℓ⁻¹*28802*(P.p*P.Q) + 13824016*(P.pulse a₀).L^2/P.T

lemma raw_upper : (P.pulse a₀).Z * (P.pulse a₀).raw.mass ≤ P.coefficient a₀ * P.A := by
  rw [Pulse.raw_mass,mul_div_cancel₀ _ (P.pulse a₀).ZZ.ne']
  apply (add_le_add (add_le_add (P.start_le a₀)
    (mul_le_mul_of_nonneg_left P.I_height (inv_pos.mpr (P.pulse a₀).length).le))
      (P.W_total a₀)).trans_eq
  unfold coefficient
  ring

theorem weight_height (E : Extra (P.pulse a₀)) :
    P.A / (8*P.V^2) ≤ (P.pulse a₀).Z * E.w ∧
    (P.pulse a₀).Z * E.w ≤ E.R * P.coefficient a₀ * P.A := by
  have hz := (P.pulse a₀).ZZ
  refine ⟨(P.raw_lower a₀).trans (mul_le_mul_of_nonneg_left E.mass_bounds.1 hz.le),?_⟩
  apply (mul_le_mul_of_nonneg_left E.mass_bounds.2 hz.le).trans
  linarith [mul_le_mul_of_nonneg_left (P.raw_upper a₀) E.R_pos.le]

end Arc

end
end NewtonI.Passage
