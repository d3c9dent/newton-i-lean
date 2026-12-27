import NewtonI.TV.Density

/-!
# A one-sided density estimate for p:tv

Taylor's inequality is applied once at the comparison point and once in
the opposite direction. This directly gives the quadratic majorant with
any positive regularizing density m, including points where f vanishes.
No differentiation of the square root at a zero is needed.
-/
open MeasureTheory Metric Set Function
open CoulombR3.Section1
namespace NewtonI.VP.ClassicalDensity
noncomputable section
set_option maxHeartbeats 900000
variable {T t : ℝ} (P : ClassicalDensity T) (ht : t ∈ Icc 0 T)
include ht

theorem phaseD_lip (w z : PhasePoint) :
    ‖P.phaseD t w - P.phaseD t z‖ ≤ P.cf * ‖w-z‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (P.phaseDeriv2 t ht x).hasFDerivWithinAt)
    (fun x _ => P.derivBound2 t ht x) convex_univ (mem_univ z) (mem_univ w)

theorem taylor_upper (w z : PhasePoint) :
    P.f t w ≤ P.f t z + P.phaseD t z (w-z) + P.cf * ‖w-z‖^2 := by
  have h : ‖P.f t w - P.f t z - P.phaseD t z (w-z)‖ ≤ P.cf * ‖w-z‖ * ‖w-z‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun x _ => (P.phaseDeriv t ht x).hasFDerivWithinAt) ?_
      (convex_closedBall z ‖w-z‖) (mem_closedBall_self (norm_nonneg _)) ?_
    · intro x hx
      rw [mem_closedBall,dist_eq_norm] at hx
      exact (P.phaseD_lip ht x z).trans (mul_le_mul_of_nonneg_left hx P.hcf.le)
    · rw [mem_closedBall,dist_eq_norm]
  rw [Real.norm_eq_abs] at h
  linarith [(le_abs_self _).trans h]

theorem opposite (z d : PhasePoint) (a : ℝ) :
    a * P.phaseD t z d ≤ P.f t z + P.cf * a^2 * ‖d‖^2 := by
  have h := P.taylor_upper ht (z - a • d) z
  rw [sub_right_comm,sub_self,zero_sub,map_neg,map_smul,smul_eq_mul,norm_neg,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h
  linarith [P.nonneg t ht (z - a • d)]

theorem regularized_gradient (z d : PhasePoint) {m : ℝ} (hm : 0 < m) :
    P.phaseD t z d ≤ P.f t z * (P.cf * ‖d‖^2 / m) + m := by
  by_cases hd : d = 0
  · simp [hd,hm.le]
  have hd' := norm_pos_iff.mpr hd
  have hc := P.hcf
  let a := m / (P.cf * ‖d‖^2)
  have ha : 0 < a := by unfold a; positivity
  have he : a*(P.cf * ‖d‖^2) = m := div_mul_cancel₀ m (by positivity)
  have hh := P.opposite ht z d a
  have ht' : P.cf * a^2 * ‖d‖^2 = a*m := by
    calc
      _ = a * (a*(P.cf*‖d‖^2)) := by ring
      _ = a*m := by rw [he]
  rw [ht'] at hh
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [mul_add,← mul_assoc,mul_comm a (P.f t z),mul_assoc,← mul_div_assoc,he,
    div_self hm.ne',mul_one]
  exact hh

theorem taylor_regularized (w z : PhasePoint) {m : ℝ} (hm : 0 < m) :
    P.f t w ≤ (P.f t z + m) * (1 + P.cf * ‖w-z‖^2 / m) := by
  have hg := P.regularized_gradient ht z (w-z) hm
  have he : m * (P.cf * ‖w-z‖^2 / m) = P.cf * ‖w-z‖^2 := by field_simp
  linarith [P.taylor_upper ht w z]

end
end NewtonI.VP.ClassicalDensity
