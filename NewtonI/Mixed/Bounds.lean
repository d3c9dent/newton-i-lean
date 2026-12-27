import NewtonI.Mixed.Passage

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}

open Local
variable (S : Trial A) {J : Set ℝ}

abbrev traceK := A.b^102*R.C
lemma traceK_pos : 0 < R.traceK := mul_pos (pow_pos A.bp _) R.pos_C
lemma Z_le : R.Z ≤ R.C :=
  (mul_le_of_le_one_left (log_pos_of_three_le R.P.sample).le R.P.a.one).trans R.ready.log
lemma Z_pos : 0 < R.Z := mul_pos R.P.a.cost (log_pos_of_three_le R.P.sample)
lemma Z_sqrt : Real.sqrt R.Z ≤ R.C :=
  Real.sqrt_le_iff.mpr ⟨R.pos_C.le,R.Z_le.trans (le_self_pow₀ R.unit_C (by decide))⟩

lemma whole_invr (s : R.Stopped) (a : R.traceSize) (e : Edge A.n) (ht : t ∈ R.P.J) :
    (R.rad e t)⁻¹ ≤ R.traceK*Real.sqrt (R.N*R.G.w e) := by
  apply (R.polynomial_trace s a e ht).trans
  change A.b^102 * Real.sqrt (R.N*(R.Z*R.G.w e)) ≤ _
  rw [mul_left_comm R.N,Real.sqrt_mul R.Z_pos.le,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left R.Z_sqrt
    (pow_pos A.bp _).le) (Real.sqrt_nonneg _)

lemma whole_imp (s : R.Stopped) (e : Edge A.n) (hu : 0 ≤ u) (hs : u ≤ R.P.s) :
    (∫ t in (0:ℝ)..u, (R.N*R.rad e t^2)⁻¹) ≤ R.traceK*Real.sqrt (R.G.w e/R.N) := by
  rw [intervalIntegral.integral_of_le hu,← integral_Icc_eq_integral_Ioc]
  apply (Repeat.impulse_restrict R.nn (R.regular e) hs).trans
  rw [R.impulse_eq]
  apply (s.impulse e).trans
  change A.b^100*Real.sqrt (R.Z*R.G.w e/R.N) ≤ _
  rw [mul_div_assoc,Real.sqrt_mul R.Z_pos.le,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_right₀ A.b1 (by decide : 100 ≤ 102)) R.Z_sqrt
    (Real.sqrt_nonneg _) (pow_pos A.bp _).le) (Real.sqrt_nonneg _)

lemma log_ratio (s : R.Stopped) (h : R.G.isolated R.L e) :
    Real.log (1+R.G.Q e*R.P.s/R.G.p e) ≤ 2*R.C := by
  have hh : pulseTheta R.N (R.G.p e) (R.G.Q e) ≤ R.C := by
    rw [pulseTheta,one_div]
    refine (R.G.θ_eq e).le.trans ?_
    exact (R.uniform s h).depth
  apply (Repeat.width_log R.one (R.G.pp e) (R.G.QQ e)
    ((R.G.path e).scale_upper _ (R.G.path e).zero) R.P.origin
    (R.P.duration.trans A.D.B.hT_le_one) hh).trans
  have ha : Real.log R.N ≤ R.C := R.ready.log
  linarith only [Real.log_le_sub_one_of_pos (by linarith [R.pos_C] : 0 < 1+R.C),ha]

lemma width_form (e f : Edge A.n) (t : ℝ) :
    R.kernel S e f t = 2/R.N*((R.rad e t^2 * S.rad f t)⁻¹ + (R.rad e t * S.rad f t^2)⁻¹) := by
  change 2/(R.N*R.rad e t*S.rad f t)*((R.rad e t)⁻¹+(S.rad f t)⁻¹) = _
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  ring

lemma C_eq : R.C = A.b^Settings.power (profilePower A) := by rw [R.scale]
lemma sameC : R.C = S.C := R.C_eq.trans S.C_eq.symm

abbrev widthK := 2*S.traceK*(R.C+1)*(1+4*R.C*(R.C+1))*R.K

lemma width_poly : R.widthK S ≤ A.b^102*R.K^2 := by
  have hc := R.unit_C
  have hp := R.pos_C
  have hb := A.bp
  have hk : 0 < R.K := zero_lt_one.trans_le (hc.trans (Edges.common_large hc))
  unfold widthK traceK
  rw [← R.sameC]
  have h : 2*R.C*(R.C+1)*(1+4*R.C*(R.C+1)) ≤ R.K := by
    have hh {j : ℕ} (hj : j ≤ 13) : R.C^j ≤ R.C^13 := pow_le_pow_right₀ hc hj
    unfold K Edges.common
    linarith only [hh (by decide : 4 ≤ 13),hh (by decide : 3 ≤ 13),
      hh (by decide : 2 ≤ 13),hh (by decide : 1 ≤ 13),pow_pos hp 13]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ A.b^102*R.K by positivity)]

end
end NewtonI.Physical.Trial
