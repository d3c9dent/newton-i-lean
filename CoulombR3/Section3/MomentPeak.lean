import CoulombR3.Section3.MomentBase
open SimpleGraph MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.PinMoment
open Section1 Section2 Section2.Repeat Section2.Sync Pins
noncomputable section
set_option maxHeartbeats 2200000
variable {n : ℕ} {P Q : GroupSystem n} {e : LocalEdge P} {f : LocalEdge Q}
  {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams} {A d M : ℝ}


variable {E : Set ℝ} {x : ℝ}

theorem peak_first (e : LocalEdge P) (F : PulseProfile P e.left e.right)
    {R : ℝ} (hr : 0 ≤ R) (near : |x-F.tau| ≤ R*F.h) :
    first e (Icc 0 P.t₁) x ≤ (F.c^3)⁻¹*(1+R)*pulseTheta P.N F.p F.Q := by
  have a : first e (Icc 0 P.t₁) F.tau ≤ (F.c^3)⁻¹*pulseTheta P.N F.p F.Q := by
    simpa only [first,cubic,Repeat.radius,div_eq_mul_inv] using F.impulse_moment.2
  have b : amount e (Icc 0 P.t₁) ≤ (F.c^3)⁻¹*F.Dscale := by
    simpa [amount,cubic,Repeat.radius] using F.cubic_tail (M:=0) le_rfl
  have nn : 0 ≤ amount e (Icc 0 P.t₁) :=
    setIntegral_nonneg measurableSet_Icc fun t h => cubic_nonneg F.h0 h
  refine (first_shift e F.h0 measurableSet_Icc (Subset.refl _) _ F.tau).trans
    ((add_le_add a (mul_le_mul near b nn (mul_nonneg hr F.h_pos.le))).trans_eq ?_)
  have id : F.h*F.Dscale = pulseTheta P.N F.p F.Q := by
    unfold PulseProfile.h PulseProfile.Dscale pulseTheta
    have := P.hN
    have := F.p_pos
    have := F.hQ
    field_simp
  rw [← id]
  ring

/-- Enlarge the comparison Repeat.radius on the discarded central interval. On the
retained tail this Repeat.radius is always below the physical Repeat.radius. -/
theorem peak_outer (e : LocalEdge P) (F : PulseProfile P e.left e.right)
    {D : ℝ} (hd : 0 < D) (near : |x-F.tau| ≤ D)
    (me : MeasurableSet E) (sub : E ⊆ Icc 0 P.t₁) (far : ∀ t ∈ E, 2*D ≤ |t-x|) :
    first e E x ≤ 16*(F.c^3)⁻¹*pulseTheta P.N F.p F.Q * F.h / D := by
  let ρ := fun t => F.c/2*(F.Q*D+F.Q*|t-F.tau|)
  have np := P.hN
  have cp := F.hc
  have qp := F.hQ
  have pp := F.p_pos
  have rp (t) : 0 < ρ t := by unfold ρ; positivity
  have z : 0 ≤ P.t₁ := F.htau.1.trans F.htau.2
  have cont : Continuous ρ := by unfold ρ; fun_prop
  let f := fun t => |t-F.tau|/(P.N*ρ t^3)
  have ig : IntegrableOn f (Icc 0 P.t₁) := by
    have h : Continuous f := (continuous_id.sub continuous_const).abs.div
      (continuous_const.mul (cont.pow 3)) (fun t => (mul_pos np (pow_pos (rp t) 3)).ne')
    exact h.continuousOn.integrableOn_compact isCompact_Icc
  have h := (IsolatedPair.lemma_2_3_pulse_integrals np (mul_pos qp hd) qp
    (half_pos cp) z F.htau cont.continuousOn (fun _ _ => le_rfl)).2
  rw [intervalIntegral.integral_of_le z,← integral_Icc_eq_integral_Ioc] at h
  calc
    first e E x ≤ ∫ t in E, 2*f t := by
      refine setIntegral_mono_on (first_int e F.h0 sub _) ((ig.mono_set sub).const_mul _) me ?_
      intro t ht
      have z₁ := far t ht
      have z₂ := abs_sub_le t F.tau x
      rw [abs_sub_comm F.tau x] at z₂
      have smaller : ρ t ≤ Repeat.radius e t := by
        apply le_trans _ (F.hr t (sub ht)).1
        unfold ρ
        rw [div_mul_eq_mul_div]
        change F.c * _ / 2 ≤ F.c * (F.p + F.Q*|t-F.tau|)
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left (show D ≤ |t-F.tau| by linarith) qp.le]) cp.le
      unfold cubic f
      rw [div_eq_mul_inv,← mul_assoc]
      exact mul_le_mul (by linarith) (inv_anti₀ (by positivity [rp t])
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rp t).le smaller 3) np.le))
        (by positivity [(regular e F.h0 le_rfl).pos _ (sub ht)]) (by positivity)
    _ ≤ 2*(∫ t in Icc (0:ℝ) P.t₁, f t) := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact setIntegral_mono_set ig (Eventually.of_forall fun t => by
        unfold f; positivity [rp t]) (Eventually.of_forall sub)
    _ ≤ 2*(1/(F.c/2)^3*pulseTheta P.N (F.Q*D) F.Q) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by unfold pulseTheta PulseProfile.h; field_simp; ring

end
end CoulombR3.Section3.PinMoment
