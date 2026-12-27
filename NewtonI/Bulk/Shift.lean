import NewtonI.Bulk.Motion

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Occupation Net
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D G r ρ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {S : NewtonSample A.D.B A.n Ω} {ω : Ω}

abbrev refE (i : Fin A.n) (t : ℝ) := A.D.B.E t (R.refX i t)
abbrev err (i : Fin A.n) (t : ℝ) := ∫ v in (0:ℝ)..t, R.P.E i v - R.refE i v
abbrev accum (i : Fin A.n) (t : ℝ) := ∫ v in (0:ℝ)..t, R.shift i v
abbrev env (i : Fin A.n) (t : ℝ) := R.coef*R.step*R.rho t+R.drive i
def gron (L : ℝ) := 1 + L * Real.exp L
abbrev gr (_ : Trial A) := gron A.D.B.L0

lemma gr_pos : 0 < R.gr := add_pos_of_pos_of_nonneg zero_lt_one
  (mul_nonneg A.D.B.hL0 (Real.exp_pos _).le)
lemma time_one (ht : t ∈ R.P.J) : t ≤ 1 := (R.P.full ht).2.trans A.D.B.hT_le_one
lemma c_refE (i : Fin A.n) : ContinuousOn (R.refE i) R.P.J :=
  A.D.B.hE_cont.comp (continuousOn_id.prodMk (R.c_refX i)) (fun _ h => ⟨R.P.full h,trivial⟩)
lemma c_accum (i : Fin A.n) : ContinuousOn (R.accum i) R.P.J := by
  simpa only [uIcc_of_le R.P.origin] using
    intervalIntegral.continuousOn_primitive_interval'
      ((R.cshift i).intervalIntegrable_of_Icc R.P.origin) left_mem_uIcc

lemma err_le (i : Fin A.n) (ht : t ∈ R.P.J) : ‖R.err i t‖ ≤ A.D.B.L0 * R.accum i t := by
  apply (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
  rw [accum,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on ht.1
    ((((R.P.cE i).sub (R.c_refE i)).norm.mono (R.sub_I ht)).intervalIntegrable)
    ((((R.cshift i).const_mul _).mono (R.sub_I ht)).intervalIntegrable)
    (fun u _ => A.D.B.hE_lip_global u _ _)

lemma drift_le (s : R.Stopped) (i : Fin A.n) (ht : t ∈ R.P.J) :
    R.vs i t ≤ (R.coef*R.rho t + R.drive i) + A.D.B.L0*R.accum i t := by
  have he : R.refV i t - (R.P.x i).2 = ∫ v in (0:ℝ)..t, R.refE i v :=
    A.D.B.hΦ_ode_vel t (R.P.full ht) _
  have hd := R.deviation_eq i ht
  rw [deviation] at hd
  have eq : R.P.V i t - R.refV i t =
      R.P.smooth i (R.maskAt i) t + R.retainedForce i t + R.err i t := by
    rw [err,intervalIntegral.integral_sub ((R.P.cE i).mono (R.sub_I ht)).intervalIntegrable
      ((R.c_refE i).mono (R.sub_I ht)).intervalIntegrable,← he,sub_eq_iff_eq_add.mp hd]
    abel
  rw [vs,eq]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (s.smooth i t ht) (R.retained_drive s i ht)))
    (R.err_le i ht))

lemma shift_integral (s : R.Stopped) (i : Fin A.n) (ht : t ∈ R.P.J) :
    R.shift i t ≤ R.env i t + A.D.B.L0*(∫ v in (0:ℝ)..t, R.accum i v) := by
  have hd : Continuous R.rho := continuous_bulkRho _ _
  have hi := (hd.const_mul R.coef).intervalIntegrable (μ:=volume) 0 t
  have he := (((R.c_accum i).const_mul A.D.B.L0).mono (R.sub_I ht)).intervalIntegrable (μ:=volume)
  apply (R.shift_le i ht).trans
  apply (intervalIntegral.integral_mono_on ht.1
    ((R.cvs i).mono (R.sub_I ht)).intervalIntegrable
    ((hi.add (intervalIntegrable_const (c:=R.drive i))).add he)
    (fun _ h => R.drift_le s i (Icc_subset_Icc_right ht.2 h))).trans
  rw [intervalIntegral.integral_add (hi.add intervalIntegrable_const) he,
    intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,sub_zero,smul_eq_mul,env,mul_assoc R.coef]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (integral_bulkRho_le R.two ht.1) R.coef_nn)
    (mul_le_of_le_one_left (R.drive_nn i) (R.time_one ht))) le_rfl

theorem shift_bound (s : R.Stopped) (i : Fin A.n) (ht : t ∈ R.P.J) :
    R.shift i t ≤ R.gr * R.env i t := by
  have h := mul_nonneg R.coef_nn R.step_pos.le
  have hd : Continuous R.rho := continuous_bulkRho _ _
  exact gronwall_shift_bound (Z:=R.shift i) (A:=R.env i)
    R.P.origin (R.P.duration.trans A.D.B.hT_le_one) A.D.B.hL0
    (R.cshift i) (fun _ _ => norm_nonneg _)
    ((hd.const_mul _).add continuous_const).continuousOn
    (fun t _ => add_nonneg (mul_nonneg h (R.rho_pos t).le) (R.drive_nn i))
    (fun _ _ _ _ hu => add_le_add (mul_le_mul_of_nonneg_left
      (bulkRho_le_of_le R.two hu) h) le_rfl)
    (fun _ hu => R.shift_integral s i hu) t ht


end
end NewtonI.Physical.Trial
