import NewtonI.Bulk.Far

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial.Slice
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Occupation Bulk
open scoped Classical
set_option maxRecDepth 3600
variable {A : Cover.Family} {R : Trial A} {G C D u t r p : ℝ} {i j : Fin A.n}
    {B T : Finset (Fin A.n)}
    (x : R.Slice G C D i u t r)
include x

lemma far_secant (h : R.omitSet i B) (hj : j ∈ R.farSet i B u t r)
    (hp : p ∈ Icc u t) :
    ‖R.P.force i j p - R.N⁻¹ • gravity (R.P.X i p - R.refX j p)‖ ≤
      12*(r+R.largeShift j)*(R.N⁻¹ * (R.gap i j p^3)⁻¹) := by
  let y := R.P.y i j p
  let z := R.P.X i p - R.refX j p
  have hy : 0 < ‖y‖ := R.P.rr (R.far_mem h hj).1.1 (x.sub hp)
  have hz : 0 < ‖z‖ := (mul_pos (by norm_num : (0:ℝ) < 10) x.pos).trans_le (x.far_pos h hj hp)
  have he : ‖y-z‖ = R.shift j p := by
    change ‖(R.P.X i p-R.P.X j p)-(R.P.X i p-R.refX j p)‖ = _
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
  have hu : ‖y-z‖ ≤ r+R.largeShift j := he.le.trans (R.displacement x.ctrl j
    (x.sub hp) (x.rho hp))
  have hc := secant_pointwise_le R.nn (norm_pos_iff.mp hy) (norm_pos_iff.mp hz)
    (x.same_gap h hj hp).1 (add_nonneg x.pos.le (R.large_nn _)) hu
  rw [R.force_eq,← smul_sub,gravity,gravity,neg_sub_neg,← neg_sub,smul_neg,norm_neg]
  apply hc.trans_eq
  rw [div_eq_mul_inv,mul_inv,← mul_assoc]

lemma difference (h : R.omitSet i B) (hj : j ∈ R.farSet i B u t r) :
    ‖R.offset i j u t r‖ ≤
      (12*r)*R.measAt i j u t r 3 + 12*R.largeShift j*R.measAt i j u t r 3 := by
  let P := R.testPair i j x.pos
  have hi : IntegrableOn P.K (Icc u t) volume := by
    have h' := P.int_K x.sub
    rwa [x.keep h hj] at h'
  have he : R.sampleF i j r (Icc u t) = ∫ v in Icc u t, P.K v := by
    change P.F _ = _
    rw [Probe.Trace.F,x.keep h hj]
  have ih : Integrable (fun p => R.N⁻¹ • P.K p) (volume.restrict (Icc u t)) := hi.smul R.N⁻¹
  rw [offset,kick,he,← integral_smul,← integral_sub
    ((R.P.cforce i j).integrableOn_Icc.mono_set x.sub) ih,
    ← add_mul,← mul_add,x.meas_eq h hj,← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  exact setIntegral_mono_on
    (((R.P.cforce i j).integrableOn_Icc.mono_set x.sub).sub ih).norm
    ((x.meas_int h hj 3).const_mul _) measurableSet_Icc (fun _ hp => x.far_secant h hj hp)

omit x in
lemma meas_sum (T : Finset (Fin A.n)) (ν : ℕ) : ∑ j ∈ T, R.measAt i j u t r ν ≤
    R.N⁻¹ * (∑ j, R.sampleA i j r (Icc u t) ν) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
    (fun _ _ _ => R.meas_nn _ _ _ _ _ _)

lemma far_mass (h : R.omitSet i B) :
    ∑ j ∈ R.farSet i B u t r, R.massAt i j u t ≤ 4*(C*R.step) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (((meas_sum (R:=R) (i:=i) (t:=t) (u:=u) (r:=r)) (R.farSet i B u t r) 2).trans x.second) (by norm_num : (0:ℝ) ≤ 4))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun _ hj => (x.pair_abs h hj).1)


end
end NewtonI.Physical.Trial.Slice
