import NewtonI.Bulk.Rows
import NewtonI.Secant.Trace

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

lemma weak_not_tiny (h : R.G.w e ≤ R.F) : ¬ R.P.tiny e := by
  have hb := R.q.β_le
  rw [LocalTestParams.a_eq] at hb
  have he : R.F < R.N^(1/3-5*R.L.nu) :=
    Real.rpow_lt_rpow_of_exponent_lt R.G.N_one (by
      linarith [Local.Edges.nu_gap R.L,R.L.hlam_pos])
  exact fun ht => he.not_ge ((R.binary_start ht).trans h)

lemma zLog (e : Edge A.n) : (R.G.path e).Z ≤ R.logN :=
  mul_le_of_le_one_left R.log_pos.le R.P.a.one

lemma Wlog (e : Edge A.n) :
    (∫ t in R.P.J, (R.G.path e).W t) ≤ R.logN * R.G.w e :=
  (R.G.path e).full_paid.2.trans ((mul_le_mul_of_nonneg_left
    (R.G.extra e).mass_bounds.1 (R.G.path e).ZZ.le).trans
    (mul_le_mul_of_nonneg_right (R.zLog e) (R.G.ww e).le))

lemma ordinary_I (s : R.Stopped) (a : R.traceSize) (hij : i ≠ j) (hw : R.w i j ≤ R.F) :
    R.P.I i j ≤ R.IC * Real.sqrt (R.logN * R.w i j / R.N) := by
  rw [w,Mask.value _ hij] at hw ⊢
  rw [← R.P.in_order hij]
  let e := Edge.make hij
  have h := ((R.lemma_weight s a.1).measurable e (R.weak_not_tiny hw) R.P.J
    measurableSet_Icc Subset.rfl).1
  erw [← (R.G.path e).I_eq] at h
  change (R.G.path e).I ≤ R.IC * Real.sqrt (R.logN * R.G.w e / R.N)
  have hc := R.dist_pos
  have hn := R.nn
  apply le_of_sq_le_sq _ (mul_nonneg R.IC_nn (Real.sqrt_nonneg _))
  have := R.log_pos
  have := R.G.ww e
  rw [IC,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),← mul_div_assoc]
  exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (R.Wlog e)
    (by positivity)) hn.le)

lemma ordered_r (hij : i ≠ j) (t : ℝ) :
    (R.G.path (Edge.make hij)).r t = R.P.r i j t := by
  change R.P.r (Edge.make hij).l (Edge.make hij).r t = _
  rcases Edge.orientation hij with h|h
  · rw [h.1,h.2]
  · rw [h.1,h.2]
    exact norm_sub_rev _ _

lemma bulk_inverse (s : R.Stopped) (a : R.traceSize) (hij : i ≠ j) (ht : t ∈ R.P.J) :
    (R.P.r i j t)⁻¹ ≤ A.b^102 * Real.sqrt (R.N * R.logN * R.w i j) := by
  rw [← R.ordered_r hij,w,Mask.value _ hij,mul_assoc R.N]
  exact (R.polynomial_trace s a _ ht).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (R.zLog _) (R.G.ww _).le) R.nn.le)) (pow_pos A.bp _).le)

abbrev cube (i j : Fin A.n) (t : ℝ) := R.N⁻¹*(R.P.r i j t^3)⁻¹
lemma cube_budget (hij : i ≠ j) {J : Set ℝ} (hs : J ⊆ R.P.J) :
    (∫ t in J, R.cube i j t) ≤ R.logN * R.w i j := by
  let e := Edge.make hij
  let P := R.G.path e
  have eq : R.cube i j = P.D := by
    funext t
    simp only [cube,← R.ordered_r hij]
    rfl
  rw [eq,w,Mask.value _ hij]
  apply (setIntegral_mono_set P.cD.integrableOn_Icc
    (Eventually.of_forall (fun t => show 0 ≤ P.D t by
      exact mul_nonneg P.mm.le (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))))
    (Eventually.of_forall fun _ ht => hs ht)).trans
  exact (setIntegral_mono_on P.cD.integrableOn_Icc P.cW.integrableOn_Icc
    measurableSet_Icc (fun _ h => P.D_W h)).trans (R.Wlog e)


end
end NewtonI.Physical.Trial
