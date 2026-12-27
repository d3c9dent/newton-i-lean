import NewtonI.Repeat.Cases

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

lemma moment_int (e f : Edge A.n) (z : ℝ) :
    IntegrableOn (fun t => |t-z| * R.kernel S e f t) (R.commonSet S) volume :=
  ((continuousOn_id.sub (continuousOn_const (c:=z))).abs.mul
    (R.kernel_cont S e f (R.common_left S) (R.common_right S))).integrableOn_Icc

lemma moment_cont (e f : Edge A.n) : Continuous (R.moment S e f) := by
  let D := ∫ t in R.commonSet S, R.kernel S e f t
  have hd : 0 ≤ D := setIntegral_nonneg measurableSet_Icc (fun _ _ => R.kernel_nonneg S e f _)
  suffices LipschitzWith ⟨D,hd⟩ (R.moment S e f) from this.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [dist_eq_norm_sub,Real.dist_eq]
  change ‖(∫ t in R.commonSet S, |t-x| * R.kernel S e f t) -
    ∫ t in R.commonSet S, |t-y| * R.kernel S e f t‖ ≤ D * |x-y|
  rw [← integral_sub (R.moment_int S e f x) (R.moment_int S e f y)]
  apply (norm_integral_le_integral_norm _).trans
  unfold D
  rw [← integral_mul_const]
  apply setIntegral_mono_on ((R.moment_int S e f x).sub (R.moment_int S e f y)).norm
    ((R.kernel_int S e f (R.common_left S) (R.common_right S)).mul_const _) measurableSet_Icc
  intro t _
  rw [Pi.sub_apply,← sub_mul,norm_mul,Real.norm_of_nonneg (R.kernel_nonneg S e f t),Real.norm_eq_abs,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (R.kernel_nonneg S e f t)
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [sub_sub_sub_cancel_left,abs_sub_comm])

lemma project (x : ℝ) :
    ∃ y ∈ R.commonSet S, ∀ t ∈ R.commonSet S, |t-y| ≤ |t-x| := by
  have hz := R.common_zero S
  rcases le_total x 0 with hx|hx
  · refine ⟨0,⟨le_rfl,hz⟩,fun t ht => ?_⟩
    rw [sub_zero,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr (hx.trans ht.1))]
    linarith
  rcases le_total x (R.commonTime S) with he|he
  · exact ⟨x,⟨hx,he⟩,fun _ _ => le_rfl⟩
  refine ⟨R.commonTime S,⟨hz,le_rfl⟩,fun t ht => ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr ht.2),abs_of_nonpos (sub_nonpos.mpr (ht.2.trans he))]
  linarith

/-- The infimum used by the shared library is a true minimum, attained
in the common prefix even when its length is zero. -/
theorem minimum (e f : Edge A.n) :
    ∃ z ∈ R.commonSet S, R.moment S e f z = R.repetition S e f := by
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (R.common_zero S))
    (R.moment_cont S e f).continuousOn
  refine ⟨z,hz,le_antisymm ?_ (R.moment_le S e f z)⟩
  apply le_ciInf
  intro x
  obtain ⟨y,hy,h⟩ := R.project S x
  refine (hm hy).trans ?_
  exact setIntegral_mono_on (R.moment_int S e f y) (R.moment_int S e f x) measurableSet_Icc
    (fun t ht => mul_le_mul_of_nonneg_right (h t ht) (R.kernel_nonneg S e f t))

lemma rep_nn (e f : Edge A.n) : 0 ≤ R.repetition S e f := by
  obtain ⟨z,_,he⟩ := R.minimum S e f
  rw [← he]
  exact setIntegral_nonneg measurableSet_Icc (fun t _ =>
    mul_nonneg (abs_nonneg (t-z)) (R.kernel_nonneg S e f t))

end
end NewtonI.Physical.Trial
