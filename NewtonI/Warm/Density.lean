import CoulombR3.Section1.Probe

/-!
# Warm triaxial initial data

A single radial bump determines the spatial density and the conditional
velocity density. All quantities here are independent of the particle count.
-/
open Set Filter Function MeasureTheory Metric
open scoped Classical ContDiff ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Warm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

def bump (x : R3) := expNegInvGlue (1 - ‖x‖^2)
def φ (x : R3) := bump x / ∫ y, bump y

lemma bump_smooth : ContDiff ℝ ∞ bump :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

lemma bump_nonneg (x : R3) : 0 ≤ bump x := expNegInvGlue.nonneg _

lemma compact : HasCompactSupport bump := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) 1) ?_
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_contra! h
  exact hx (expNegInvGlue.zero_of_nonpos (by nlinarith))

lemma positive : 0 < ∫ y, bump y :=
  bump_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    compact bump_nonneg (x:=0) (expNegInvGlue.pos_of_pos (by simp)).ne'

lemma φ_smooth : ContDiff ℝ ∞ φ := bump_smooth.div_const _
lemma φ_nonneg (x : R3) : 0 ≤ φ x := div_nonneg (bump_nonneg x) positive.le
lemma φ_compact : HasCompactSupport φ := by
  refine compact.mono fun x h e => h ?_
  exact div_eq_zero_iff.mpr (Or.inl e)
lemma φ_mass : (∫ y, φ y) = 1 := by
  rw [show φ = fun y => bump y / (∫ z, bump z) from rfl,integral_div]
  exact div_self positive.ne'
lemma φ_pos {x : R3} (h : ‖x‖ < 1) : 0 < φ x :=
  div_pos (expNegInvGlue.pos_of_pos (by nlinarith [norm_nonneg x])) positive

def length : Fin 3 → ℝ := ![1,2,3]
def scale (a : Fin 3 → ℝ) : R3 →ₗ[ℝ] R3 :=
  Matrix.toEuclideanLin (Matrix.diagonal a)

def expand := scale length
def shrink := scale (fun i => (length i)⁻¹)
def flow (x : R3) : R3 := !₂[(x 1)^2, x 2, x 0 + x 1]

lemma flow_components (x : R3) :
    flow x 0 = (x 1)^2 ∧ flow x 1 = x 2 ∧ flow x 2 = x 0 + x 1 :=
  ⟨rfl,rfl,rfl⟩

lemma length_pos (i : Fin 3) : 0 < length i := by fin_cases i <;> norm_num [length]
lemma scale_apply (a : Fin 3 → ℝ) (x : R3) (i : Fin 3) :
    scale a x i = a i * x i := by
  unfold scale Matrix.toEuclideanLin
  rw [Matrix.toLpLin_apply]
  exact Matrix.mulVec_diagonal a x.ofLp i
lemma scale_det (a : Fin 3 → ℝ) : LinearMap.det (scale a) = ∏ i, a i := by
  rw [scale,Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin,Matrix.det_diagonal]
lemma shrink_expand (x : R3) : shrink (expand x) = x := by
  ext i
  rw [shrink,expand,scale_apply,scale_apply,inv_mul_cancel_left₀ (length_pos i).ne']
lemma expand_shrink (x : R3) : expand (shrink x) = x := by
  ext i
  rw [expand,shrink,scale_apply,scale_apply,mul_inv_cancel_left₀ (length_pos i).ne']
lemma shrink_det : LinearMap.det shrink = 1/6 := by
  rw [shrink,scale_det,Fin.prod_univ_three]
  norm_num [length]

lemma flow_smooth : ContDiff ℝ ∞ flow := by
  have c (i : Fin 3) : ContDiff ℝ ∞ (fun x : R3 => x i) :=
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff
  apply contDiff_euclidean.2
  intro i
  fin_cases i
  · exact (c 1).pow 2
  · exact c 2
  · exact (c 0).add (c 1)

def space (x : R3) := (1/6:ℝ) * φ (shrink x)
def velocity (x v : R3) := φ (v - flow x)
def datum (z : PhasePoint) := space z.1 * velocity z.1 z.2

lemma space_nonneg (x) : 0 ≤ space x := mul_nonneg (by norm_num) (φ_nonneg _)
lemma nonnegative (z) : 0 ≤ datum z := mul_nonneg (space_nonneg _) (φ_nonneg _)
lemma smooth : ContDiff ℝ ∞ datum := by
  have s : ContDiff ℝ ∞ (⇑shrink) := shrink.toContinuousLinearMap.contDiff
  exact (contDiff_const.mul (φ_smooth.comp (s.comp contDiff_fst))).mul
    (φ_smooth.comp (contDiff_snd.sub (flow_smooth.comp contDiff_fst)))

lemma compact_datum : HasCompactSupport datum := by
  let g : PhasePoint → PhasePoint := fun z => (expand z.1, z.2 + flow (expand z.1))
  have c : Continuous g := (expand.continuous_of_finiteDimensional.comp continuous_fst).prodMk
    (continuous_snd.add (flow_smooth.continuous.comp
      (expand.continuous_of_finiteDimensional.comp continuous_fst)))
  refine HasCompactSupport.of_support_subset_isCompact ((φ_compact.prod φ_compact).image c) ?_
  rintro ⟨x,v⟩ h
  change (1/6:ℝ) * φ (shrink x) * φ (v-flow x) ≠ 0 at h
  have a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).2
  have b := (mul_ne_zero_iff.mp h).2
  refine ⟨(shrink x,v-flow x), ⟨subset_tsupport _ a,subset_tsupport _ b⟩, ?_⟩
  simp [g,expand_shrink]

lemma average (g : R3 → ℝ) (c : Continuous g) :
    (∫ x, g x * space x) = ∫ y, g (expand y) * φ y := by
  let f : R3 → ℝ := fun y => g (expand y) * φ y
  have e : (fun x => g x * space x) = fun x => (1/6:ℝ) * f (shrink x) := by
    funext x
    unfold space f
    rw [expand_shrink]
    ring
  have m : Measurable f :=
    ((c.comp expand.continuous_of_finiteDimensional).mul φ_smooth.continuous).measurable
  rw [e,integral_const_mul,← integral_map
    shrink.continuous_of_finiteDimensional.measurable.aemeasurable m.aestronglyMeasurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar _
      (by rw [shrink_det]; norm_num : LinearMap.det shrink ≠ 0),
    integral_smul_measure,shrink_det]
  change (1/6:ℝ) * ((ENNReal.ofReal |((1/6:ℝ))⁻¹|).toReal • ∫ y, f y) = ∫ y, f y
  norm_num
  ring

lemma space_mass : (∫ x, space x) = 1 := by
  simpa only [one_mul,φ_mass] using average (fun _ => 1) continuous_const

lemma velocity_mass (x : R3) : (∫ v, velocity x v) = 1 :=
  (integral_sub_right_eq_self φ (flow x)).trans φ_mass

lemma spatial_marginal (x : R3) : (∫ v, datum (x,v)) = space x := by
  change (∫ v, space x * velocity x v) = _
  rw [integral_const_mul,velocity_mass,mul_one]

lemma mass : (∫ z, datum z) = 1 := by
  rw [Measure.volume_eq_prod,integral_prod _ (smooth.continuous.integrable_of_hasCompactSupport
    compact_datum)]
  simp_rw [spatial_marginal]
  exact space_mass

/-! The conditional velocity law and its position dependence. -/

/-- Explicit normalization of the radial profile. -/
theorem profile (u : R3) :
    φ u = if ‖u‖ < 1 then Real.exp (-1 / (1-‖u‖^2)) / (∫ y, bump y) else 0 := by
  have r := norm_nonneg u
  unfold φ bump
  split
  · rename_i h
    rw [expNegInvGlue,ite_eq_right (by nlinarith : ¬ (1:ℝ) - ‖u‖^2 ≤ 0),neg_div,one_div]
  · rw [expNegInvGlue.zero_of_nonpos (by nlinarith),zero_div]

theorem conditional (x : R3) (hx : 0 < ∫ v, datum (x,v)) :
    (fun v => datum (x,v) / ∫ w, datum (x,w)) = velocity x := by
  rw [spatial_marginal] at hx
  funext v
  rw [spatial_marginal]
  exact mul_div_cancel_left₀ _ hx.ne'

end
end NewtonI.Warm
