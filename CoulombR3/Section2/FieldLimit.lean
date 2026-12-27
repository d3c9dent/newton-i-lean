import CoulombR3.Section2.FieldSymmetry
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 1200000

def scalarK : R3 →L[ℝ] ℝ →L[ℝ] R3 :=
  ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ R3 (ContinuousLinearMap.id ℝ ℝ)

theorem component_le {e : ℝ} (he : 0 < e) (x v : R3) (z : PhasePoint) :
    ‖component e x v z‖ ≤ ‖component 0 x v z‖ := by
  unfold component radial
  rw [add_zero,Real.sqrt_sq (norm_nonneg _),norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt (‖x-z.1‖^2+e)^3)⁻¹),
    Real.norm_of_nonneg (by positivity : 0 ≤ (‖x-z.1‖^3)⁻¹)]
  by_cases h : x-z.1 = 0
  · simp [h]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (Real.le_sqrt_of_sq_le (by linarith)) 3

theorem component_lim (x v : R3) (z : PhasePoint) :
    Tendsto (fun e => component e x v z) (𝓝[>] (0:ℝ)) (𝓝 (component 0 x v z)) := by
  by_cases h : x-z.1 = 0
  · simp [component,h]
  apply ContinuousAt.continuousWithinAt
  unfold component radial
  fun_prop (disch := simp; positivity)

variable {R C T : ℝ} {f : ℝ → PhasePoint → ℝ}
  {d : ℝ → PhasePoint → PhasePoint →L[ℝ] ℝ}
  (D : CompactJet R C T d) {t : ℝ} (ht : t ∈ Icc 0 T)

include D ht in
theorem component_integral (x u v : R3) :
    Tendsto (fun e => ∫ z, component e x v z * d t z (incX u)) (𝓝[>] (0:ℝ))
      (𝓝 ⟪v,convK (liftK scalarK) d t x u⟫) := by
  let g := fun z : PhasePoint => component 0 x v z * d t z (incX u)
  have hi := D.int (liftK scalarK) ht x
  have he : (fun z => ⟪v,term (liftK scalarK) d t x z u⟫) = g ∘ flipAt x := by
    funext z
    change ⟪v,d t (flipAt x z) (incX u) • coulombK z.1⟫ =
      radial 0 (‖x-(x-z.1)‖^2) * ⟪v,x-(x-z.1)⟫ * d t (flipAt x z) (incX u)
    simp [coulombK,real_inner_smul_right,radial,mul_comm]
  have hm : Continuous (fun z => d t z (incX u)) := (D.slice ht).clm_apply continuous_const
  have mg : AEStronglyMeasurable g volume := by
    unfold g component radial
    exact (Measurable.mul (by fun_prop) hm.measurable).aestronglyMeasurable
  have hg : Integrable g := ((flip_vol x).integrable_comp mg).mp
    (he ▸ (hi.apply_continuousLinearMap u).const_inner (𝕜 := ℝ) v)
  have eq : ⟪v,convK (liftK scalarK) d t x u⟫ = ∫ z, g z := by
    unfold convK
    rw [ContinuousLinearMap.integral_apply hi,← integral_inner (hi.apply_continuousLinearMap u),he]
    exact (flip_vol x).integral_comp (flipAt x).measurableEmbedding g
  rw [eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖g z‖) ?_ ?_ hg.norm
    (Eventually.of_forall fun z => (component_lim x v z).mul tendsto_const_nhds)
  · filter_upwards [self_mem_nhdsWithin] with e he'
    exact ((smooth_component he' x v).continuous.mul hm).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with e he'
    refine Eventually.of_forall fun z => ?_
    unfold g
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (component_le he' x v z) (norm_nonneg _)

include D ht in
theorem jacobian_sym (H : CompactJet R C T f)
    (hd : ∀ z, HasFDerivAt (f t) (d t z) z) (x u v : R3) :
    ⟪convK (liftK scalarK) d t x u,v⟫ = ⟪u,convK (liftK scalarK) d t x v⟫ := by
  have hf : ContDiff ℝ 1 (f t) := contDiff_one_iff_fderiv.mpr
    ⟨fun z => (hd z).differentiableAt,by
      rw [show fderiv ℝ (f t) = d t from funext fun z => (hd z).fderiv]
      exact D.slice ht⟩
  have hs : HasCompactSupport (f t) := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R) (fun z hz => mem_closedBall_zero_iff.mpr (H.supp t ht z hz))
  rw [real_inner_comm]
  apply tendsto_nhds_unique (component_integral D ht x u v)
  refine (component_integral D ht x v u).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [← show fderiv ℝ (f t) = d t from funext fun z => (hd z).fderiv,
    ibp_component he x v u hf hs,ibp_component he x u v hf hs]
  simp_rw [sym_component he x v u]
end
end CoulombR3.Section2.Background
