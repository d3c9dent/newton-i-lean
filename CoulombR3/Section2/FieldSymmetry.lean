import CoulombR3.Section2.FieldConvolution
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 1200000

def radial (e s : ℝ) := (Real.sqrt (s+e) ^ 3)⁻¹
def component (e : ℝ) (x v : R3) (z : PhasePoint) :=
  radial e (‖x-z.1‖^2) * ⟪v,x-z.1⟫

theorem smooth_component {e : ℝ} (he : 0 < e) (x v : R3) :
    ContDiff ℝ 1 (component e x v) := by
  unfold component radial
  have h : ContDiff ℝ 1 (fun z : PhasePoint => x-z.1) := by fun_prop
  exact (((((h.norm_sq ℝ).add contDiff_const).sqrt (by intro; positivity)).pow 3).inv (by intro; positivity)).mul
    (contDiff_const.inner ℝ h)

theorem sym_component {e : ℝ} (he : 0 < e) (x u v : R3) (z : PhasePoint) :
    fderiv ℝ (component e x v) z (incX u) = fderiv ℝ (component e x u) z (incX v) := by
  have ha : DifferentiableAt ℝ (radial e) (‖x-z.1‖^2) := by
    unfold radial
    fun_prop (disch := positivity)
  have hy := (ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt (x := z) |>.const_sub x
  have h (w : R3) := (ha.hasFDerivAt.comp z hy.norm_sq).mul
    ((innerSL ℝ w).hasFDerivAt.comp z hy)
  unfold component
  erw [(h v).fderiv,(h u).fderiv]
  simp [incX,real_inner_comm,two_smul,inner_sub_right,inner_sub_left]

  ring

theorem ibp_component {e : ℝ} (he : 0 < e) (x u v : R3) {f : PhasePoint → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    (∫ z, component e x v z * fderiv ℝ f z (incX u)) =
    -(∫ z, fderiv ℝ (component e x v) z (incX u) * f z) := by
  letI : (volume : Measure PhasePoint).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hg := smooth_component he x v
  have hdf := hf.continuous_fderiv (by decide)
  have hdg := hg.continuous_fderiv (by decide)
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((hdg.clm_apply continuous_const).mul hf.continuous).integrable_of_hasCompactSupport
      (hs.mul_left (f := fun z => fderiv ℝ (component e x v) z (incX u))))
    ((hg.continuous.mul (hdf.clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((hs.fderiv_apply ℝ (incX u)).mul_left (f := component e x v)))
    ((hg.continuous.mul hf.continuous).integrable_of_hasCompactSupport
      (hs.mul_left (f := component e x v)))
    (fun z _ => hg.differentiable (by decide) z) (fun z _ => hf.differentiable (by decide) z)
end
end CoulombR3.Section2.Background
