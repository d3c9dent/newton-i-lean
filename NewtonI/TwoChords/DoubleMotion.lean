-- Adapted from CoulombR3/Section3/DoubleMotion.lean for the Newton comparison dynamics.
import NewtonI.Lag.Theorem
import NewtonI.Spread.Flow
import CoulombR3.Section3.LagSphere
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}

open NewtonI.Lag
open CoulombR3.Section3.Lag (Circuit box content box_mem box_m ball_eq box_eq sphere)
variable (data : RoughFieldData B.Tbar B.T)

lemma two_time {t t' : ℝ}
    (ht : t ∈ Icc (-B.Tbar) B.T) (ht' : t' ∈ Icc (-B.Tbar) B.T) (hne : t ≠ t')
    {g : R3 × R3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z : PhasePoint, g ((move B data.field t z).1,(move B data.field t' z).1) ≤
      ENNReal.ofReal ((15 / 14 : ℝ)^3 * (|t - t'|^3)⁻¹) *
        ∫⁻ x : R3, ∫⁻ y : R3, g (x,y) := by
  let F := fun z : PhasePoint =>
    (data.field.flow ht (g:=fun _ => 0) integrableOn_zero).atPhase z t'
  have hd : 0 < |t'-t| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hc : 0 < (14/15:ℝ)*|t'-t| := by positivity
  have comp (z : PhasePoint) : F (move B data.field t z) = move B data.field t' z := by
    unfold F
    rw [move_at ht,data.field.flow_restart (B.zero) ht ht',←move_at ht']
  have hm : Measurable F := data.field.pulse_flow_measurable (g:=fun _ _ => 0) measurable_const
    (fun _ => integrableOn_zero) measurable_const measurable_const (fun _ => ht) (fun _ => ht')
    measurable_id
  have mg : Measurable (fun z => g (z.1,(F z).1)) :=
    hg.comp (measurable_fst.prodMk hm.fst)
  simp_rw [←comp]
  rw [(move_mp data t).lintegral_comp_emb (show MeasurableEmbedding (move B data.field t)
    from (move_mp data t).measurable.measurableEmbedding (move_inj ..)) (fun z => g (z.1,(F z).1))]
  rw [Measure.volume_eq_prod, lintegral_prod _ mg.aemeasurable,
    ←lintegral_const_mul _ hg.lintegral_prod_right']
  apply lintegral_mono
  intro x
  have eq : (15/14:ℝ)^3 * (|t-t'|^3)⁻¹ = (((14/15:ℝ)*|t'-t|)⁻¹)^3 := by
    rw [abs_sub_comm t t'];field_simp
  rw [eq]
  exact lintegral_comp_le_of_expanding hc
    (hm.fst.comp (measurable_const.prodMk measurable_id))
    (fun v w => data.short.single_leg ht ht' (g:=fun _ => 0) integrableOn_zero x v w)
    (hg.comp (measurable_const.prodMk measurable_id))

end
end NewtonI.TwoChords
