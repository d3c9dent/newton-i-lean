import CoulombR3.Section3.OrbitPhysical
open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal
namespace CoulombR3.Section3.Orbit
open Section1 Section2 Section2.Particles Diagonal
noncomputable section
set_option maxHeartbeats 1200000
variable {I : Type} [TopologicalSpace I] [CompactSpace I]
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]


variable {n : ℕ} {x y : State n} {a : ℝ}

open scoped ENNReal
variable {t : ℝ} {D : Set (State n)}

theorem run_meas (hn : 0 < (n:ℝ)) (ht : 0 ≤ t) : Measurable (fun x : State n => run x t) := by
  let U : Set (State n) := safe 0
  have u : MeasurableSet U := (open_safe 0).measurableSet
  have c : ContinuousOn (fun x : State n => run x t) U :=
    fun _ hx => (smooth_fixed ht hn hx ⟨ht,le_rfl⟩).1.continuousAt.continuousWithinAt
  have d : ContinuousOn (fun x : State n => run x t) Uᶜ := by
    apply continuousOn_id.congr
    intro z hz
    simp [run,show z ∉ safe 0 from hz]
  simpa using c.measurable_piecewise d u

theorem run_image (hn : 0 < (n:ℝ)) (ht : 0 ≤ t) (h : D ⊆ safe 0) (hd : MeasurableSet D) :
    MeasurableSet ((fun x => run x t) '' D) :=
  hd.image_of_continuousOn_injOn (fun _ hx =>
    (smooth_fixed ht hn (h hx) ⟨ht,le_rfl⟩).1.continuousAt.continuousWithinAt)
    ((run_inj hn ht).mono h)

theorem transport (hn : 0 < (n:ℝ)) (ht : 0 ≤ t) (h : D ⊆ safe 0) (hd : MeasurableSet D)
    (g : State n → ℝ≥0∞) :
    ∫⁻ y in (fun x => run x t) '' D, g y = ∫⁻ x in D, g (run x t) := by
  let hVol : (volume : Measure PhasePoint).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  let hState : (volume : Measure (State n)).IsAddHaarMeasure := by
    change (Measure.pi (fun _ : Fin n => (volume : Measure PhasePoint))).IsAddHaarMeasure
    exact Measure.pi.isAddHaarMeasure _
  have df (x : State n) (hx : x ∈ D) : HasFDerivWithinAt (fun z => run z t)
      (fderiv ℝ (fun z => run z t) x) D x :=
    ((smooth_fixed ht hn (h hx) ⟨ht,le_rfl⟩).2.differentiableAt.hasFDerivAt).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hd df ((run_inj hn ht).mono h)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hd] with z hz
  simp only [fixed_det hn (h hz) ht,abs_one,ENNReal.ofReal_one,one_mul]

theorem run_volume (hn : 0 < (n:ℝ)) (ht : 0 ≤ t) (h : D ⊆ safe 0) (hd : MeasurableSet D) :
    volume ((fun x => run x t) '' D) = volume D := by
  simpa using transport hn ht h hd (fun _ => 1)

end
end CoulombR3.Section3.Orbit
