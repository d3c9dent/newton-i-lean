import CoulombR3.Section2.Kernels
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section

def shear (t : ℝ) (z : PhasePoint) : PhasePoint := (z.1 + t • z.2,z.2)
theorem shear_cont (t : ℝ) : Continuous (shear t) := by unfold shear; fun_prop

theorem shear_volume (t : ℝ) : MeasurePreserving (shear t) volume volume := by
  have h : MeasurePreserving (fun z : PhasePoint => (z.1,z.2+t • z.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure R3)).skew_product
      (g := fun v x => x + t • v) (by unfold uncurry; fun_prop)
      (Eventually.of_forall fun v => (measurePreserving_add_right volume (t • v)).map_eq)
  rw [Measure.volume_eq_prod R3 R3]
  exact (Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp
    (h.comp (Measure.measurePreserving_swap (μ := volume) (ν := volume)))

theorem shear_density (t : ℝ) (f : PhasePoint → ℝ) (hf : Measurable f) :
    Measure.map (shear t) (phaseDensity f) = phaseDensity (fun z => f (shear (-t) z)) := by
  ext E hE
  rw [Measure.map_apply (shear_cont t).measurable hE,phaseDensity,phaseDensity,
    withDensity_apply _ ((shear_cont t).measurable hE),withDensity_apply _ hE,
    ← lintegral_indicator ((shear_cont t).measurable hE),← lintegral_indicator hE]
  let F := E.indicator fun z => ENNReal.ofReal (f (shear (-t) z))
  have hm : Measurable F := (hf.comp (shear_cont (-t)).measurable).ennreal_ofReal.indicator hE
  have he : ∫⁻ x, F (shear t x) = ∫⁻ x, F x := by
    rw [← lintegral_map hm (shear_cont t).measurable,(shear_volume t).map_eq]
  refine Eq.trans ?_ he
  apply lintegral_congr
  intro z
  have hi : shear (-t) (shear t z) = z := by simp [shear,neg_smul]
  simp only [F,indicator,mem_preimage,hi] <;> rfl

variable (B : VlasovBackground)
def density (t : ℝ) (z : PhasePoint) := if t < 0 then B.f 0 (shear (-t) z) else B.f t z
theorem density_support {a t : ℝ} (ha : a ≤ B.T) (ht : t ∈ Icc (-a) B.T)
    (z : PhasePoint) (hz : density B t z ≠ 0) :
    ‖z.1‖ + ‖z.2‖ ≤ B.C0 + B.C0 + B.Emax := by
  unfold density at hz
  split at hz
  · rename_i h
    have hh := B.hf_support 0 ⟨le_rfl,B.hT.le⟩ _ hz
    change ‖z.1 + (-t) • z.2‖ + ‖z.2‖ ≤ B.C0 at hh
    have hv : ‖(-t) • z.2‖ ≤ ‖z.2‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (neg_pos.mpr h)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1,B.hT_le_one])
    have hx := norm_sub_le (z.1 + (-t) • z.2) ((-t) • z.2)
    rw [add_sub_cancel_right] at hx
    linarith [norm_nonneg (z.1 + (-t) • z.2),B.hEmax]
  · rename_i h
    linarith [B.hf_support t ⟨le_of_not_gt h,ht.2⟩ z hz,B.hC0,B.hEmax]
end
end CoulombR3.Section2.Background
