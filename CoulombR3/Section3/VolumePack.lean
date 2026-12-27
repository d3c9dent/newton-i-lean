import CoulombR3.Section3.VolumeSample
import CoulombR3.Section2.RoughPinVolume
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


variable {I : Type} [Fintype I]
abbrev Config (I : Type) := (I → RoughPin) × PhasePoint

def pack (t : I → ℝ) (z : Phases I × PhasePoint) : Config I :=
  (fun i => (t i,z.1 i),z.2)

def chargePins (d : I → RoughPin → ℝ≥0∞) (F : Config I → ℝ≥0∞) (y : Config I) :=
  (∏ i, d i (y.1 i))*F y

def integrate (μ : I → Measure RoughPin) (F : Config I → ℝ≥0∞) :=
  ∫⁻ y, F y ∂((Measure.pi μ).prod volume)

def pinLaw (d : I → RoughPin → ℝ≥0∞) (i : I) :=
  volume.withDensity (d i)

omit [Fintype I] in
lemma pack_measurable : Measurable (uncurry (pack (I:=I))) := by
  unfold uncurry pack
  fun_prop

lemma charged {d : I → RoughPin → ℝ≥0∞} (m : ∀ i, Measurable (d i))
    {F : Config I → ℝ≥0∞} (f : Measurable F) : Measurable (chargePins d F) :=
  ((measurable_tensor m).comp measurable_fst).mul f

theorem split_pins {F : Config I → ℝ≥0∞} (f : Measurable F) :
    (∫⁻ y, F y ∂((Measure.pi fun _ => volume).prod volume)) =
      ∫⁻ t, ∫⁻ z, F (pack t z) ∂(volume.prod volume) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ PhasePoint I
  have h : MeasurePreserving e.symm (volume.prod volume)
      (Measure.pi fun _ => volume) :=
    (measurePreserving_arrowProdEquivProdArrow ℝ PhasePoint I (fun _ => volume)
      (fun _ => volume)).symm e
  let g := fun x : I → RoughPin => ∫⁻ a, F (x,a)
  have m : Measurable g := f.lintegral_prod_right'
  have eq : (∫⁻ z, g z ∂(Measure.pi fun _ => volume)) = _ := (h.lintegral_comp m).symm
  rw [lintegral_prod F f.aemeasurable]
  apply eq.trans
  rw [lintegral_prod (fun z => g (e.symm z)) (m.comp e.symm.measurable).aemeasurable]
  apply lintegral_congr
  intro t
  have r : Measurable (pack t) := pack_measurable.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod (fun z => F (pack t z)) (f.comp r).aemeasurable]
  rfl

theorem separate {d : I → RoughPin → ℝ≥0∞} (m : ∀ i, Measurable (d i))
    (fin : ∀ i y, d i y ≠ ⊤) {F : Config I → ℝ≥0∞} (f : Measurable F) :
    integrate (pinLaw d) F =
    ∫⁻ t, ∫⁻ z, chargePins d F (pack t z) ∂(volume.prod volume) := by
  unfold integrate pinLaw
  rw [density_pi (fun _ => volume) d m fin,prod_withDensity_left (measurable_tensor m),
    lintegral_withDensity_eq_lintegral_mul (f:=fun z : Config I => ∏ i, d i (z.1 i)) _ ((measurable_tensor m).comp measurable_fst) f]
  exact split_pins (charged m f)

end
end CoulombR3.Section3.TreeVolume
