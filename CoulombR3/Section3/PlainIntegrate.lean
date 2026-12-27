import CoulombR3.Section3.PlainFixed
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Pins
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {a b : X → ℝ} {f : X → ℝ → ℝ}

open Section2.Particles Diagonal Orbit TreeVolume Repeat
variable {P : X → GroupSystem n} {B : ExtendedBackground} {U : Calibration}
  {p : LocalTestParams} {A d : ℝ} {t : X → ℝ} {j : Sym2 (Fin n)}

variable {e : (x : X) → LocalEdge (P x)}

lemma borel_section {W : Type} [MeasurableSpace W] {s : X → Set W}
    (h : MeasurableSet {z : X × W | z.2 ∈ s z.1}) (x : X) : MeasurableSet (s x) :=
  h.preimage (show Measurable (Prod.mk x : W → X × W) from measurable_const.prodMk measurable_id)

lemma borel_mass {W : Type} [MeasurableSpace W] (μ : Measure W) [SFinite μ]
    (s : X → Set W) (h : MeasurableSet {z : X × W | z.2 ∈ s z.1})
    (u : X → W → ℝ≥0∞) (m : Measurable (uncurry u)) :
    Measurable fun x => ∫⁻ y in s x, u x y ∂μ := by
  have e : (fun x => ∫⁻ y in s x, u x y ∂μ) =
      fun x => ∫⁻ y, {z : X × W | z.2 ∈ s z.1}.indicator (uncurry u) (x,y) ∂μ := by
    funext x
    rw [← lintegral_indicator (borel_section h x)]
    rfl
  rw [e]
  apply Measurable.lintegral_prod_right
  exact m.indicator h

lemma borel_measure {W : Type} [MeasurableSpace W] (μ : Measure W) [SFinite μ]
    (s : X → Set W) (h : MeasurableSet {z : X × W | z.2 ∈ s z.1}) :
    Measurable fun x => μ (s x) := by
  simpa only [setLIntegral_one] using
    (borel_mass μ s h (fun _ _ => 1) measurable_const)

lemma borel_pulse {w u : X → ℝ} {s : X → Set ℝ}
    (mw : Measurable w) (mu : Measurable u) (mt : Measurable t)
    (f : X → ℝ → ℝ)
    (mf : Measurable (fun z : X × ℝ => f z.1 (clampAt 0 (t z.1) z.2)))
    (ms : MeasurableSet {z : X × ℝ | z.2 ∈ s z.1}) :
    Measurable fun x => pulseTimeMeasure (t x) (w x) (u x) (f x) (s x) := by
  have lo : MeasurableSet {z : X × ℝ | z.2 ∈ s z.1 ∩ Icc (-(w z.1)) 0} := by
    change MeasurableSet ({z : X × ℝ | z.2 ∈ s z.1} ∩ ({z | -w z.1 ≤ z.2} ∩ {z | z.2 ≤ 0}))
    refine ms.inter ?_
    exact (measurableSet_le (mw.neg.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hi : MeasurableSet {z : X × ℝ | z.2 ∈ s z.1 ∩ Ioc 0 (t z.1)} := by
    change MeasurableSet ({z : X × ℝ | z.2 ∈ s z.1} ∩ ({z | 0 < z.2} ∩ {z | z.2 ≤ t z.1}))
    refine ms.inter ?_
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (mt.comp measurable_fst))
  have l := borel_measure volume (fun x => s x ∩ Icc (-w x) 0) lo
  have r := borel_mass volume (fun x => s x ∩ Ioc 0 (t x)) hi
    (fun x y => ENNReal.ofReal (f x (clampAt 0 (t x) y))) mf.ennreal_ofReal
  convert! ((mu.div mw).ennreal_ofReal.mul l |>.add r) using 1
  funext x
  rw [pulseTimeMeasure,add_apply,smul_apply,smul_eq_mul,
    Measure.restrict_apply (borel_section ms x),withDensity_apply _ (borel_section ms x),
    Measure.restrict_restrict (borel_section ms x)]
  congr 1
  apply setLIntegral_congr_fun ((borel_section ms x).inter measurableSet_Ioc)
  intro y h
  dsimp only
  rw [clamp_on (show y ∈ Icc 0 (t x) from ⟨h.2.1.le,h.2.2⟩)]

end
end CoulombR3.Section3.FirstEquality
