import CoulombR3.Section2.RoughCutFubini
import CoulombR3.Section2.RoughCutUniform

/-! Turn the ordinary pin density assumption into a conditional
two-velocity reference measure. -/

open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace CoulombR3.Section2
open CoulombR3.Section1

private theorem rough_product_reorder {A B X Y : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace Y]
    (ma : Measure A) (mb : Measure B) (mx : Measure X) (my : Measure Y)
    [SFinite ma] [SFinite mb] [SFinite mx] [SFinite my] :
    MeasurePreserving (fun p : (A × X) × (B × Y) => ((p.1.2,p.2.2),(p.1.1,p.2.1)))
      ((ma.prod mx).prod (mb.prod my)) ((mx.prod my).prod (ma.prod mb)) := by
  have h₁ := measurePreserving_prodAssoc ma mx (mb.prod my)
  have h₂ := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc mx mb my)
  have h₃ : MeasurePreserving (Prod.map Prod.swap id)
      ((mx.prod mb).prod my) ((mb.prod mx).prod my) :=
    (Measure.measurePreserving_swap (μ := mx) (ν := mb)).prod (MeasurePreserving.id my)
  have h₄ := measurePreserving_prodAssoc mb mx my
  have h₅ := (MeasurePreserving.id ma).prod (h₄.comp (h₃.comp h₂))
  have h₆ := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc ma mb (mx.prod my))
  exact (Measure.measurePreserving_swap (μ := ma.prod mb) (ν := mx.prod my)).comp
    (h₆.comp (h₅.comp h₁))

abbrev RoughPinParameters := (ℝ × R3) × (ℝ × R3)

def roughCutCoordinates (p : RoughPin × RoughPin) : PhasePoint × RoughPinParameters :=
  ((p.1.2.2, p.2.2.2), ((p.1.1,p.1.2.1), (p.2.1,p.2.2.1)))

theorem roughCutCoordinates_measurable : Measurable roughCutCoordinates := by
  unfold roughCutCoordinates
  fun_prop

/-- In the reordered reference product, the position measures remain
arbitrary and are carried together with the two time coordinates. -/
theorem roughCutCoordinates_reference_times (τ₁ τ₂ : Measure ℝ) (v₁ v₂ : Measure R3) (m₁ m₂ : Measure R3)
    [SFinite τ₁] [SFinite τ₂] [SFinite v₁] [SFinite v₂] [SFinite m₁] [SFinite m₂] :
    MeasurePreserving roughCutCoordinates
      ((τ₁.prod (m₁.prod v₁)).prod (τ₂.prod (m₂.prod v₂)))
      ((v₁.prod v₂).prod ((τ₁.prod m₁).prod (τ₂.prod m₂))) := by
  have h₁ := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc τ₁ m₁ v₁)
  have h₂ := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc τ₂ m₂ v₂)
  exact (rough_product_reorder (τ₁.prod m₁) (τ₂.prod m₂) v₁ v₂).comp (h₁.prod h₂)

/-- In the reordered reference product, the position measures remain
arbitrary and are carried together with the two time coordinates. -/
theorem roughCutCoordinates_reference (v₁ v₂ : Measure R3) (m₁ m₂ : Measure R3)
    [SFinite v₁] [SFinite v₂] [SFinite m₁] [SFinite m₂] :
    MeasurePreserving roughCutCoordinates
      ((volume.prod (m₁.prod v₁)).prod (volume.prod (m₂.prod v₂)))
      ((v₁.prod v₂).prod (((volume : Measure ℝ).prod m₁).prod (volume.prod m₂))) :=
  roughCutCoordinates_reference_times volume volume v₁ v₂ m₁ m₂

/-- Pairing the two ordinary pins contributes exactly the product of
their density constants. This is a measure inequality on the joint
space, so it can be restricted to any retained measurable test. -/
theorem roughCutCoordinates_domination (ν₁ ν₂ : Measure RoughPin) (m₁ m₂ : Measure R3)
    [SFinite m₁] [SFinite m₂] {R A₁ A₂ : ℝ} (hR : 0 < R)
    (h₁ : ν₁ ≤ ENNReal.ofReal A₁ • (volume.prod (m₁.prod (roughPinVelocityLaw R))))
    (h₂ : ν₂ ≤ ENNReal.ofReal A₂ • (volume.prod (m₂.prod (roughPinVelocityLaw R)))) :
    Measure.map roughCutCoordinates (ν₁.prod ν₂) ≤
      ((ENNReal.ofReal A₁ * ENNReal.ofReal A₂) •
        ((roughPinVelocityLaw R).prod (roughPinVelocityLaw R))).prod
      (((volume : Measure ℝ).prod m₁).prod (volume.prod m₂)) := by
  letI : IsFiniteMeasure (roughPinVelocityLaw R) :=
    ⟨(roughPinVelocityLaw_total hR).trans_lt ENNReal.ofReal_lt_top⟩
  have h := Measure.map_mono (Measure.prod_mono h₁ h₂) roughCutCoordinates_measurable
  refine h.trans_eq ?_
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    Measure.map_smul _ roughCutCoordinates_measurable.aemeasurable,
    (roughCutCoordinates_reference (roughPinVelocityLaw R) (roughPinVelocityLaw R) m₁ m₂).map_eq,
    Measure.prod_smul_left]

theorem roughCut_velocity_domination {R A : ℝ} (hA : 0 ≤ A) :
    ENNReal.ofReal A • ((roughPinVelocityLaw R).prod (roughPinVelocityLaw R)) ≤
      (volume : Measure PhasePoint).withDensity
        (fun x => ENNReal.ofReal (A * ‖x.1‖⁻¹ * ‖x.2‖⁻¹)) := by
  let ρ (u : R3) := ENNReal.ofReal ‖u‖⁻¹
  have hm : Measurable ρ := by dsimp [ρ]; fun_prop
  have h : roughPinVelocityLaw R ≤ (volume : Measure R3).withDensity ρ := by
    rw [roughPinVelocityLaw, ← restrict_withDensity Metric.isClosed_closedBall.measurableSet]
    exact Measure.restrict_le_self
  letI : SFinite ((volume : Measure R3).withDensity ρ) :=
    sfinite_of_absolutelyContinuous (withDensity_absolutelyContinuous _ _)
  have hle : ENNReal.ofReal A • ((roughPinVelocityLaw R).prod (roughPinVelocityLaw R)) ≤
      ENNReal.ofReal A • (((volume : Measure R3).withDensity ρ).prod (volume.withDensity ρ)) :=
    Measure.le_iff'.mpr fun s => by
      simp only [Measure.smul_apply, smul_eq_mul]
      exact mul_le_mul' le_rfl (Measure.le_iff'.mp (Measure.prod_mono h h) s)
  refine hle.trans_eq ?_
  rw [prod_withDensity hm hm, ← withDensity_smul _ (by fun_prop), Measure.volume_eq_prod]
  congr 1
  ext x
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ A * ‖x.1‖⁻¹), ENNReal.ofReal_mul hA]
  simp only [ρ, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Apply the two-velocity change of variables directly to the original
two-pin product, leaving both times and both position laws in the target. -/
theorem rough_actual_good_pin_pair {B : RoughSpatialField} {a b : ℝ} (h0 : 0 ∈ Icc a b)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫)
    (ν₁ ν₂ : Measure RoughPin) (m₁ m₂ : Measure R3) [SFinite m₁] [SFinite m₂]
    {R A₁ A₂ δ : ℝ} (hR : 0 < R) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h₁ : ν₁ ≤ ENNReal.ofReal A₁ • (volume.prod (m₁.prod (roughPinVelocityLaw R))))
    (h₂ : ν₂ ≤ ENNReal.ofReal A₂ • (volume.prod (m₂.prod (roughPinVelocityLaw R))))
    (C : RoughPinParameters → RoughActualCut B a b) (t : RoughPinParameters → ℝ)
    (ht : ∀ y, t y ∈ Icc a b) {S : Set (PhasePoint × RoughPinParameters)} (hS : MeasurableSet S)
    (hF : Measurable (fun p : PhasePoint × RoughPinParameters => (C p.2).cut (ht p.2) p.1))
    (hvel : ∀ (w : PhasePoint) y, (w,y) ∈ S → δ ≤ ‖w.1‖ ∧ δ ≤ ‖w.2‖ ∧ ‖w.1‖ ≤ R)
    (hExp : ∀ (w : PhasePoint) y, (w,y) ∈ S → ∀ v,
      δ * ‖v‖ ≤ ‖fderiv ℝ (fun u => ((C y).parent u (t y)).1) w.1 v‖) :
    let G := Real.exp (max 1 B.lip * (b - a))
    let L := B.remainder * (b - a) * Real.exp (3 * max 1 B.lip * (b - a)) * (G ^ 2 + G)
    let F (p : PhasePoint × RoughPinParameters) := ((C p.2).cut (ht p.2) p.1, p.2)
    Measure.map (F ∘ roughCutCoordinates)
      ((ν₁.prod ν₂).restrict (roughCutCoordinates ⁻¹' S)) ≤
      (ENNReal.ofReal ((12 * R * (1 + L) + 1) ^ 3 * (A₁ * A₂) * (δ ^ 8)⁻¹) • volume).prod
        (((volume : Measure ℝ).prod m₁).prod (volume.prod m₂)) := by
  dsimp only
  let F (p : PhasePoint × RoughPinParameters) := ((C p.2).cut (ht p.2) p.1, p.2)
  have hFm : Measurable F := hF.prodMk measurable_snd
  let μv := ENNReal.ofReal (A₁ * A₂) • ((roughPinVelocityLaw R).prod (roughPinVelocityLaw R))
  let τ := ((volume : Measure ℝ).prod m₁).prod ((volume : Measure ℝ).prod m₂)
  letI : IsFiniteMeasure (roughPinVelocityLaw R) :=
    ⟨(roughPinVelocityLaw_total hR).trans_lt ENNReal.ofReal_lt_top⟩
  letI : SFinite μv := by dsimp [μv]; infer_instance
  letI : SFinite τ := by dsimp [τ]; infer_instance
  have hmap : Measure.map roughCutCoordinates (ν₁.prod ν₂) ≤ μv.prod τ := by
    simpa only [μv, τ, ENNReal.ofReal_mul hA₁] using
      roughCutCoordinates_domination ν₁ ν₂ m₁ m₂ hR h₁ h₂
  have hcomm : Measure.map roughCutCoordinates ((ν₁.prod ν₂).restrict (roughCutCoordinates ⁻¹' S)) =
      (Measure.map roughCutCoordinates (ν₁.prod ν₂)).restrict S := by
    ext E hE
    rw [Measure.map_apply roughCutCoordinates_measurable hE,
      Measure.restrict_apply (roughCutCoordinates_measurable hE), Measure.restrict_apply hE,
      Measure.map_apply roughCutCoordinates_measurable (hE.inter hS), preimage_inter]
  rw [← Measure.map_map hFm roughCutCoordinates_measurable, hcomm]
  exact (Measure.map_mono (Measure.restrict_mono le_rfl hmap) hFm).trans
    (rough_actual_good_cut_fiber h0 hSym μv τ C t ht hδ hδ1 (mul_nonneg hA₁ hA₂) hR.le
      (roughCut_velocity_domination (mul_nonneg hA₁ hA₂)) hS hF hvel hExp)

end CoulombR3.Section2
