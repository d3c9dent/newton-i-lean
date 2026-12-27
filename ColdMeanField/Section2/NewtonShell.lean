import ColdMeanField.Section2.Defs

/-!
# Section 2: Three-Dimensional Newton Shell and Ball Potentials

Formalizes all 3D spherical and ball integral identities used throughout Section 2:
- Volume of the 3D ball: `vol(B_a) = (4/3) π a³`, and surface measure of the unit sphere: `4π`.
- Uniform shell probability measure `σ_a` on `∂B_a` (normalized `volume.toSphere`), its rotation
  invariance, and radial disintegration `∫_{B_a} f = ∫_0^a 4π b² (∫ f dσ_b) db`.
- Second moment of the uniform ball: `∫ |x|² dφ_a(x) = (3/5) a²`.
- Ball potential formula: `(g * φ_a)(x) = 3/(2a) - |x|²/(2a³)` for `|x| ≤ a`, and `|x|⁻¹` for `|x| ≥ a`.
- Newton's shell potential formula: `(g * σ_a)(x) = (max |x| a)⁻¹`.
- Double ball interaction: `∬ g(x - z) dφ_a(x) dφ_a(z) = 6 / (5a)`.
- L¹ potential difference: `∫_{B_r} (g(x) - (g * φ_r)(x)) dx = (2π / 5) r²`.
- Exact properties of the equilibrium excess `ζ_R(x) = V_R(x) + |x|²/(2R³) - 3/(2R)`.
-/

open scoped BigOperators NNReal ENNReal RealInnerProductSpace Pointwise
open MeasureTheory

namespace ColdMeanField

/-! ### Part 1: 3D Ball Volume, Unit Sphere Measure, and Radial Integration -/

/-- Exact Lebesgue volume of the open ball `B_a(x)` in `ℝ³`: `(4/3) π a³`. -/
lemma volume_ball_R3 (x : R3) {a : ℝ} (ha : 0 ≤ a) :
    volume (Metric.ball x a) = ENNReal.ofReal ((4 / 3 : ℝ) * Real.pi * a ^ 3) := by
  rw [EuclideanSpace.volume_ball (ι := Fin 3) x a]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hgamma : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num : (3 : ℝ) / 2 ≠ 0)]
    have h1 : (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq]
    ring
  have hconst : Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1) = (4 / 3 : ℝ) * Real.pi := by
    rw [hgamma]
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hcube : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
      calc Real.sqrt Real.pi ^ 3 = Real.sqrt Real.pi ^ 2 * Real.sqrt Real.pi := by ring
        _ = Real.pi * Real.sqrt Real.pi := by rw [hsq]
    rw [hcube]
    field_simp [hpi.ne']
  rw [hconst, ← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_mul (pow_nonneg ha 3)]
  congr 1
  ring

lemma volume_real_ball_R3 (x : R3) {a : ℝ} (ha : 0 ≤ a) :
    volume.real (Metric.ball x a) = (4 / 3 : ℝ) * Real.pi * a ^ 3 := by
  rw [Measure.real, volume_ball_R3 x ha, ENNReal.toReal_ofReal (by positivity)]

lemma volume_closedBall_R3 (x : R3) {a : ℝ} (ha : 0 ≤ a) :
    volume (Metric.closedBall x a) = ENNReal.ofReal ((4 / 3 : ℝ) * Real.pi * a ^ 3) := by
  rw [Measure.addHaar_closedBall_eq_addHaar_ball, volume_ball_R3 x ha]

/-- Total spherical surface measure of the unit sphere in `ℝ³` is `4π`. -/
lemma volume_toSphere_R3_univ :
    (volume : Measure R3).toSphere Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, volume_ball_R3 0 zero_le_one]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

lemma volume_toSphere_real_R3_univ :
    (volume : Measure R3).toSphere.real Set.univ = 4 * Real.pi := by
  rw [Measure.real, volume_toSphere_R3_univ, ENNReal.toReal_ofReal (by positivity)]

/-- `ballMeasure a` is a probability measure for `a > 0`. -/
lemma ballMeasure_isProbabilityMeasure {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (ballMeasure a) := by
  constructor
  unfold ballMeasure ballDensity
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hind : (fun x : R3 => ENNReal.ofReal
        (if ‖x‖ < a then ((4 / 3 : ℝ) * Real.pi * a ^ 3)⁻¹ else 0)) =
      (Metric.ball (0 : R3) a).indicator
        (fun _ => ENNReal.ofReal ((4 / 3 : ℝ) * Real.pi * a ^ 3)⁻¹) := by
    ext x
    by_cases hx : ‖x‖ < a
    · have hmem : x ∈ Metric.ball (0 : R3) a := by simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [hx, hmem]
    · have hmem : x ∉ Metric.ball (0 : R3) a := by simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [hx, hmem]
  rw [hind, lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_const]
  rw [volume_ball_R3 0 ha.le, ← ENNReal.ofReal_mul (by positivity)]
  have hpos : (4 / 3 : ℝ) * Real.pi * a ^ 3 ≠ 0 := by positivity
  rw [inv_mul_cancel₀ hpos, ENNReal.ofReal_one]

/-- Integration against `ballMeasure a` equals normalized Lebesgue integration over `B_a(0)`. -/
lemma integral_ballMeasure {a : ℝ} (ha : 0 < a) (f : R3 → ℝ) :
    ∫ x, f x ∂ballMeasure a = ((4 / 3 : ℝ) * Real.pi * a ^ 3)⁻¹ * ∫ x in Metric.ball (0 : R3) a, f x := by
  unfold ballMeasure ballDensity
  have hmeas : Measurable (fun x : R3 => ENNReal.ofReal
      (if ‖x‖ < a then ((4 / 3 : ℝ) * Real.pi * a ^ 3)⁻¹ else 0)) :=
    ENNReal.measurable_ofReal.comp (Measurable.ite (measurableSet_lt measurable_norm measurable_const)
      measurable_const measurable_const)
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hpt : (fun x : R3 =>
      (ENNReal.ofReal (if ‖x‖ < a then ((4 / 3 : ℝ) * Real.pi * a ^ 3)⁻¹ else 0)).toReal • f x) =
      (Metric.ball (0 : R3) a).indicator (fun x => ((4 / 3 : ℝ) * Real.pi * a ^ 3)⁻¹ * f x) := by
    ext x
    by_cases hx : ‖x‖ < a
    · have hmem : x ∈ Metric.ball (0 : R3) a := by simpa [Metric.mem_ball, dist_zero_right] using hx
      simp only [hx, ↓reduceIte, Set.indicator_of_mem hmem,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ ((4 / 3 : ℝ) * Real.pi * a ^ 3)⁻¹), smul_eq_mul]
    · have hmem : x ∉ Metric.ball (0 : R3) a := by simpa [Metric.mem_ball, dist_zero_right] using hx
      simp only [hx, ↓reduceIte, Set.indicator_of_notMem hmem, ENNReal.ofReal_zero,
        ENNReal.toReal_zero, zero_smul]
  rw [hpt, integral_indicator Metric.isOpen_ball.measurableSet, integral_const_mul]

/-- Radial integral formula on `B_a(0)` in `ℝ³`:
`∫_{B_a} f(‖x‖) dx = 4π ∫_0^a r² f(r) dr`. -/
lemma setIntegral_ball_fun_norm {a : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ) :
    ∫ x in Metric.ball (0 : R3) a, f ‖x‖ =
      4 * Real.pi * ∫ r in (0 : ℝ)..a, r ^ 2 * f r := by
  have hind : (fun x : R3 => (Metric.ball (0 : R3) a).indicator (fun x => f ‖x‖) x) =
      (fun x : R3 => (Set.Iio a).indicator f ‖x‖) := by
    ext x
    simp [Set.indicator, Metric.mem_ball, dist_zero_right]
  rw [← integral_indicator Metric.isOpen_ball.measurableSet, hind, integral_fun_norm_addHaar]
  rw [finrank_euclideanSpace_fin, volume_real_ball_R3 0 zero_le_one]
  have hcoef : (3 : ℕ) • (((4 / 3 : ℝ) * Real.pi * 1 ^ 3) •
      ∫ y in Set.Ioi (0 : ℝ), y ^ (3 - 1) • (Set.Iio a).indicator f y) =
      4 * Real.pi * ∫ y in Set.Ioi (0 : ℝ), y ^ 2 * (Set.Iio a).indicator f y := by
    simp only [nsmul_eq_mul, smul_eq_mul]
    ring_nf
  rw [hcoef]
  congr 1
  have hfun : (fun y : ℝ => y ^ 2 * (Set.Iio a).indicator f y) =
      (Set.Iio a).indicator (fun y => y ^ 2 * f y) := by
    ext y; by_cases hy : y < a <;> simp [hy]
  rw [hfun, setIntegral_indicator measurableSet_Iio,
    show Set.Ioi (0 : ℝ) ∩ Set.Iio a = Set.Ioo 0 a by rfl,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha]

/-- **Second moment of uniform ball `φ_a`** (Section 2, p. 4):
`∫ |x|² dφ_a(x) = (3/5) a²`. -/
theorem ballMeasure_second_moment {a : ℝ} (ha : 0 < a) :
    ∫ x, ‖x‖ ^ 2 ∂ballMeasure a = 3 * a ^ 2 / 5 := by
  rw [integral_ballMeasure ha, setIntegral_ball_fun_norm ha.le (fun r => r ^ 2)]
  have hint : ∫ r in (0 : ℝ)..a, r ^ 2 * r ^ 2 = a ^ 5 / 5 := by
    have : (fun r : ℝ => r ^ 2 * r ^ 2) = fun r => r ^ 4 := by ext r; ring
    rw [this, integral_pow]
    norm_num
  rw [hint]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [ha.ne', hpi]

/-- **L¹ difference between `g` and `g * φ_r`** (used in Lemma 2.5, eq. on p. 8):
`∫_{B_r} (g(x) - (g * φ_r)(x)) dx = (2π / 5) r²`. -/
theorem integral_ball_coulombG_sub_ballPotential {r : ℝ} (hr : 0 < r) :
    ∫ x in Metric.ball (0 : R3) r, (coulombG x - ballPotential r x) = (2 * Real.pi / 5) * r ^ 2 := by
  let gRad : ℝ → ℝ := fun s => s⁻¹ - (3 / (2 * r) - s ^ 2 / (2 * r ^ 3))
  have heq : Set.EqOn (fun x : R3 => coulombG x - ballPotential r x)
      (fun x : R3 => gRad ‖x‖) (Metric.ball (0 : R3) r) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    simp [coulombG, ballPotential, gRad, hx.le]
  rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet heq,
    setIntegral_ball_fun_norm hr.le gRad]
  have hcongr : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 r →
      s ^ 2 * gRad s = s - (3 / (2 * r)) * s ^ 2 + (1 / (2 * r ^ 3)) * s ^ 4 := by
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [Set.uIoc_of_le hr.le] at hs
    have hs_ne : s ≠ 0 := ne_of_gt hs.1
    dsimp only [gRad]
    field_simp [hs_ne, hr.ne']
    ring
  rw [intervalIntegral.integral_congr_ae hcongr]
  have hi1 : IntervalIntegrable (fun s : ℝ => s) volume 0 r := continuous_id.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s : ℝ => (3 / (2 * r)) * s ^ 2) volume 0 r :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun s : ℝ => (1 / (2 * r ^ 3)) * s ^ 4) volume 0 r :=
    (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h1 : ∫ s in (0 : ℝ)..r, s = r ^ 2 / 2 := by simp
  have h2 : ∫ s in (0 : ℝ)..r, s ^ 2 = r ^ 3 / 3 := by rw [integral_pow]; norm_num
  have h4 : ∫ s in (0 : ℝ)..r, s ^ 4 = r ^ 5 / 5 := by rw [integral_pow]; norm_num
  rw [h1, h2, h4]
  field_simp [hr.ne']
  ring

/-! ### Part 2: Uniform Shell Measure `σ_a` and Radial Disintegration -/

/-- Uniform probability measure `σ_a` on the sphere `∂B_a(0)` in `ℝ³`. -/
noncomputable def shellMeasure (a : ℝ) : Measure R3 :=
  Measure.map (fun u : Metric.sphere (0 : R3) 1 => a • u.val)
    ((ENNReal.ofReal (4 * Real.pi))⁻¹ • (volume : Measure R3).toSphere)

lemma measurable_smul_sphere (a : ℝ) :
    Measurable (fun u : Metric.sphere (0 : R3) 1 => a • u.val) :=
  ((continuous_const_smul a).comp continuous_subtypeVal).measurable

lemma shellMeasure_isProbabilityMeasure (a : ℝ) :
    IsProbabilityMeasure (shellMeasure a) := by
  constructor
  unfold shellMeasure
  rw [Measure.map_apply (measurable_smul_sphere a) MeasurableSet.univ, Set.preimage_univ,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, volume_toSphere_R3_univ]
  have hpos : (0 : ℝ) < 4 * Real.pi := by positivity
  rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]

lemma integral_shellMeasure (a : ℝ) {f : R3 → ℝ} (hf : AEStronglyMeasurable f (shellMeasure a)) :
    ∫ x, f x ∂shellMeasure a =
      (4 * Real.pi)⁻¹ * ∫ u : Metric.sphere (0 : R3) 1, f (a • u.val) ∂(volume : Measure R3).toSphere := by
  unfold shellMeasure
  rw [integral_map (measurable_smul_sphere a).aemeasurable hf, integral_smul_measure]
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- Every linear isometry equivalence `U : R3 ≃ₗᵢ[ℝ] R3` preserves `volume.toSphere`. -/
lemma toSphere_map_linearIsometryEquiv (U : R3 ≃ₗᵢ[ℝ] R3) :
    Measure.map (fun u : Metric.sphere (0 : R3) 1 =>
      (⟨U u, by simp⟩ : Metric.sphere (0 : R3) 1))
      (volume : Measure R3).toSphere = (volume : Measure R3).toSphere := by
  let U_sph : Metric.sphere (0 : R3) 1 ≃ₜ Metric.sphere (0 : R3) 1 :=
    { toFun := fun u => ⟨U u, by simp⟩
      invFun := fun u => ⟨U.symm u, by simp⟩
      left_inv := fun u => Subtype.ext (U.symm_apply_apply u)
      right_inv := fun u => Subtype.ext (U.apply_symm_apply u)
      continuous_toFun := (U.continuous.comp continuous_subtypeVal).subtype_mk (fun u => by simp)
      continuous_invFun := (U.symm.continuous.comp continuous_subtypeVal).subtype_mk (fun u => by simp) }
  ext s hs
  change (Measure.map U_sph (volume : Measure R3).toSphere) s = (volume : Measure R3).toSphere s
  rw [Measure.map_apply U_sph.continuous.measurable hs,
    Measure.toSphere_apply' _ (U_sph.continuous.measurable hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  have hvol : MeasurePreserving U volume volume := U.measurePreserving
  have hmeas_cone : MeasurableSet (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    have heq : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s) =
        (Subtype.val : ({(0 : R3)}ᶜ : Set R3) → R3) ''
          ((homeomorphUnitSphereProd R3) ⁻¹' (s ×ˢ Set.Iio ⟨1, Set.mem_Ioi.mpr one_pos⟩)) := by
      ext x
      simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage, Set.mem_prod, Set.mem_Iio,
        Set.mem_Ioo]
      constructor
      · rintro ⟨r, ⟨hr0, hr1⟩, y, ⟨u, hu, rfl⟩, rfl⟩
        have hne : r • u.val ≠ 0 := smul_ne_zero hr0.ne' (by
          intro h0; have := mem_sphere_zero_iff_norm.mp u.2; simp [h0] at this)
        refine ⟨⟨r • u.val, by simp [hne]⟩, ⟨?_, ?_⟩, rfl⟩
        · have hnorm : ‖r • u.val‖ = r := by
            simp [norm_smul, abs_of_pos hr0, mem_sphere_zero_iff_norm.mp u.2]
          have : (homeomorphUnitSphereProd R3 ⟨r • u.val, by simp [hne]⟩).1 = u := by
            apply Subtype.ext
            simp [homeomorphUnitSphereProd, hnorm, inv_smul_smul₀ hr0.ne']
          rw [this]; exact hu
        · simp [homeomorphUnitSphereProd, homeomorphSphereProd, Subtype.mk_lt_mk, norm_smul,
            abs_of_pos hr0, mem_sphere_zero_iff_norm.mp u.2, hr1]
      · rintro ⟨⟨x, hx⟩, ⟨h1, h2⟩, rfl⟩
        have hxne : x ≠ 0 := by simpa using hx
        have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
        have hlt1 : ‖x‖ < 1 := by
          simpa [homeomorphUnitSphereProd, homeomorphSphereProd, Subtype.mk_lt_mk] using h2
        refine ⟨‖x‖, ⟨hxpos, hlt1⟩, (homeomorphUnitSphereProd R3 ⟨x, hx⟩).1.val,
          ⟨(homeomorphUnitSphereProd R3 ⟨x, hx⟩).1, h1, rfl⟩, ?_⟩
        simp [homeomorphUnitSphereProd, homeomorphSphereProd, smul_inv_smul₀ hxpos.ne']
    rw [heq]
    have hpre : MeasurableSet
        ((homeomorphUnitSphereProd R3) ⁻¹' (s ×ˢ Set.Iio (⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set.Ioi (0 : ℝ)))) :=
      (homeomorphUnitSphereProd R3).continuous.measurable (hs.prod measurableSet_Iio)
    exact (MeasurableEmbedding.subtypeVal (measurableSet_singleton (0 : R3)).compl).measurableSet_image.mpr hpre
  rw [← hvol.measure_preimage hmeas_cone.nullMeasurableSet]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_smul, Set.mem_image]
  constructor
  · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨r, hr, U u.val, ⟨⟨U u.val, by simp⟩, hu, rfl⟩, ?_⟩
    simp [map_smul]
  · rintro ⟨r, hr, y, ⟨v, hv, rfl⟩, hx⟩
    refine ⟨r, hr, U.symm v.val, ⟨U_sph.symm v, ?_, rfl⟩, ?_⟩
    · simpa [U_sph] using hv
    · apply U.injective
      simpa [map_smul] using hx

/-- Rotation invariance of `shellMeasure a`. -/
lemma shellMeasure_map_linearIsometryEquiv (a : ℝ) (U : R3 ≃ₗᵢ[ℝ] R3) :
    Measure.map U (shellMeasure a) = shellMeasure a := by
  unfold shellMeasure
  have h2 : Measurable (fun u : Metric.sphere (0 : R3) 1 =>
      (⟨U u, by simp⟩ : Metric.sphere (0 : R3) 1)) :=
    ((U.continuous.comp continuous_subtypeVal).subtype_mk (fun u => by simp)).measurable
  rw [Measure.map_map U.continuous.measurable (measurable_smul_sphere a)]
  have hcomp : (⇑U ∘ fun u : Metric.sphere (0 : R3) 1 => a • u.val) =
      (fun u : Metric.sphere (0 : R3) 1 => a • u.val) ∘
      (fun u : Metric.sphere (0 : R3) 1 => (⟨U u, by simp⟩ : Metric.sphere (0 : R3) 1)) := by
    ext u; simp [map_smul]
  rw [hcomp, ← Measure.map_map (measurable_smul_sphere a) h2]
  congr 1
  ext s hs
  rw [Measure.map_apply h2 hs, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]
  congr 1
  rw [← Measure.map_apply h2 hs, toSphere_map_linearIsometryEquiv]

/-- Every `x : R3` can be rotated by a linear isometry equivalence onto `‖x‖ • e₂`. -/
lemma exists_linearIsometryEquiv_to_e2 (x : R3) :
    ∃ U : R3 ≃ₗᵢ[ℝ] R3, U x = ‖x‖ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  by_cases hx : x = 0
  · subst hx
    exact ⟨LinearIsometryEquiv.refl ℝ R3, by simp⟩
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : R3 := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
    have horth : Orthonormal ℝ ((↑) : ({u} : Set R3) → R3) := by
      rw [orthonormal_iff_ite]
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      simp only [Set.mem_singleton_iff] at ha hb
      subst ha hb
      simp [hu]
    obtain ⟨w, b₀, hw_sub, hb₀⟩ := horth.exists_orthonormalBasis_extension
    have hcard : Fintype.card w = 3 := by
      have hfin := Module.finrank_eq_card_basis b₀.toBasis
      rw [finrank_euclideanSpace_fin] at hfin
      exact hfin.symm
    let e : w ≃ Fin 3 := Fintype.equivFinOfCardEq hcard
    let b₁ : OrthonormalBasis (Fin 3) ℝ R3 := b₀.reindex e
    have hu_mem : u ∈ w := hw_sub (Set.mem_singleton u)
    let i₀ : Fin 3 := e ⟨u, hu_mem⟩
    have hb₁_i₀ : b₁ i₀ = u := by
      simp [b₁, i₀, hb₀]
    let b' : OrthonormalBasis (Fin 3) ℝ R3 := b₁.reindex (Equiv.swap i₀ 2)
    refine ⟨b'.repr, ?_⟩
    have hb'2 : b' 2 = u := by
      simp [b', OrthonormalBasis.reindex_apply, hb₁_i₀]
    have hx_eq : x = ‖x‖ • b' 2 := by
      rw [hb'2]
      simp [u, smul_inv_smul₀ hpos.ne']
    conv_lhs => rw [hx_eq]
    rw [map_smul, b'.repr_self]

lemma homeomorphUnitSphereProd_smul_eq (x : ({(0 : R3)}ᶜ : Set R3)) :
    (homeomorphUnitSphereProd R3 x).2.val • (homeomorphUnitSphereProd R3 x).1.val = x.val := by
  simp [homeomorphUnitSphereProd, smul_inv_smul₀ (norm_pos_iff.mpr x.2).ne']

/-- Radial disintegration of a ball integral into spherical shell integrals:
for any `a > 0` and measurable integrable `f` on `B_a(0)`,
`∫_{B_a} f(x) dx = ∫_0^a 4π r² (∫ f dσ_r) dr`. -/
lemma integral_ball_eq_shell_integral {a : ℝ} (ha : 0 < a) {f : R3 → ℝ}
    (hf_meas : Measurable f)
    (hf : IntegrableOn f (Metric.ball (0 : R3) a) volume) :
    ∫ x in Metric.ball (0 : R3) a, f x =
      ∫ r in (0 : ℝ)..a, (4 * Real.pi * r ^ 2) * ∫ y, f y ∂shellMeasure r := by
  let h := homeomorphUnitSphereProd R3
  have hmp := (volume : Measure R3).measurePreserving_homeomorphUnitSphereProd
  let g : R3 → ℝ := (Metric.ball (0 : R3) a).indicator f
  have hg_int : Integrable g volume := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hf
  have h1 : ∫ x in Metric.ball (0 : R3) a, f x =
      ∫ x : ({(0 : R3)}ᶜ : Set R3), g x.val ∂(volume.comap Subtype.val) := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      integral_subtype_comap (measurableSet_singleton (0 : R3)).compl g,
      restrict_compl_singleton]
  rw [h1]
  have h2 : ∫ x : ({(0 : R3)}ᶜ : Set R3), g x.val ∂(volume.comap Subtype.val) =
      ∫ p : Metric.sphere (0 : R3) 1 × Set.Ioi (0 : ℝ), g (p.2.val • p.1.val)
        ∂((volume : Measure R3).toSphere.prod (Measure.volumeIoiPow 2)) := by
    have hcomp : (fun x : ({(0 : R3)}ᶜ : Set R3) => g x.val) =
        fun x => (fun p : Metric.sphere (0 : R3) 1 × Set.Ioi (0 : ℝ) => g (p.2.val • p.1.val)) (h x) := by
      ext x
      exact congrArg g (homeomorphUnitSphereProd_smul_eq x).symm
    rw [hcomp]
    have hdim : Module.finrank ℝ R3 - 1 = 2 := by rw [finrank_euclideanSpace_fin]
    rw [← hdim]
    exact hmp.integral_comp h.measurableEmbedding
      (fun p : Metric.sphere (0 : R3) 1 × Set.Ioi (0 : ℝ) => g (p.2.val • p.1.val))
  rw [h2]
  have hg_prod_int : Integrable
      (fun p : Metric.sphere (0 : R3) 1 × Set.Ioi (0 : ℝ) => g (p.2.val • p.1.val))
      ((volume : Measure R3).toSphere.prod (Measure.volumeIoiPow 2)) := by
    have hdim : Module.finrank ℝ R3 - 1 = 2 := by rw [finrank_euclideanSpace_fin]
    rw [← hdim, ← hmp.integrable_comp_emb h.measurableEmbedding]
    have hcomp : ((fun p : Metric.sphere (0 : R3) 1 × Set.Ioi (0 : ℝ) => g (p.2.val • p.1.val)) ∘ h) =
        g ∘ Subtype.val := by
      ext x
      exact congrArg g (homeomorphUnitSphereProd_smul_eq x)
    rw [hcomp, ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : R3)).compl]
    exact hg_int.integrableOn
  rw [integral_prod_symm _ hg_prod_int]
  have hstep : ∀ r : Set.Ioi (0 : ℝ),
      ∫ u : Metric.sphere (0 : R3) 1, g (r.val • u.val) ∂(volume : Measure R3).toSphere =
        (Set.Iio a).indicator (fun t => (4 * Real.pi) * ∫ y, f y ∂shellMeasure t) r.val := by
    intro ⟨r, hr⟩
    by_cases hra : r < a
    · simp only [Set.indicator_of_mem (Set.mem_Iio.mpr hra)]
      have hball : ∀ u : Metric.sphere (0 : R3) 1, g (r • u.val) = f (r • u.val) := by
        intro u
        have hmem : r • u.val ∈ Metric.ball (0 : R3) a := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
            mem_sphere_zero_iff_norm.mp u.2, mul_one]
          exact hra
        exact Set.indicator_of_mem hmem f
      simp_rw [hball]
      rw [integral_shellMeasure r hf_meas.aestronglyMeasurable]
      have hpi : 4 * Real.pi ≠ 0 := by positivity
      field_simp [hpi]
    · simp only [Set.indicator_of_notMem (show r ∉ Set.Iio a from hra)]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u => ?_)
      have hnotmem : r • u.val ∉ Metric.ball (0 : R3) a := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
          mem_sphere_zero_iff_norm.mp u.2, mul_one]
        exact hra
      exact Set.indicator_of_notMem hnotmem f
  simp_rw [hstep, Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul ((measurable_subtypeVal.pow_const 2).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => Real.toNNReal (r ^ 2) • (Set.Iio a).indicator (fun t => (4 * Real.pi) * ∫ y, f y ∂shellMeasure t) r)]
  have hcongr : Set.EqOn
      (fun r : ℝ => Real.toNNReal (r ^ 2) • (Set.Iio a).indicator (fun t => (4 * Real.pi) * ∫ y, f y ∂shellMeasure t) r)
      ((Set.Iio a).indicator fun r : ℝ => (4 * Real.pi * r ^ 2) * ∫ y, f y ∂shellMeasure r)
      (Set.Ioi (0 : ℝ)) := by
    intro r _
    by_cases hra : r < a
    · simp only [Set.indicator_of_mem (Set.mem_Iio.mpr hra), NNReal.smul_def,
        Real.coe_toNNReal _ (sq_nonneg r), smul_eq_mul]
      ring
    · simp [Set.indicator_of_notMem (show r ∉ Set.Iio a from hra)]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_indicator measurableSet_Iio,
    show Set.Ioi (0 : ℝ) ∩ Set.Iio a = Set.Ioo 0 a by rfl,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha.le]

/-! ### Part 3: Cylindrical Computation of the 3D Ball Potential -/

/-- 1D cylindrical radial integral:
`∫_0^c ρ / √(ρ² + d²) dρ = √(c² + d²) - |d|` for `c ≥ 0`. -/
lemma integral_cyl_radial (d : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ ρ in (0 : ℝ)..c, ρ / Real.sqrt (ρ ^ 2 + d ^ 2) = Real.sqrt (c ^ 2 + d ^ 2) - |d| := by
  by_cases hd : d = 0
  · subst hd
    have hcongr : ∀ᵐ ρ ∂volume, ρ ∈ Set.uIoc 0 c → ρ / Real.sqrt (ρ ^ 2 + 0 ^ 2) = 1 := by
      refine Filter.Eventually.of_forall fun ρ hρ => ?_
      rw [Set.uIoc_of_le hc] at hρ
      simp [Real.sqrt_sq hρ.1.le, div_self hρ.1.ne']
    rw [intervalIntegral.integral_congr_ae hcongr]
    simp [Real.sqrt_sq hc]
  · have hpos : ∀ ρ : ℝ, 0 < ρ ^ 2 + d ^ 2 := fun ρ => by
      have : 0 < d ^ 2 := sq_pos_of_ne_zero hd
      linarith [sq_nonneg ρ]
    have hderiv : ∀ ρ ∈ Set.uIcc 0 c,
        HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + d ^ 2)) (ρ / Real.sqrt (ρ ^ 2 + d ^ 2)) ρ := by
      intro ρ _
      have hpoly : HasDerivAt (fun t : ℝ => t ^ 2 + d ^ 2) (2 * ρ) ρ := by
        simpa using (hasDerivAt_pow 2 ρ).fun_add (hasDerivAt_const ρ (d ^ 2))
      have hsqrt := hpoly.sqrt (ne_of_gt (hpos ρ))
      convert hsqrt using 1
      ring
    have hcont : Continuous (fun ρ : ℝ => ρ / Real.sqrt (ρ ^ 2 + d ^ 2)) :=
      continuous_id.div ((continuous_pow 2 |>.add continuous_const).sqrt)
        (fun ρ => ne_of_gt (Real.sqrt_pos.mpr (hpos ρ)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 c)]
    simp [Real.sqrt_sq_eq_abs]

/-- 2D disk integral via polar coordinates:
`∫_{x₁² + x₂² < c²} (x₁² + x₂² + d²)^{-1/2} dx₁ dx₂ = 2π (√(c² + d²) - |d|)` for `c ≥ 0`. -/
lemma integral_disk_inv_sqrt (d : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ p : ℝ × ℝ, (if p.1 ^ 2 + p.2 ^ 2 < c ^ 2 then (Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + d ^ 2))⁻¹ else 0) =
      2 * Real.pi * (Real.sqrt (c ^ 2 + d ^ 2) - |d|) := by
  rw [← integral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget]
  have hfun : Set.EqOn
      (fun p : ℝ × ℝ => p.1 •
        (if (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 < c ^ 2
         then (Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 + d ^ 2))⁻¹
         else 0))
      (fun p : ℝ × ℝ =>
        (if p.1 < c then p.1 / Real.sqrt (p.1 ^ 2 + d ^ 2) else 0) * (1 : ℝ))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    intro ⟨r, θ⟩ ⟨hr, _⟩
    have hrpos : 0 < r := hr
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      have hsc := Real.cos_sq_add_sin_sq θ
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 * 1 := by rw [hsc]
        _ = r ^ 2 := mul_one _
    have hlt_iff : r ^ 2 < c ^ 2 ↔ r < c :=
      sq_lt_sq₀ hrpos.le hc
    simp only [polarCoord_symm_apply, hsq, hlt_iff, smul_eq_mul, mul_one]
    split_ifs <;> ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hfun]
  rw [Measure.volume_eq_prod,
    setIntegral_prod_mul (f := fun r : ℝ => if r < c then r / Real.sqrt (r ^ 2 + d ^ 2) else 0)
      (g := fun _ : ℝ => (1 : ℝ))]
  have htheta : ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  rw [htheta, mul_comm]
  congr 1
  have hind : (fun r : ℝ => if r < c then r / Real.sqrt (r ^ 2 + d ^ 2) else 0) =
      (Set.Iio c).indicator (fun r => r / Real.sqrt (r ^ 2 + d ^ 2)) := by
    ext r; simp [Set.indicator]
  rw [hind, setIntegral_indicator measurableSet_Iio,
    show Set.Ioi (0 : ℝ) ∩ Set.Iio c = Set.Ioo 0 c by rfl,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hc]
  exact integral_cyl_radial d hc

/-- 1D axial integral of `√(a² - 2sz + s²)` over `[-a, a]` for `a > 0, s ≥ 0`. -/
lemma integral_axial_sqrt {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    ∫ z in (-a)..a, Real.sqrt (a ^ 2 - 2 * s * z + s ^ 2) =
      if s ≤ a then 2 * a ^ 2 + 2 / 3 * s ^ 2 else 2 * a * s + 2 * a ^ 3 / (3 * s) := by
  by_cases hs0 : s = 0
  · subst hs0
    simp only [ha.le, ↓reduceIte, mul_zero, zero_mul, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
      add_zero, intervalIntegral.integral_const, smul_eq_mul]
    rw [Real.sqrt_sq ha.le]
    ring
  · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    by_cases hsa : s = a
    · subst hsa
      simp only [le_refl, ↓reduceIte]
      have hcongr : Set.EqOn (fun z : ℝ => Real.sqrt (s ^ 2 - 2 * s * z + s ^ 2))
          (fun z : ℝ => Real.sqrt (2 * s) * (s - z) ^ (1 / 2 : ℝ)) (Set.uIcc (-s) s) := by
        intro z hz
        rw [Set.uIcc_of_le (by linarith)] at hz
        dsimp only
        have hfac : s ^ 2 - 2 * s * z + s ^ 2 = (2 * s) * (s - z) := by ring
        rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (s - z)]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
      have hsub : ∫ z in (-s)..s, (s - z) ^ (1 / 2 : ℝ) = ∫ u in (0 : ℝ)..(2 * s), u ^ (1 / 2 : ℝ) := by
        have h1 := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (1 / 2 : ℝ)) s (a := -s) (b := s)
        have h2 : s - (-s) = 2 * s := by ring
        rw [sub_self, h2] at h1
        exact h1
      rw [hsub, integral_rpow (Or.inl (by norm_num))]
      have h0 : (0 : ℝ) ^ ((1 / 2 : ℝ) + 1) = 0 := Real.zero_rpow (by norm_num)
      rw [h0, sub_zero]
      have h2s : Real.sqrt (2 * s) * ((2 * s) ^ ((1 / 2 : ℝ) + 1)) = (2 * s) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : 0 < 2 * s)]
        have : (1 / 2 : ℝ) + ((1 / 2 : ℝ) + 1) = ((2 : ℕ) : ℝ) := by norm_num
        rw [this, Real.rpow_natCast]
      calc Real.sqrt (2 * s) * ((2 * s) ^ ((1 / 2 : ℝ) + 1) / ((1 / 2 : ℝ) + 1))
          = (Real.sqrt (2 * s) * (2 * s) ^ ((1 / 2 : ℝ) + 1)) / (3 / 2 : ℝ) := by ring
        _ = (2 * s) ^ 2 / (3 / 2 : ℝ) := by rw [h2s]
        _ = 2 * s ^ 2 + 2 / 3 * s ^ 2 := by ring
    · have hpos : ∀ z ∈ Set.uIcc (-a) a, 0 < a ^ 2 - 2 * s * z + s ^ 2 := by
        intro z hz
        rw [Set.uIcc_of_le (by linarith)] at hz
        have hsq : 0 < (a - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hsa))
        have hlin : 0 ≤ 2 * s * (a - z) := mul_nonneg (by positivity) (by linarith [hz.2])
        linarith [show a ^ 2 - 2 * s * z + s ^ 2 = (a - s) ^ 2 + 2 * s * (a - z) by ring]
      let F : ℝ → ℝ := fun z => -(3 * s)⁻¹ * (a ^ 2 - 2 * s * z + s ^ 2) ^ (3 / 2 : ℝ)
      have hderiv : ∀ z ∈ Set.uIcc (-a) a,
          HasDerivAt F (Real.sqrt (a ^ 2 - 2 * s * z + s ^ 2)) z := by
        intro z hz
        have hlin : HasDerivAt (fun t : ℝ => a ^ 2 - 2 * s * t + s ^ 2) (-2 * s) z := by
          have h1 := ((hasDerivAt_const z (a ^ 2)).fun_sub ((hasDerivAt_id' z).const_mul (2 * s))).fun_add
            (hasDerivAt_const z (s ^ 2))
          convert h1 using 1; ring
        have hrpow := hlin.rpow_const (p := (3 / 2 : ℝ)) (Or.inl (ne_of_gt (hpos z hz)))
        have hmul := hrpow.const_mul (-(3 * s)⁻¹)
        convert hmul using 1
        rw [Real.sqrt_eq_rpow]
        have hexp : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
        rw [hexp]
        field_simp [hspos.ne']
      have hcont : ContinuousOn (fun z : ℝ => Real.sqrt (a ^ 2 - 2 * s * z + s ^ 2)) (Set.uIcc (-a) a) :=
        ((continuous_const.sub (continuous_const.mul continuous_id)).add continuous_const).sqrt.continuousOn
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      have hval_a : (a ^ 2 - 2 * s * a + s ^ 2) ^ (3 / 2 : ℝ) = |a - s| ^ 3 := by
        have hsq : a ^ 2 - 2 * s * a + s ^ 2 = |a - s| ^ 2 := by rw [sq_abs]; ring
        rw [hsq, ← Real.rpow_natCast |a - s| 2, ← Real.rpow_mul (abs_nonneg _)]
        have : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
        rw [this, Real.rpow_natCast]
      have hval_na : (a ^ 2 - 2 * s * (-a) + s ^ 2) ^ (3 / 2 : ℝ) = (a + s) ^ 3 := by
        have hsq : a ^ 2 - 2 * s * (-a) + s ^ 2 = (a + s) ^ 2 := by ring
        rw [hsq, ← Real.rpow_natCast (a + s) 2, ← Real.rpow_mul (by positivity)]
        have : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
        rw [this, Real.rpow_natCast]
      simp only [F, hval_a, hval_na]
      split_ifs with hle
      · rw [abs_of_nonneg (by linarith)]
        field_simp [hspos.ne']; ring
      · rw [abs_of_neg (by linarith)]
        field_simp [hspos.ne']; ring

/-- 1D axial integral of `|z - s|` over `[-a, a]` for `a > 0, s ≥ 0`. -/
lemma integral_axial_abs {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    ∫ z in (-a)..a, |z - s| = if s ≤ a then a ^ 2 + s ^ 2 else 2 * a * s := by
  have hint_abs : ∀ u v : ℝ, IntervalIntegrable (fun z : ℝ => |z - s|) volume u v :=
    fun u v => (continuous_id.sub continuous_const).abs.intervalIntegrable u v
  have hint_id : ∀ u v : ℝ, IntervalIntegrable (fun z : ℝ => z) volume u v :=
    fun u v => continuous_id.intervalIntegrable u v
  split_ifs with hle
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_abs (-a) s) (hint_abs s a)
    rw [← hsplit]
    have h1 : ∫ z in (-a)..s, |z - s| = ∫ z in (-a)..s, (s - z) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le (by linarith)] at hz
      rw [abs_of_nonpos (by linarith [hz.2])]; ring
    have h2 : ∫ z in s..a, |z - s| = ∫ z in s..a, (z - s) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hle] at hz
      rw [abs_of_nonneg (by linarith [hz.1])]
    rw [h1, h2]
    have hi1 : ∫ z in (-a)..s, (s - z) = (s + a) ^ 2 / 2 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hint_id (-a) s)]
      simp only [intervalIntegral.integral_const, smul_eq_mul, integral_id]
      ring
    have hi2 : ∫ z in s..a, (z - s) = (a - s) ^ 2 / 2 := by
      rw [intervalIntegral.integral_sub (hint_id s a) intervalIntegrable_const]
      simp only [intervalIntegral.integral_const, smul_eq_mul, integral_id]
      ring
    rw [hi1, hi2]; ring
  · have h1 : ∫ z in (-a)..a, |z - s| = ∫ z in (-a)..a, (s - z) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le (by linarith)] at hz
      rw [abs_of_nonpos (by linarith [hz.2])]; ring
    rw [h1, intervalIntegral.integral_sub intervalIntegrable_const (hint_id (-a) a)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, integral_id]
    ring

/-- Measurability of `coulombG` and its shifts. -/
lemma measurable_coulombG : Measurable coulombG :=
  measurable_norm.inv

lemma measurable_coulombG_sub (x : R3) : Measurable (fun y : R3 => coulombG (x - y)) :=
  measurable_coulombG.comp (measurable_const.sub measurable_id)

/-- `y ↦ coulombG (x - y)` is integrable on any ball `B_a(0)` in `ℝ³`. -/
lemma integrableOn_coulombG_ball (x : R3) {a : ℝ} (_ha : 0 < a) :
    IntegrableOn (fun y : R3 => coulombG (x - y)) (Metric.ball (0 : R3) a) volume := by
  have hsub : Metric.ball (0 : R3) a ⊆ Metric.ball x (a + ‖x‖) := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
      _ < a + ‖x‖ := by linarith
  refine IntegrableOn.mono_set ?_ hsub
  have hmp : MeasurePreserving (fun y : R3 => x - y) volume volume :=
    Measure.measurePreserving_sub_left volume x
  have hball : (fun y : R3 => x - y) ⁻¹' Metric.ball (0 : R3) (a + ‖x‖) = Metric.ball x (a + ‖x‖) := by
    ext y
    simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  rw [← hball]
  have hint0 : IntegrableOn (fun z : R3 => coulombG z) (Metric.ball (0 : R3) (a + ‖x‖)) volume := by
    change IntegrableOn (fun z : R3 => (fun r : ℝ => r⁻¹) ‖z‖) (Metric.ball (0 : R3) (a + ‖x‖)) volume
    rw [integrableOn_fun_norm_addHaar, finrank_euclideanSpace_fin]
    have hcongr : Set.EqOn (fun y : ℝ => y ^ (3 - 1) • y⁻¹) (fun y : ℝ => y) (Set.Ioo 0 (a + ‖x‖)) := by
      intro y hy
      simp only [Nat.reduceSub, smul_eq_mul]
      field_simp [ne_of_gt hy.1]
    rw [integrableOn_congr_fun hcongr measurableSet_Ioo]
    exact continuous_id.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hmp_res := hmp.restrict_preimage_emb (Homeomorph.subLeft x).measurableEmbedding
    (Metric.ball (0 : R3) (a + ‖x‖))
  exact (hmp_res.integrable_comp_emb (Homeomorph.subLeft x).measurableEmbedding).mpr hint0

/-- Measure-preserving cylindrical splitting `R3 ≃ᵐ ℝ × (ℝ × ℝ)` sending `y ↦ (y 2, (y 0, y 1))`. -/
noncomputable def cylEquiv : R3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow)))

lemma volume_preserving_cylEquiv : MeasurePreserving cylEquiv volume volume := by
  unfold cylEquiv
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin 3)).symm
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h3 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow)) volume volume :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  exact h3.comp (h2.comp h1)

lemma cylEquiv_apply (y : R3) : cylEquiv y = (y.ofLp 2, (y.ofLp 0, y.ofLp 1)) := by
  rfl

lemma cylEquiv_symm_coords (z : ℝ) (p : ℝ × ℝ) :
    (cylEquiv.symm (z, p)).ofLp 0 = p.1 ∧
    (cylEquiv.symm (z, p)).ofLp 1 = p.2 ∧
    (cylEquiv.symm (z, p)).ofLp 2 = z := by
  have h := cylEquiv.apply_symm_apply (z, p)
  rw [cylEquiv_apply] at h
  exact ⟨congrArg (fun q => q.2.1) h, congrArg (fun q => q.2.2) h, congrArg (fun q => q.1) h⟩

lemma cylEquiv_symm_norm_sq (z : ℝ) (p : ℝ × ℝ) :
    ‖cylEquiv.symm (z, p)‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  obtain ⟨h0, h1, h2⟩ := cylEquiv_symm_coords z p
  simp only [h0, h1, h2, Real.norm_eq_abs, sq_abs]

lemma cylEquiv_symm_sub_axis_norm (s z : ℝ) (p : ℝ × ℝ) :
    ‖s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) - cylEquiv.symm (z, p)‖ =
      Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + (z - s) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  obtain ⟨h0, h1, h2⟩ := cylEquiv_symm_coords z p
  have he0 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).ofLp 0 = 0 := by
    simp [EuclideanSpace.single]
  have he1 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).ofLp 1 = 0 := by
    simp [EuclideanSpace.single]
  have he2 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).ofLp 2 = 1 := by
    simp [EuclideanSpace.single]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h0, h1, h2, he0, he1, he2,
    Real.norm_eq_abs, sq_abs]
  congr 1
  ring

lemma norm_single_e2 : ‖EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = 1 := by
  rw [PiLp.norm_single]
  simp

/-- Exact 3D ball potential on the vertical axis `x = s • e₂` (`a > 0, s ≥ 0`). -/
lemma integral_ball_coulombG_axis {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    ∫ y in Metric.ball (0 : R3) a, coulombG (s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) - y) =
      ((4 / 3 : ℝ) * Real.pi * a ^ 3) * ballPotential a (s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  let e₂ : R3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let F : R3 → ℝ := (Metric.ball (0 : R3) a).indicator (fun y => coulombG (s • e₂ - y))
  have hF_int : Integrable F volume :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (integrableOn_coulombG_ball (s • e₂) ha)
  rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  change ∫ y, F y = _
  rw [← volume_preserving_cylEquiv.symm.integral_comp' (g := F)]
  have hprod_int : Integrable (fun q : ℝ × (ℝ × ℝ) => F (cylEquiv.symm q)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (volume_preserving_cylEquiv.symm.integrable_comp_emb cylEquiv.symm.measurableEmbedding).mpr hF_int
  rw [Measure.volume_eq_prod, integral_prod _ hprod_int]
  have hinner : ∀ z : ℝ,
      ∫ p : ℝ × ℝ, F (cylEquiv.symm (z, p)) =
        if |z| < a then 2 * Real.pi * (Real.sqrt (a ^ 2 - 2 * s * z + s ^ 2) - |z - s|) else 0 := by
    intro z
    by_cases hz : |z| < a
    · simp only [hz, ↓reduceIte]
      have hzsq : z ^ 2 < a ^ 2 := by
        rw [← sq_abs z]
        exact sq_lt_sq' (by linarith [abs_nonneg z]) hz
      have hc_nn : 0 ≤ Real.sqrt (a ^ 2 - z ^ 2) := Real.sqrt_nonneg _
      have hpt : (fun p : ℝ × ℝ => F (cylEquiv.symm (z, p))) =
          fun p : ℝ × ℝ =>
            if p.1 ^ 2 + p.2 ^ 2 < (Real.sqrt (a ^ 2 - z ^ 2)) ^ 2
            then (Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + (z - s) ^ 2))⁻¹ else 0 := by
        ext p
        rw [Real.sq_sqrt (by linarith)]
        have hmem : cylEquiv.symm (z, p) ∈ Metric.ball (0 : R3) a ↔ p.1 ^ 2 + p.2 ^ 2 < a ^ 2 - z ^ 2 := by
          rw [Metric.mem_ball, dist_zero_right]
          have hiff : ‖cylEquiv.symm (z, p)‖ < a ↔ ‖cylEquiv.symm (z, p)‖ ^ 2 < a ^ 2 :=
            (sq_lt_sq₀ (norm_nonneg _) ha.le).symm
          rw [hiff, cylEquiv_symm_norm_sq]
          constructor <;> intro h <;> linarith
        by_cases hp : p.1 ^ 2 + p.2 ^ 2 < a ^ 2 - z ^ 2
        · simp only [F, Set.indicator_of_mem (hmem.mpr hp), hp, ↓reduceIte, coulombG, e₂]
          rw [cylEquiv_symm_sub_axis_norm]
        · simp only [F, Set.indicator_of_notMem (mt hmem.mp hp), hp, ↓reduceIte]
      rw [hpt, integral_disk_inv_sqrt (z - s) hc_nn]
      rw [Real.sq_sqrt (by linarith)]
      congr 2
      ring_nf
    · simp only [hz, ↓reduceIte]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p => ?_)
      have hnotmem : cylEquiv.symm (z, p) ∉ Metric.ball (0 : R3) a := by
        rw [Metric.mem_ball, dist_zero_right]
        intro hlt
        have hsq : ‖cylEquiv.symm (z, p)‖ ^ 2 < a ^ 2 := (sq_lt_sq₀ (norm_nonneg _) ha.le).mpr hlt
        rw [cylEquiv_symm_norm_sq] at hsq
        have : z ^ 2 < a ^ 2 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
        have habs : |z| < a := by
          rw [← sq_abs z] at this
          exact (sq_lt_sq₀ (abs_nonneg z) ha.le).mp this
        exact hz habs
      exact Set.indicator_of_notMem hnotmem _
  simp_rw [hinner]
  have hind : (fun z : ℝ =>
        if |z| < a then 2 * Real.pi * (Real.sqrt (a ^ 2 - 2 * s * z + s ^ 2) - |z - s|) else 0) =
      (Set.Ioo (-a) a).indicator
        (fun z => 2 * Real.pi * (Real.sqrt (a ^ 2 - 2 * s * z + s ^ 2) - |z - s|)) := by
    ext z
    simp [Set.indicator, abs_lt]
  rw [hind, integral_indicator measurableSet_Ioo,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable (fun z : ℝ => Real.sqrt (a ^ 2 - 2 * s * z + s ^ 2)) volume (-a) a :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).add continuous_const).sqrt.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun z : ℝ => |z - s|) volume (-a) a :=
    (continuous_id.sub continuous_const).abs.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2, integral_axial_sqrt ha hs, integral_axial_abs ha hs]
  have hnorm_se : ‖s • e₂‖ = s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, norm_single_e2, mul_one]
  unfold ballPotential
  rw [hnorm_se]
  split_ifs with hle
  · field_simp [ha.ne']; ring
  · have hspos : 0 < s := lt_of_lt_of_le ha (le_of_not_ge hle)
    field_simp [hspos.ne']; ring

/-- **3D Ball Potential Formula** (Section 2, p. 4):
For every `a > 0` and `x : R3`,
`∫_{B_a} g(x - y) dy = (4/3) π a³ · ballPotential a x`. -/
theorem integral_ball_coulombG {a : ℝ} (ha : 0 < a) (x : R3) :
    ∫ y in Metric.ball (0 : R3) a, coulombG (x - y) =
      ((4 / 3 : ℝ) * Real.pi * a ^ 3) * ballPotential a x := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_to_e2 x
  have hmp : MeasurePreserving U.symm volume volume := U.symm.measurePreserving
  have h1 : ∫ y in Metric.ball (0 : R3) a, coulombG (x - y) =
      ∫ y in Metric.ball (0 : R3) a, coulombG (U x - y) := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_indicator Metric.isOpen_ball.measurableSet,
      ← hmp.integral_comp U.symm.toHomeomorph.measurableEmbedding
        ((Metric.ball (0 : R3) a).indicator (fun y => coulombG (x - y)))]
    congr 1
    ext y
    have hmem : U.symm y ∈ Metric.ball (0 : R3) a ↔ y ∈ Metric.ball (0 : R3) a := by
      simp [Metric.mem_ball, dist_zero_right]
    by_cases hy : y ∈ Metric.ball (0 : R3) a
    · simp only [Set.indicator_of_mem hy, Set.indicator_of_mem (hmem.mpr hy), coulombG]
      have hnorm : ‖x - U.symm y‖ = ‖U x - y‖ := by
        calc ‖x - U.symm y‖ = ‖U (x - U.symm y)‖ := (U.norm_map _).symm
          _ = ‖U x - y‖ := by simp [map_sub]
      rw [hnorm]
    · simp only [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hmem.mp hy)]
  rw [h1, hU, integral_ball_coulombG_axis ha (norm_nonneg x)]
  congr 1
  unfold ballPotential
  have hnorm_eq : ‖‖x‖ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), norm_single_e2, mul_one]
  rw [hnorm_eq]

/-- **3D Ball Potential against `ballMeasure a`** (Section 2, p. 4):
`∫ y, g(x - y) ∂φ_a(y) = ballPotential a x`. -/
theorem integral_ballMeasure_coulombG {a : ℝ} (ha : 0 < a) (x : R3) :
    ∫ y, coulombG (x - y) ∂ballMeasure a = ballPotential a x := by
  rw [integral_ballMeasure ha, integral_ball_coulombG ha x]
  have hpos : (4 / 3 : ℝ) * Real.pi * a ^ 3 ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

/-- **Double ball integral** (Section 2, p. 4):
`∬ g(x - z) dφ_a(x) dφ_a(z) = 6 / (5a)`. -/
theorem ballMeasure_double_coulombG {a : ℝ} (ha : 0 < a) :
    ∫ x, (∫ z, coulombG (x - z) ∂ballMeasure a) ∂ballMeasure a = 6 / (5 * a) := by
  simp_rw [integral_ballMeasure_coulombG ha]
  rw [integral_ballMeasure ha]
  have hcongr : Set.EqOn (ballPotential a) (fun x : R3 => 3 / (2 * a) - (2 * a ^ 3)⁻¹ * ‖x‖ ^ 2)
      (Metric.ball (0 : R3) a) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    simp only [ballPotential, hx.le, ↓reduceIte]
    ring
  rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hcongr]
  have hi1 : IntegrableOn (fun _ : R3 => 3 / (2 * a)) (Metric.ball (0 : R3) a) volume :=
    integrableOn_const (measure_ball_lt_top.ne)
  have hi2 : IntegrableOn (fun x : R3 => (2 * a ^ 3)⁻¹ * ‖x‖ ^ 2) (Metric.ball (0 : R3) a) volume :=
    ((continuous_const.mul (continuous_norm.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : R3) a)).mono_set Metric.ball_subset_closedBall
  rw [integral_sub hi1 hi2, integral_const_mul, setIntegral_const, smul_eq_mul,
    volume_real_ball_R3 0 ha.le]
  have hmom : ∫ x in Metric.ball (0 : R3) a, ‖x‖ ^ 2 = ((4 / 3 : ℝ) * Real.pi * a ^ 3) * (3 * a ^ 2 / 5) := by
    have h := ballMeasure_second_moment ha
    rw [integral_ballMeasure ha] at h
    have hpos : (4 / 3 : ℝ) * Real.pi * a ^ 3 ≠ 0 := by positivity
    calc ∫ x in Metric.ball (0 : R3) a, ‖x‖ ^ 2
        = ((4 / 3 : ℝ) * Real.pi * a ^ 3) * (((4 / 3 : ℝ) * Real.pi * a ^ 3)⁻¹ *
            ∫ x in Metric.ball (0 : R3) a, ‖x‖ ^ 2) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
      _ = ((4 / 3 : ℝ) * Real.pi * a ^ 3) * (3 * a ^ 2 / 5) := by rw [h]
  rw [hmom]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [ha.ne', hpi]
  ring

/-- **Newton's Shell Potential Formula** (off-shell case `a ≠ ‖x‖`, `a > 0`):
`∫ y, g(x - y) ∂σ_a(y) = (max ‖x‖ a)⁻¹`. -/
lemma integral_shellMeasure_coulombG_of_ne {a : ℝ} (ha : 0 < a) {x : R3} (hne : a ≠ ‖x‖) :
    ∫ y, coulombG (x - y) ∂shellMeasure a = (max ‖x‖ a)⁻¹ := by
  let S : ℝ → ℝ := fun b => ∫ y, coulombG (x - y) ∂shellMeasure b
  let F : ℝ → ℝ := fun r => ∫ y in Metric.ball (0 : R3) r, coulombG (x - y)
  have hF_eq : ∀ r : ℝ, 0 < r → F r = ∫ b in (0 : ℝ)..r, (4 * Real.pi * b ^ 2) * S b := by
    intro r hr
    exact integral_ball_eq_shell_integral hr (measurable_coulombG_sub x)
      (integrableOn_coulombG_ball x hr)
  have hS_rewrite : S = fun b =>
      (4 * Real.pi)⁻¹ * ∫ u : Metric.sphere (0 : R3) 1, coulombG (x - b • u.val)
        ∂(volume : Measure R3).toSphere := by
    ext b
    exact integral_shellMeasure b (measurable_coulombG_sub x).aestronglyMeasurable
  have hS_meas : StronglyMeasurable S := by
    rw [hS_rewrite]
    have hjoint : StronglyMeasurable
        (fun p : ℝ × Metric.sphere (0 : R3) 1 => coulombG (x - p.1 • p.2.val)) :=
      (measurable_coulombG.comp (measurable_const.sub
        (measurable_fst.smul (measurable_subtypeVal.comp measurable_snd)))).stronglyMeasurable
    exact stronglyMeasurable_const.mul hjoint.integral_prod_right
  have hS_cont : ContinuousAt S a := by
    have hgap : 0 < |a - ‖x‖| := abs_pos.mpr (sub_ne_zero.mpr hne)
    let δ : ℝ := min (|a - ‖x‖| / 2) (a / 2)
    have hδ : 0 < δ := lt_min (half_pos hgap) (half_pos ha)
    rw [hS_rewrite]
    refine continuousAt_const.mul ?_
    refine continuousAt_of_dominated (bound := fun _ : Metric.sphere (0 : R3) 1 => δ⁻¹) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun b =>
        (measurable_coulombG.comp (measurable_const.sub (measurable_smul_sphere b))).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds a hδ] with b hb
      refine Filter.Eventually.of_forall fun u => ?_
      rw [Metric.mem_ball, Real.dist_eq] at hb
      have hb_pos : 0 < b := by
        have h1 : |b - a| < a / 2 := lt_of_lt_of_le hb (min_le_right _ _)
        rw [abs_lt] at h1
        linarith
      have hdist_ge : δ ≤ ‖x - b • u.val‖ := by
        have hu : ‖b • u.val‖ = b := by
          simp [norm_smul, abs_of_pos hb_pos]
        have htri : |‖x‖ - b| ≤ ‖x - b • u.val‖ := by
          calc |‖x‖ - b| = |‖x‖ - ‖b • u.val‖| := by rw [hu]
            _ ≤ ‖x - b • u.val‖ := abs_norm_sub_norm_le x (b • u.val)
        have hba : δ ≤ |‖x‖ - b| := by
          have h1 : |b - a| < |a - ‖x‖| / 2 := lt_of_lt_of_le hb (min_le_left _ _)
          have h2 : |a - ‖x‖| - |a - b| ≤ |b - ‖x‖| := by
            have := abs_sub_abs_le_abs_sub (a - ‖x‖) (a - b)
            have hsub : (a - ‖x‖) - (a - b) = b - ‖x‖ := by ring
            rw [hsub] at this
            exact this
          rw [abs_sub_comm a b, abs_sub_comm b ‖x‖] at h2
          have hδ_le : δ ≤ |a - ‖x‖| / 2 := min_le_left _ _
          linarith
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (coulombG_nonneg _)]
      unfold coulombG
      exact inv_anti₀ hδ hdist_ge
    · exact integrable_const δ⁻¹
    · refine Filter.Eventually.of_forall fun u => ?_
      have hne_pt : x - a • u.val ≠ 0 := by
        intro h0
        have heq : x = a • u.val := sub_eq_zero.mp h0
        have : ‖x‖ = a := by
          rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mem_sphere_zero_iff_norm.mp u.2,
            mul_one]
        exact hne this.symm
      have hcont_line : ContinuousAt (fun b : ℝ => x - b • u.val) a :=
        (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt
      exact (hcont_line.norm).inv₀ (norm_ne_zero_iff.mpr hne_pt)
  have hcont_g : ContinuousAt (fun b : ℝ => (4 * Real.pi * b ^ 2) * S b) a :=
    (continuous_const.mul (continuous_pow 2)).continuousAt.mul hS_cont
  have hmeas_g : StronglyMeasurable (fun b : ℝ => (4 * Real.pi * b ^ 2) * S b) :=
    (continuous_const.mul (continuous_pow 2)).stronglyMeasurable.mul hS_meas
  have hint_g : IntervalIntegrable (fun b : ℝ => (4 * Real.pi * b ^ 2) * S b) volume 0 (a + 1) := by
    have hI : IntegrableOn (fun y : R3 => coulombG (x - y)) (Metric.ball (0 : R3) (a + 1)) volume :=
      integrableOn_coulombG_ball x (by positivity)
    have hmp := (volume : Measure R3).measurePreserving_homeomorphUnitSphereProd
    let g := (Metric.ball (0 : R3) (a + 1)).indicator (fun y : R3 => coulombG (x - y))
    have hg_int : Integrable g volume := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hI
    have hdim : Module.finrank ℝ R3 - 1 = 2 := by rw [finrank_euclideanSpace_fin]
    have hprod_int : Integrable
        (fun p : Metric.sphere (0 : R3) 1 × Set.Ioi (0 : ℝ) => g (p.2.val • p.1.val))
        ((volume : Measure R3).toSphere.prod (Measure.volumeIoiPow 2)) := by
      rw [← hdim, ← hmp.integrable_comp_emb (homeomorphUnitSphereProd R3).measurableEmbedding]
      have hcomp : ((fun p : Metric.sphere (0 : R3) 1 × Set.Ioi (0 : ℝ) => g (p.2.val • p.1.val)) ∘
            homeomorphUnitSphereProd R3) = g ∘ Subtype.val := by
        ext z
        exact congrArg g (homeomorphUnitSphereProd_smul_eq z)
      rw [hcomp, ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : R3)).compl]
      exact hg_int.integrableOn
    have hrad_int : Integrable
        (fun r : Set.Ioi (0 : ℝ) => ∫ u : Metric.sphere (0 : R3) 1, g (r.val • u.val)
          ∂(volume : Measure R3).toSphere) (Measure.volumeIoiPow 2) :=
      hprod_int.integral_prod_right
    have heq_rad : (fun r : Set.Ioi (0 : ℝ) =>
        ∫ u : Metric.sphere (0 : R3) 1, g (r.val • u.val) ∂(volume : Measure R3).toSphere) =
        fun r : Set.Ioi (0 : ℝ) =>
          (Set.Iio (a + 1)).indicator (fun b => (4 * Real.pi) * S b) r.val := by
      ext ⟨r, hr⟩
      by_cases hra : r < a + 1
      · simp only [Set.indicator_of_mem (Set.mem_Iio.mpr hra)]
        have hball : ∀ u : Metric.sphere (0 : R3) 1, g (r • u.val) = coulombG (x - r • u.val) := by
          intro u
          have hmem : r • u.val ∈ Metric.ball (0 : R3) (a + 1) := by
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
              mem_sphere_zero_iff_norm.mp u.2, mul_one]
            exact hra
          exact Set.indicator_of_mem hmem _
        simp_rw [hball]
        have hS := integral_shellMeasure r (measurable_coulombG_sub x).aestronglyMeasurable
        change _ = (4 * Real.pi) * ∫ y, coulombG (x - y) ∂shellMeasure r
        rw [hS]
        have hpi : 4 * Real.pi ≠ 0 := by positivity
        field_simp [hpi]
      · simp only [Set.indicator_of_notMem (show r ∉ Set.Iio (a + 1) from hra)]
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u => ?_)
        have hnotmem : r • u.val ∉ Metric.ball (0 : R3) (a + 1) := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
            mem_sphere_zero_iff_norm.mp u.2, mul_one]
          exact hra
        exact Set.indicator_of_notMem hnotmem _
    rw [heq_rad, Measure.volumeIoiPow,
      integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)] at hrad_int
    have hrad_comp : Integrable
        ((fun b : ℝ => (ENNReal.ofReal (b ^ 2)).toReal • (Set.Iio (a + 1)).indicator (fun t => (4 * Real.pi) * S t) b) ∘
          Subtype.val) (Measure.comap Subtype.val volume) := hrad_int
    rw [← integrableOn_iff_comap_subtypeVal measurableSet_Ioi] at hrad_comp
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
    refine (hrad_comp.mono_set (Set.Ioo_subset_Ioi_self)).congr_fun (fun b hb => ?_) measurableSet_Ioo
    simp only [Set.indicator_of_mem (Set.mem_Iio.mpr hb.2), ENNReal.toReal_ofReal (sq_nonneg b),
      smul_eq_mul]
    ring
  have hderiv1 : HasDerivAt (fun r => ∫ b in (0 : ℝ)..r, (4 * Real.pi * b ^ 2) * S b)
      ((4 * Real.pi * a ^ 2) * S a) a := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ hmeas_g.stronglyMeasurableAtFilter hcont_g
    exact hint_g.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨ha.le, by linarith⟩)))
  have hF_deriv : HasDerivAt (fun r => ∫ b in (0 : ℝ)..r, (4 * Real.pi * b ^ 2) * S b)
      ((4 * Real.pi * a ^ 2) * (max ‖x‖ a)⁻¹) a := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hxpos : 0 < ‖x‖ := lt_trans ha hlt
      have hev : (fun r => ∫ b in (0 : ℝ)..r, (4 * Real.pi * b ^ 2) * S b) =ᶠ[nhds a]
          (fun r => (4 / 3 : ℝ) * Real.pi * ‖x‖⁻¹ * r ^ 3) := by
        filter_upwards [Ioo_mem_nhds ha hlt] with r hr
        rw [← hF_eq r hr.1]
        dsimp only [F]
        rw [integral_ball_coulombG hr.1 x]
        unfold ballPotential
        have hnot : ¬ ‖x‖ ≤ r := not_le.mpr hr.2
        simp only [hnot, ↓reduceIte]
        ring
      have hd : HasDerivAt (fun r => (4 / 3 : ℝ) * Real.pi * ‖x‖⁻¹ * r ^ 3)
          ((4 * Real.pi * a ^ 2) * (max ‖x‖ a)⁻¹) a := by
        have h1 := (hasDerivAt_pow 3 a).const_mul ((4 / 3 : ℝ) * Real.pi * ‖x‖⁻¹)
        convert h1 using 1
        rw [max_eq_left hlt.le]
        ring
      exact hd.congr_of_eventuallyEq hev
    · have hev : (fun r => ∫ b in (0 : ℝ)..r, (4 * Real.pi * b ^ 2) * S b) =ᶠ[nhds a]
          (fun r => 2 * Real.pi * r ^ 2 - (2 / 3 : ℝ) * Real.pi * ‖x‖ ^ 2) := by
        filter_upwards [Ioi_mem_nhds hgt] with r hr
        have hr_gt : ‖x‖ < r := Set.mem_Ioi.mp hr
        have hrpos : 0 < r := lt_of_le_of_lt (norm_nonneg x) hr_gt
        rw [← hF_eq r hrpos]
        dsimp only [F]
        rw [integral_ball_coulombG hrpos x]
        unfold ballPotential
        simp only [hr_gt.le, ↓reduceIte]
        field_simp [hrpos.ne']
        ring
      have hd : HasDerivAt (fun r => 2 * Real.pi * r ^ 2 - (2 / 3 : ℝ) * Real.pi * ‖x‖ ^ 2)
          ((4 * Real.pi * a ^ 2) * (max ‖x‖ a)⁻¹) a := by
        have h1 := ((hasDerivAt_pow 2 a).const_mul (2 * Real.pi)).fun_sub
          (hasDerivAt_const a ((2 / 3 : ℝ) * Real.pi * ‖x‖ ^ 2))
        convert h1 using 1
        rw [max_eq_right hgt.le]
        field_simp [ha.ne']
        ring
      exact hd.congr_of_eventuallyEq hev
  have heq := hderiv1.unique hF_deriv
  have hcoef : 4 * Real.pi * a ^ 2 ≠ 0 := by positivity
  exact mul_left_cancel₀ hcoef heq

/-- A singleton on the unit sphere in `ℝ³` has zero `volume.toSphere` measure. -/
lemma toSphere_singleton_zero (u : Metric.sphere (0 : R3) 1) :
    (volume : Measure R3).toSphere {u} = 0 := by
  rw [Measure.toSphere_apply' _ (measurableSet_singleton u)]
  have hsub : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' ({u} : Set (Metric.sphere (0 : R3) 1))) ⊆
      (Submodule.span ℝ {u.val} : Set R3) := by
    rintro x ⟨r, _, y, hy, rfl⟩
    simp only [Set.mem_image, Set.mem_singleton_iff] at hy
    obtain ⟨_, rfl, rfl⟩ := hy
    exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton _))
  have hne_top : Submodule.span ℝ {u.val} ≠ ⊤ := by
    intro htop
    have hdim := congrArg (fun V : Submodule ℝ R3 => Module.finrank ℝ V) htop
    rw [finrank_top, finrank_euclideanSpace_fin] at hdim
    have hle : Module.finrank ℝ (Submodule.span ℝ ({u.val} : Set R3)) ≤ 1 := by
      simpa using finrank_span_le_card ({u.val} : Set R3)
    omega
  have hzero : volume (Submodule.span ℝ {u.val} : Set R3) = 0 :=
    Measure.addHaar_submodule volume _ hne_top
  have hle0 : volume (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' ({u} : Set (Metric.sphere (0 : R3) 1)))) ≤ 0 :=
    (measure_mono hsub).trans (le_of_eq hzero)
  rw [nonpos_iff_eq_zero.mp hle0, mul_zero]

private lemma shell_coulombG_mono_approx {a : ℝ} (ha : 0 < a) {x : R3} (hx_norm : ‖x‖ = a)
    (u : Metric.sphere (0 : R3) 1) {l₁ l₂ : ℝ} (hl₁ : 1 < l₁) (hl₂ : 1 < l₂) (hle : l₂ ≤ l₁) :
    Real.sqrt l₁ * coulombG (x - (l₁ * a) • u.val) ≤
      Real.sqrt l₂ * coulombG (x - (l₂ * a) • u.val) := by
  have hkey : ∀ (l : ℝ), 0 < l →
      ‖x - (l * a) • u.val‖ ^ 2 = l * (a ^ 2 * (l + l⁻¹ - 2) + ‖x - a • u.val‖ ^ 2) := by
    intro l hl
    have hu : ‖u.val‖ = 1 := by simp
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_right, inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos hl ha), abs_of_pos ha, hu, mul_one,
      mul_one, hx_norm]
    field_simp [hl.ne']
    ring
  have hpos : ∀ (l : ℝ), 1 < l → 0 < ‖x - (l * a) • u.val‖ := by
    intro l hl
    have htri : |‖x‖ - ‖(l * a) • u.val‖| ≤ ‖x - (l * a) • u.val‖ := abs_norm_sub_norm_le _ _
    have hu : ‖u.val‖ = 1 := by simp
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (by linarith) ha), hu, mul_one, hx_norm] at htri
    have hdiff : 0 < l * a - a := by nlinarith
    have habs : l * a - a = |a - l * a| := by rw [abs_of_neg (by linarith)]; ring
    linarith
  have hpos1 := hpos l₁ hl₁
  have hpos2 := hpos l₂ hl₂
  have hsum_le : l₂ + l₂⁻¹ ≤ l₁ + l₁⁻¹ := by
    have hdiff : (l₁ + l₁⁻¹) - (l₂ + l₂⁻¹) = (l₁ - l₂) * (l₁ * l₂ - 1) / (l₁ * l₂) := by
      field_simp [(by linarith : l₁ ≠ 0), (by linarith : l₂ ≠ 0)]; ring
    have hnum_nn : 0 ≤ (l₁ - l₂) * (l₁ * l₂ - 1) := mul_nonneg (by linarith) (by nlinarith)
    have hden_pos : 0 < l₁ * l₂ := by positivity
    linarith [div_nonneg hnum_nn hden_pos.le]
  have hsq_le : l₁ * ‖x - (l₂ * a) • u.val‖ ^ 2 ≤ l₂ * ‖x - (l₁ * a) • u.val‖ ^ 2 := by
    rw [hkey l₁ (by linarith), hkey l₂ (by linarith)]
    have hdiff : l₂ * (l₁ * (a ^ 2 * (l₁ + l₁⁻¹ - 2) + ‖x - a • u.val‖ ^ 2)) -
        l₁ * (l₂ * (a ^ 2 * (l₂ + l₂⁻¹ - 2) + ‖x - a • u.val‖ ^ 2)) =
        (l₁ * l₂) * a ^ 2 * ((l₁ + l₁⁻¹) - (l₂ + l₂⁻¹)) := by ring
    have hnn : 0 ≤ (l₁ * l₂) * a ^ 2 * ((l₁ + l₁⁻¹) - (l₂ + l₂⁻¹)) := by
      have : 0 ≤ (l₁ + l₁⁻¹) - (l₂ + l₂⁻¹) := sub_nonneg.mpr hsum_le
      have : 0 < l₁ * l₂ := mul_pos (by linarith) (by linarith)
      positivity
    linarith
  have hdiv : Real.sqrt l₁ / ‖x - (l₁ * a) • u.val‖ ≤ Real.sqrt l₂ / ‖x - (l₂ * a) • u.val‖ := by
    have hl_nn : 0 ≤ Real.sqrt l₁ / ‖x - (l₁ * a) • u.val‖ := by positivity
    have hr_nn : 0 ≤ Real.sqrt l₂ / ‖x - (l₂ * a) • u.val‖ := by positivity
    refine (sq_le_sq₀ hl_nn hr_nn).mp ?_
    rw [div_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
      div_le_div_iff₀ (sq_pos_of_pos hpos1) (sq_pos_of_pos hpos2)]
    linarith
  simpa [coulombG, div_eq_mul_inv] using hdiv

private lemma integral_shellMeasure_coulombG_of_eq {a : ℝ} (ha : 0 < a) {x : R3} (hx_norm : ‖x‖ = a) :
    ∫ y, coulombG (x - y) ∂shellMeasure a = a⁻¹ := by
  let u₀ : Metric.sphere (0 : R3) 1 :=
    ⟨a⁻¹ • x, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos ha, hx_norm, inv_mul_cancel₀ ha.ne']⟩
  let lam : ℕ → ℝ := fun n => 1 + ((n : ℝ) + 1)⁻¹
  have hlam_gt : ∀ n : ℕ, 1 < lam n := fun n => by
    dsimp [lam]; linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
  have hlam_anti : Antitone lam := fun m n hmn => by
    dsimp [lam]
    have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    linarith [inv_anti₀ h1 h2]
  let fn : ℕ → Metric.sphere (0 : R3) 1 → ℝ≥0∞ := fun n u =>
    ENNReal.ofReal (Real.sqrt (lam n) * coulombG (x - (lam n * a) • u.val))
  let fLim : Metric.sphere (0 : R3) 1 → ℝ≥0∞ := fun u =>
    ENNReal.ofReal (coulombG (x - a • u.val))
  have hfn_meas : ∀ n : ℕ, Measurable (fn n) := fun n =>
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (measurable_coulombG.comp (measurable_const.sub (measurable_smul_sphere (lam n * a)))))
  have hfn_mono : ∀ u : Metric.sphere (0 : R3) 1, Monotone (fun n => fn n u) := fun u m n hmn =>
    ENNReal.ofReal_le_ofReal (shell_coulombG_mono_approx ha hx_norm u (hlam_gt m) (hlam_gt n) (hlam_anti hmn))
  have htend_lam : Filter.Tendsto lam Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => by simp [one_div]
    simpa using tendsto_const_nhds.add hinv
  have htend_sqrt : Filter.Tendsto (fun n => Real.sqrt (lam n)) Filter.atTop (nhds 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp htend_lam
    rw [Real.sqrt_one] at h
    exact h
  have hsup_ae : ∀ᵐ u ∂(volume : Measure R3).toSphere, (⨆ n, fn n u) = fLim u := by
    have hne_ae : ∀ᵐ u ∂(volume : Measure R3).toSphere, u ≠ u₀ := by
      rw [ae_iff]
      have : {u : Metric.sphere (0 : R3) 1 | ¬ u ≠ u₀} = {u₀} := by ext u; simp
      rw [this]
      exact toSphere_singleton_zero u₀
    filter_upwards [hne_ae] with u hu
    have hne_pt : x - a • u.val ≠ 0 := by
      intro h0
      apply hu
      apply Subtype.ext
      have : a • u.val = x := (sub_eq_zero.mp h0).symm
      calc u.val = a⁻¹ • (a • u.val) := (inv_smul_smul₀ ha.ne' _).symm
        _ = a⁻¹ • x := by rw [this]
    have htend_real : Filter.Tendsto
        (fun n : ℕ => Real.sqrt (lam n) * coulombG (x - (lam n * a) • u.val))
        Filter.atTop (nhds (coulombG (x - a • u.val))) := by
      have h2 : Filter.Tendsto (fun n => x - (lam n * a) • u.val)
          Filter.atTop (nhds (x - a • u.val)) := by
        have hmul : Filter.Tendsto (fun n => lam n * a) Filter.atTop (nhds a) := by
          simpa using htend_lam.mul_const a
        exact tendsto_const_nhds.sub (hmul.smul_const u.val)
      have h3 : Filter.Tendsto (fun n => coulombG (x - (lam n * a) • u.val))
          Filter.atTop (nhds (coulombG (x - a • u.val))) :=
        (h2.norm).inv₀ (norm_ne_zero_iff.mpr hne_pt)
      simpa using htend_sqrt.mul h3
    have htend_enn : Filter.Tendsto (fun n => fn n u) Filter.atTop (nhds (fLim u)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp htend_real
    exact tendsto_nhds_unique (tendsto_atTop_iSup (hfn_mono u)) htend_enn
  have hlint_fn : ∀ n : ℕ, ∫⁻ u, fn n u ∂(volume : Measure R3).toSphere =
      ENNReal.ofReal ((4 * Real.pi) * (Real.sqrt (lam n) * (lam n * a)⁻¹)) := by
    intro n
    have hlam_pos : 0 < lam n * a := mul_pos (by linarith [hlam_gt n]) ha
    have hne_n : lam n * a ≠ ‖x‖ := by
      rw [hx_norm]
      exact ne_of_gt (by nlinarith [hlam_gt n])
    have hshell := integral_shellMeasure_coulombG_of_ne hlam_pos hne_n
    rw [integral_shellMeasure (lam n * a) (measurable_coulombG_sub x).aestronglyMeasurable] at hshell
    rw [max_eq_right (by rw [hx_norm]; nlinarith [hlam_gt n])] at hshell
    have hcont_u : Continuous (fun u : Metric.sphere (0 : R3) 1 =>
        Real.sqrt (lam n) * coulombG (x - (lam n * a) • u.val)) := by
      refine continuous_const.mul (Continuous.inv₀ ?_ ?_)
      · exact (continuous_const.sub ((continuous_const_smul (lam n * a)).comp continuous_subtypeVal)).norm
      · intro u
        have htri : |‖x‖ - ‖(lam n * a) • u.val‖| ≤ ‖x - (lam n * a) • u.val‖ := abs_norm_sub_norm_le _ _
        have hu : ‖u.val‖ = 1 := by simp
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos, hu, mul_one, hx_norm] at htri
        have hdiff : 0 < lam n * a - a := by nlinarith [hlam_gt n]
        have habs : lam n * a - a = |a - lam n * a| := by rw [abs_of_neg (by linarith)]; ring
        exact (lt_of_lt_of_le hdiff (habs ▸ htri)).ne'
    have hint_u : Integrable (fun u : Metric.sphere (0 : R3) 1 =>
        Real.sqrt (lam n) * coulombG (x - (lam n * a) • u.val)) (volume : Measure R3).toSphere :=
      hcont_u.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u
      (Filter.Eventually.of_forall fun u => mul_nonneg (Real.sqrt_nonneg _) (coulombG_nonneg _)),
      integral_const_mul]
    congr 1
    have hpi : 4 * Real.pi ≠ 0 := by positivity
    have hval : ∫ u : Metric.sphere (0 : R3) 1, coulombG (x - (lam n * a) • u.val)
        ∂(volume : Measure R3).toSphere = (4 * Real.pi) * (lam n * a)⁻¹ := by
      have hmul : (4 * Real.pi) * ((4 * Real.pi)⁻¹ *
          ∫ u : Metric.sphere (0 : R3) 1, coulombG (x - (lam n * a) • u.val)
            ∂(volume : Measure R3).toSphere) = (4 * Real.pi) * (lam n * a)⁻¹ :=
        congrArg (fun t => (4 * Real.pi) * t) hshell
      rwa [← mul_assoc, mul_inv_cancel₀ hpi, one_mul] at hmul
    rw [hval]
    ring
  have hlint_lim : ∫⁻ u, fLim u ∂(volume : Measure R3).toSphere =
      ENNReal.ofReal ((4 * Real.pi) * a⁻¹) := by
    rw [← lintegral_congr_ae hsup_ae, lintegral_iSup hfn_meas (fun m n hmn u => hfn_mono u hmn)]
    simp_rw [hlint_fn]
    have htend_val : Filter.Tendsto
        (fun n : ℕ => ENNReal.ofReal ((4 * Real.pi) * (Real.sqrt (lam n) * (lam n * a)⁻¹)))
        Filter.atTop (nhds (ENNReal.ofReal ((4 * Real.pi) * a⁻¹))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      have h2 : Filter.Tendsto (fun n => (lam n * a)⁻¹) Filter.atTop (nhds a⁻¹) := by
        have := (htend_lam.mul_const a).inv₀ (by simpa using ha.ne')
        simpa using this
      simpa using tendsto_const_nhds.mul (htend_sqrt.mul h2)
    have hmono_val : Monotone (fun n => ENNReal.ofReal ((4 * Real.pi) * (Real.sqrt (lam n) * (lam n * a)⁻¹))) := by
      intro m n hmn
      dsimp only
      rw [← hlint_fn m, ← hlint_fn n]
      exact lintegral_mono fun u => hfn_mono u hmn
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_val) htend_val
  rw [integral_shellMeasure a (measurable_coulombG_sub x).aestronglyMeasurable]
  have hbochner : ∫ u : Metric.sphere (0 : R3) 1, coulombG (x - a • u.val)
      ∂(volume : Measure R3).toSphere = (4 * Real.pi) * a⁻¹ := by
    have hmeas_lim : AEStronglyMeasurable
        (fun u : Metric.sphere (0 : R3) 1 => coulombG (x - a • u.val))
        (volume : Measure R3).toSphere :=
      (measurable_coulombG.comp (measurable_const.sub (measurable_smul_sphere a))).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun u => coulombG_nonneg _) hmeas_lim]
    change (∫⁻ u, fLim u ∂(volume : Measure R3).toSphere).toReal = _
    rw [hlint_lim, ENNReal.toReal_ofReal (by positivity)]
  rw [hbochner]
  have hpi : 4 * Real.pi ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

/-- **Newton's Shell Potential Formula** (full version, Section 2, p. 4):
For every `a > 0` and every `x : R3` (including `‖x‖ = a`),
`∫ y, g(x - y) ∂σ_a(y) = (max ‖x‖ a)⁻¹`. -/
theorem integral_shellMeasure_coulombG {a : ℝ} (ha : 0 < a) (x : R3) :
    ∫ y, coulombG (x - y) ∂shellMeasure a = (max ‖x‖ a)⁻¹ := by
  by_cases hne : a ≠ ‖x‖
  · exact integral_shellMeasure_coulombG_of_ne ha hne
  · push Not at hne
    rw [integral_shellMeasure_coulombG_of_eq ha hne.symm, hne.symm, max_self]

/-- Integrability of `y ↦ g(x - y)` against `shellMeasure a` for every `a > 0` and `x : R3`. -/
lemma integrable_shellMeasure_coulombG {a : ℝ} (ha : 0 < a) (x : R3) :
    Integrable (fun y : R3 => coulombG (x - y)) (shellMeasure a) := by
  have hmeas : AEStronglyMeasurable (fun y : R3 => coulombG (x - y)) (shellMeasure a) :=
    (measurable_coulombG_sub x).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have heq : ∫⁻ y, ‖coulombG (x - y)‖ₑ ∂shellMeasure a =
      ENNReal.ofReal ((max ‖x‖ a)⁻¹) := by
    have h1 : ∀ y : R3, ‖coulombG (x - y)‖ₑ = ENNReal.ofReal (coulombG (x - y)) := fun y => by
      rw [Real.eNorm_eq_ofReal (coulombG_nonneg _)]
    simp_rw [h1]
    have hval := integral_shellMeasure_coulombG ha x
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y => coulombG_nonneg _)
      hmeas] at hval
    have hfin : ∫⁻ y, ENNReal.ofReal (coulombG (x - y)) ∂shellMeasure a ≠ ⊤ := by
      -- Since toReal equals (max ‖x‖ a)⁻¹ > 0, it cannot be ⊤ (as ⊤.toReal = 0)!
      intro htop
      rw [htop, ENNReal.toReal_top] at hval
      have hpos : 0 < (max ‖x‖ a)⁻¹ := inv_pos.mpr (lt_of_lt_of_le ha (le_max_right _ _))
      linarith
    rw [← ENNReal.ofReal_toReal hfin, hval]
  rw [heq]
  exact ENNReal.ofReal_lt_top

/-! ### Part 4: Exact Properties of `ζ_R` -/

lemma zetaR_eq_zero_of_le {R : ℝ} {x : R3} (hx : ‖x‖ ≤ R) :
    zetaR R x = 0 := by
  unfold zetaR ballPotential
  simp only [hx, ↓reduceIte]
  ring

lemma zetaR_eq_of_gt {R : ℝ} (hR : 0 < R) {x : R3} (hx : R < ‖x‖) :
    zetaR R x = (‖x‖ - R) ^ 2 * (‖x‖ + 2 * R) / (2 * R ^ 3 * ‖x‖) := by
  unfold zetaR ballPotential
  have hnot : ¬ ‖x‖ ≤ R := not_le.mpr hx
  simp only [hnot, ↓reduceIte]
  have hxpos : 0 < ‖x‖ := lt_trans hR hx
  field_simp [hR.ne', hxpos.ne']
  ring

lemma zetaR_ge {R : ℝ} (hR : 0 < R) (x : R3) :
    (max (‖x‖ - R) 0) ^ 2 / (2 * R ^ 3) ≤ zetaR R x := by
  by_cases hx : ‖x‖ ≤ R
  · rw [zetaR_eq_zero_of_le hx, max_eq_right (by linarith)]
    simp
  · push Not at hx
    rw [zetaR_eq_of_gt hR hx, max_eq_left (by linarith)]
    have hxpos : 0 < ‖x‖ := lt_trans hR hx
    have hden : 0 < 2 * R ^ 3 * ‖x‖ := by positivity
    rw [div_le_div_iff₀ (by positivity) hden]
    have hdiff : (‖x‖ - R) ^ 2 * (‖x‖ + 2 * R) * (2 * R ^ 3) -
        (‖x‖ - R) ^ 2 * (2 * R ^ 3 * ‖x‖) = 4 * R ^ 4 * (‖x‖ - R) ^ 2 := by ring
    have hnn : 0 ≤ 4 * R ^ 4 * (‖x‖ - R) ^ 2 := by positivity
    linarith

lemma zetaR_nonneg {R : ℝ} (hR : 0 < R) (x : R3) :
    0 ≤ zetaR R x :=
  le_trans (by positivity) (zetaR_ge hR x)

end ColdMeanField
