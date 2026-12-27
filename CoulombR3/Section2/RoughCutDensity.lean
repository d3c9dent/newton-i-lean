import CoulombR3.Section2.RoughPinVolume
import Mathlib.MeasureTheory.Function.Jacobian

/-! The change-of-variables estimate on the good part of a velocity cut. -/

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- On an injective chart, the lower Jacobian bound controls the mass
pulled back from every measurable target. -/
private theorem roughChart_preimage_volume
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → E} {df : E → E →L[ℝ] E} {S V : Set E} {d : ℝ}
    (hd : 0 < d) (hf : Measurable f) (hS : MeasurableSet S) (hV : MeasurableSet V)
    (hderiv : ∀ x ∈ S, HasFDerivWithinAt f (df x) S x) (hinj : InjOn f S)
    (hdet : ∀ x ∈ S, d ≤ |(df x).det|) :
    μ (S ∩ f ⁻¹' V) ≤ ENNReal.ofReal d⁻¹ * μ V := by
  let U := S ∩ f ⁻¹' V
  have hU : MeasurableSet U := hS.inter (hf hV)
  have hsub : U ⊆ S := inter_subset_left
  have hJac := lintegral_abs_det_fderiv_eq_addHaar_image μ hU
    (fun x hx => (hderiv x (hsub hx)).mono hsub) (hinj.mono hsub)
  have hle : ENNReal.ofReal d * μ U ≤ μ V := by
    have hh : (∫⁻ _x in U, ENNReal.ofReal d ∂μ) ≤
        ∫⁻ x in U, ENNReal.ofReal |(df x).det| ∂μ :=
      lintegral_mono_ae ((ae_restrict_mem hU).mono fun x hx => ENNReal.ofReal_le_ofReal (hdet x (hsub hx)))
    rw [setLIntegral_const, hJac] at hh
    exact hh.trans (measure_mono (image_subset_iff.mpr inter_subset_right))
  have h := mul_le_mul' (le_rfl (a := ENNReal.ofReal d⁻¹)) hle
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le), inv_mul_cancel₀ hd.ne',
    ENNReal.ofReal_one, one_mul] at h
  exact h

/-- Multiplicity is paid once per chart. This estimate concerns the
pushforward of the restricted, weighted measure itself. -/
theorem roughCut_map_density
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → E} {df : E → E →L[ℝ] E} {S : Set E} {ρ : E → ℝ≥0∞}
    {n : ℕ} (charts : Fin n → Set E) {K d : ℝ}
    (hK : 0 ≤ K) (hd : 0 < d) (hf : Measurable f) (hS : MeasurableSet S)
    (hchart : ∀ i, MeasurableSet (charts i))
    (hcov : S ⊆ ⋃ i, charts i)
    (hderiv : ∀ x ∈ S, HasFDerivWithinAt f (df x) S x)
    (hinj : ∀ i, InjOn f (S ∩ charts i))
    (hdet : ∀ x ∈ S, d ≤ |(df x).det|)
    (hρ : ∀ x ∈ S, ρ x ≤ ENNReal.ofReal K) :
    Measure.map f ((μ.restrict S).withDensity ρ) ≤
      ENNReal.ofReal ((n : ℝ) * K / d) • μ := by
  classical
  refine Measure.le_iff.2 fun V hV => ?_
  rw [Measure.map_apply hf hV, withDensity_apply _ (hf hV),
    Measure.restrict_restrict (hf hV), smul_apply, smul_eq_mul]
  let U := f ⁻¹' V ∩ S
  have hU : MeasurableSet U := (hf hV).inter hS
  have hsub : U ⊆ ⋃ i, (S ∩ charts i) ∩ f ⁻¹' V := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx.2)
    exact mem_iUnion.mpr ⟨i, ⟨⟨hx.2, hi⟩, hx.1⟩⟩
  have hvol : μ U ≤ ∑ i : Fin n, μ ((S ∩ charts i) ∩ f ⁻¹' V) :=
    (measure_mono hsub).trans (measure_iUnion_fintype_le μ _)
  have hsum : (∑ i : Fin n, μ ((S ∩ charts i) ∩ f ⁻¹' V)) ≤
      (n : ℝ≥0∞) * (ENNReal.ofReal d⁻¹ * μ V) := by
    calc
      _ ≤ ∑ _i : Fin n, (ENNReal.ofReal d⁻¹ * μ V) :=
        Finset.sum_le_sum fun i _ =>
          roughChart_preimage_volume μ hd hf (hS.inter (hchart i)) hV
            (fun x hx => (hderiv x hx.1).mono inter_subset_left) (hinj i)
            (fun x hx => hdet x hx.1)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (∫⁻ x in U, ρ x ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ _x in U, ENNReal.ofReal K ∂μ :=
      lintegral_mono_ae ((ae_restrict_mem hU).mono fun x hx => hρ x hx.2)
    _ = ENNReal.ofReal K * μ U := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal K * ((n : ℝ≥0∞) * (ENNReal.ofReal d⁻¹ * μ V)) :=
      mul_le_mul' le_rfl (hvol.trans hsum)
    _ = _ := by
      rw [← ENNReal.ofReal_natCast,
        show ENNReal.ofReal K * (ENNReal.ofReal (n : ℝ) * (ENNReal.ofReal d⁻¹ * μ V)) =
          ((ENNReal.ofReal (n : ℝ) * ENNReal.ofReal K) * ENNReal.ofReal d⁻¹) * μ V by ac_rfl,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]

/-- The second velocity is a translation. Injectivity of the first
position map on a chart therefore suffices for injectivity of the cut. -/
theorem roughCut_injective_of_position {f v : R3 → R3} {S : Set PhasePoint}
    {A : Set R3} {flow : PhasePoint → PhasePoint}
    (hS : ∀ z ∈ S, z.1 ∈ A) (hpos : InjOn f A) (hflow : Function.Injective flow) :
    InjOn (fun z : PhasePoint => flow (f z.1, v z.1 + z.2)) S := by
  intro x hx y hy h
  have he := hflow h
  have h1 := hpos (hS x hx) (hS y hy) (congrArg Prod.fst he)
  have h2 := congrArg Prod.snd he
  change v x.1 + x.2 = v y.1 + y.2 at h2
  rw [h1] at h2
  exact Prod.ext h1 (add_left_cancel h2)

/-- The first velocity is uniquely recovered inside a chart if the
quadratic Taylor error is less than the lower derivative bound. -/
theorem roughCut_position_injective {f : R3 → R3} {df : R3 → R3 →L[ℝ] R3}
    {A : Set R3} {d r L : ℝ} (_hd : 0 < d) (hL : 0 ≤ L) (hr : L * r < d)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, ‖y - x‖ ≤ r)
    (hexp : ∀ x ∈ A, ∀ v, d * ‖v‖ ≤ ‖df x v‖)
    (htaylor : ∀ x ∈ A, ∀ y ∈ A,
      ‖f y - f x - df x (y - x)‖ ≤ L * ‖y - x‖ ^ 2) :
    InjOn f A := by
  intro x hx y hy h
  by_contra hne
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hne he.symm))
  have hlow := hexp x hx (y - x)
  have hu := htaylor x hx y hy
  rw [h, sub_self, zero_sub, norm_neg] at hu
  have hineq := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hdiam x hx y hy) hL) hpos.le
  have hlt := mul_lt_mul_of_pos_right hr hpos
  nlinarith only [hlow, hu, hineq, hlt]


/-- The block triangular determinant at the second pin is the
determinant of the derivative of its position with respect to the first
velocity. -/
theorem roughCut_secondPin_det (M P : Matrix (Fin 3) (Fin 3) ℝ) :
    (Matrix.fromBlocks M 0 P 1).det = M.det := by
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

set_option maxHeartbeats 1000000 in
/-- Good-chart change of variables for the two velocity coordinates,
including the cost of both velocity densities and all the charts. -/
theorem roughCut_good_velocity_density {δ A C : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A)
    {f : PhasePoint → PhasePoint} {df : PhasePoint → PhasePoint →L[ℝ] PhasePoint}
    {S : Set PhasePoint} {n : ℕ} (charts : Fin n → Set PhasePoint)
    (hf : Measurable f) (hS : MeasurableSet S) (hchart : ∀ i, MeasurableSet (charts i))
    (hcov : S ⊆ ⋃ i, charts i)
    (hderiv : ∀ x ∈ S, HasFDerivWithinAt f (df x) S x)
    (hinj : ∀ i, InjOn f (S ∩ charts i))
    (hdet : ∀ x ∈ S, δ ^ 3 ≤ |(df x).det|)
    (hvel : ∀ x ∈ S, δ ≤ ‖x.1‖ ∧ δ ≤ ‖x.2‖)
    (hcount : (n : ℝ) ≤ C * (δ ^ 3)⁻¹) :
    Measure.map f ((volume.restrict S).withDensity
      (fun x => ENNReal.ofReal (A * ‖x.1‖⁻¹ * ‖x.2‖⁻¹))) ≤
      ENNReal.ofReal (C * A * (δ ^ 8)⁻¹) • volume := by
  letI : (volume : Measure PhasePoint).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hρ (x : PhasePoint) (hx : x ∈ S) :
      ENNReal.ofReal (A * ‖x.1‖⁻¹ * ‖x.2‖⁻¹) ≤ ENNReal.ofReal (A * (δ ^ 2)⁻¹) := by
    apply ENNReal.ofReal_le_ofReal
    rw [pow_two, mul_inv, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ hδ (hvel x hx).1) hA)
      (inv_anti₀ hδ (hvel x hx).2) (by positivity) (by positivity)
  refine (roughCut_map_density volume charts (show 0 ≤ A * (δ ^ 2)⁻¹ by positivity)
    (pow_pos hδ 3) hf hS hchart hcov hderiv hinj hdet hρ).trans ?_
  refine Measure.le_iff.2 fun V _ => ?_
  rw [smul_apply, smul_eq_mul, smul_apply, smul_eq_mul]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  calc
    _ ≤ (C * (δ ^ 3)⁻¹) * (A * (δ ^ 2)⁻¹) / δ ^ 3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcount (by positivity)) (by positivity)
    _ = _ := by field_simp [hδ.ne']

end CoulombR3.Section2
