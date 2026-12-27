import CoulombR3.Section2.RoughPhaseFlow
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.MeasureTheory.Function.Jacobian

/-! The Jacobian of a frozen phase transport. -/

open Set MeasureTheory
open scoped RealInnerProductSpace Interval

namespace CoulombR3.Section2
open CoulombR3.Section1

private noncomputable def roughPhaseBasis : Module.Basis (Fin 3 ⊕ Fin 3) ℝ PhasePoint :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.prod (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

noncomputable def roughSymplectic : LinearMap.BilinForm ℝ PhasePoint :=
  { toFun := fun x =>
      { toFun := fun y => ⟪x.1, y.2⟫ - ⟪x.2, y.1⟫
        map_add' := fun y z => by simp [inner_add_right]; ring
        map_smul' := fun r y => by simp [real_inner_smul_right]; ring }
    map_add' := fun x y => by
      apply LinearMap.ext
      intro z
      change ⟪x.1 + y.1, z.2⟫ - ⟪x.2 + y.2, z.1⟫ =
        (⟪x.1, z.2⟫ - ⟪x.2, z.1⟫) + (⟪y.1, z.2⟫ - ⟪y.2, z.1⟫)
      rw [inner_add_left, inner_add_left]
      ring
    map_smul' := fun r x => by
      apply LinearMap.ext
      intro z
      change ⟪r • x.1, z.2⟫ - ⟪r • x.2, z.1⟫ = r * (⟪x.1, z.2⟫ - ⟪x.2, z.1⟫)
      rw [real_inner_smul_left, real_inner_smul_left]
      ring }

private theorem roughSymplectic_nondegenerate : roughSymplectic.Nondegenerate := by
  rw [LinearMap.BilinForm.Nondegenerate]
  suffices h : roughSymplectic.SeparatingLeft by
    refine ⟨h, fun x hx => h x fun y => ?_⟩
    have he := hx y
    change ⟪y.1, x.2⟫ - ⟪y.2, x.1⟫ = 0 at he
    change ⟪x.1, y.2⟫ - ⟪x.2, y.1⟫ = 0
    rw [real_inner_comm y.2 x.1, real_inner_comm y.1 x.2]
    linarith
  intro x hx
  have hh := hx (-(x.2), x.1)
  change ⟪x.1, x.1⟫ - ⟪x.2, -x.2⟫ = 0 at hh
  rw [inner_neg_right, sub_neg_eq_add, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
  exact Prod.ext (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x.2‖]))
    (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x.1‖]))

private theorem rough_abs_det_of_symplectic {V : PhasePoint →L[ℝ] PhasePoint}
    (h : ∀ x y, roughSymplectic (V x) (V y) = roughSymplectic x y) : |V.det| = 1 := by
  classical
  let b := roughPhaseBasis
  have he : roughSymplectic.comp V.toLinearMap V.toLinearMap = roughSymplectic := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    exact h x
  have hh := congrArg (fun Q : LinearMap.BilinForm ℝ PhasePoint =>
    (LinearMap.BilinForm.toMatrix b Q).det) he
  rw [LinearMap.BilinForm.toMatrix_comp (b := b) (c := b), Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix] at hh
  have hinv := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp roughSymplectic_nondegenerate
  have hsq : V.det ^ 2 = 1 := by
    apply mul_right_cancel₀ hinv
    simpa only [pow_two, one_mul, ContinuousLinearMap.det, mul_comm (LinearMap.BilinForm.toMatrix b roughSymplectic).det,
      mul_assoc] using hh
  have hx := sq_abs V.det
  nlinarith [abs_nonneg V.det, hsq, hx]

set_option maxHeartbeats 1900000 in
/-- The linear response of the forced flow preserves the canonical
symplectic form even across a time discontinuity of the field. -/
theorem rough_phase_response_symplectic (B : RoughSpatialField) {a b s : ℝ}
    (hs : s ∈ Icc a b) (Z : ℝ → PhasePoint) (hZ : ContinuousOn Z (Icc a b))
    (hSym : ∀ t ∈ Icc a b, ∀ x y : R3,
      ⟪B.spatial t (Z t).1 x, y⟫ = ⟪x, B.spatial t (Z t).1 y⟫)
    (V : ℝ → PhasePoint →L[ℝ] PhasePoint) (hV : ContinuousOn V (Icc a b))
    (hEq : ∀ t ∈ Icc a b, V t = ContinuousLinearMap.id ℝ PhasePoint +
      ∫ u in s..t, (B.phaseLinear u (Z u)).comp (V u)) :
    ∀ t ∈ Icc a b, ∀ q r, roughSymplectic (V t q) (V t r) = roughSymplectic q r := by
  let A (t : ℝ) := B.phaseLinear t (Z t)
  have hQ (q : PhasePoint) := rough_variational_apply hs
    (zero_le_one.trans (le_max_left 1 B.lip)) (B.phaseLinear_aestronglyMeasurable hZ)
    (fun t _ => B.phaseLinear_bound t _) hV hEq q
  have h0 : V s = ContinuousLinearMap.id ℝ PhasePoint := by rw [hEq s hs, intervalIntegral.integral_same, add_zero]
  suffices hpair : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → ∀ q r,
      roughSymplectic (V v q) (V v r) = roughSymplectic (V u q) (V u r) by
    intro t ht q r
    rcases le_total s t with h | h
    · simpa [h0] using hpair s hs t ht h q r
    · simpa [h0] using (hpair t ht s hs h q r).symm
  intro u hu v hv huv q r
  have hsub := uIcc_subset_Icc hu hv
  let X (t : ℝ) := (V t q).1
  let Y (t : ℝ) := (V t q).2
  let U (t : ℝ) := (V t r).1
  let W (t : ℝ) := (V t r).2
  let R (t : ℝ) := B.spatial t (Z t).1
  have hi_q := ((hQ q).1.mono_set hsub).intervalIntegrable
  have hi_r := ((hQ r).1.mono_set hsub).intervalIntegrable
  let pr₁ := ContinuousLinearMap.fst ℝ R3 R3
  let pr₂ := ContinuousLinearMap.snd ℝ R3 R3
  have hY : IntervalIntegrable Y volume u v := ⟨pr₁.integrable_comp hi_q.1, pr₁.integrable_comp hi_q.2⟩
  have hW : IntervalIntegrable W volume u v := ⟨pr₁.integrable_comp hi_r.1, pr₁.integrable_comp hi_r.2⟩
  have hRX : IntervalIntegrable (fun t => R t (X t)) volume u v := ⟨pr₂.integrable_comp hi_q.1, pr₂.integrable_comp hi_q.2⟩
  have hRU : IntervalIntegrable (fun t => R t (U t)) volume u v := ⟨pr₂.integrable_comp hi_r.1, pr₂.integrable_comp hi_r.2⟩
  have ht (t : ℝ) (ht : t ∈ Icc u v) : t ∈ Icc a b := hsub (uIcc_of_le huv ▸ ht)
  have hX (t : ℝ) (hw : t ∈ Icc u v) : X t - X u = ∫ k in u..t, Y k := by
    have hh := congrArg pr₁ ((hQ q).2 u hu t (ht t hw))
    rw [map_sub, ← pr₁.intervalIntegral_comp_comm (((hQ q).1.mono_set
      (uIcc_subset_Icc hu (ht t hw))).intervalIntegrable)] at hh
    exact hh
  have hU (t : ℝ) (hw : t ∈ Icc u v) : U t - U u = ∫ k in u..t, W k := by
    have hh := congrArg pr₁ ((hQ r).2 u hu t (ht t hw))
    rw [map_sub, ← pr₁.intervalIntegral_comp_comm (((hQ r).1.mono_set
      (uIcc_subset_Icc hu (ht t hw))).intervalIntegrable)] at hh
    exact hh
  have hYeq (t : ℝ) (hw : t ∈ Icc u v) : Y t - Y u = ∫ k in u..t, R k (X k) := by
    have hh := congrArg pr₂ ((hQ q).2 u hu t (ht t hw))
    rw [map_sub, ← pr₂.intervalIntegral_comp_comm (((hQ q).1.mono_set
      (uIcc_subset_Icc hu (ht t hw))).intervalIntegrable)] at hh
    exact hh
  have hWeq (t : ℝ) (hw : t ∈ Icc u v) : W t - W u = ∫ k in u..t, R k (U k) := by
    have hh := congrArg pr₂ ((hQ r).2 u hu t (ht t hw))
    rw [map_sub, ← pr₂.intervalIntegral_comp_comm (((hQ r).1.mono_set
      (uIcc_subset_Icc hu (ht t hw))).intervalIntegrable)] at hh
    exact hh
  have h₁ := inner_sub_inner_of_integral huv hY hRU hX hWeq
  have h₂ := inner_sub_inner_of_integral huv hRX hW hYeq hU
  have he : (∫ t in u..v, ⟪Y t, W t⟫ + ⟪X t, R t (U t)⟫) =
      ∫ t in u..v, ⟪R t (X t), U t⟫ + ⟪Y t, W t⟫ := by
    refine intervalIntegral.integral_congr fun t ht' => ?_
    have ht'' := uIcc_subset_Icc hu hv ht'
    rw [hSym t ht'', add_comm]
  change ⟪X v, W v⟫ - ⟪Y v, U v⟫ = ⟪X u, W u⟫ - ⟪Y u, U u⟫
  linarith only [he, h₁, h₂]

/-- Hamiltonian phase transport has a derivative of absolute determinant
one at every initial phase, with frozen integrable additive force. -/
theorem RoughSpatialField.flow_det (B : RoughSpatialField) {a b s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {g : ℝ → R3} (hg : IntegrableOn g (Icc a b))
    (hSym : ∀ r ∈ Icc a b, ∀ z x y,
      ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫) (z : PhasePoint) :
    ∃ d : PhasePoint →L[ℝ] PhasePoint,
      HasFDerivAt (fun w => (B.flow hs hg).atPhase w t) d z ∧ |d.det| = 1 := by
  obtain ⟨V, hc, he, hd, _⟩ := B.flow_variational hs hg z
  exact ⟨V t, hd t ht, rough_abs_det_of_symplectic (rough_phase_response_symplectic B hs _
    ((B.flow hs hg).continuousOn _) (fun r hr => hSym r hr _) V hc he t ht)⟩

/-- The same flow and its inverse carry full phase volume. -/
theorem RoughSpatialField.flow_measurePreserving (B : RoughSpatialField) {a b s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {g : ℝ → R3} (hg : IntegrableOn g (Icc a b))
    (hSym : ∀ r ∈ Icc a b, ∀ z x y,
      ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫) :
    MeasurePreserving (fun w => (B.flow hs hg).atPhase w t) volume volume := by
  classical
  choose D hD hdet using B.flow_det hs ht hg hSym
  have hsurj : Function.Surjective (fun w => (B.flow hs hg).atPhase w t) := by
    intro z
    refine ⟨(B.flow ht hg).atPhase z s, ?_⟩
    change (B.flow hs hg).atPhase ((B.flow ht hg).atPhase z s) t = z
    rw [B.flow_restart ht hs ht hg, (B.flow ht hg).initial ht]
  refine ⟨B.flow_measurable hs ht hg, ?_⟩
  letI : (volume : Measure PhasePoint).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have h := map_withDensity_abs_det_fderiv_eq_addHaar
    (volume : Measure PhasePoint) (s := univ) MeasurableSet.univ.nullMeasurableSet
    (f' := D) (fun w _ => (hD w).hasFDerivWithinAt) (B.flow_injective hs ht hg).injOn
  have hf : (fun x => ENNReal.ofReal |(D x).det|) = 1 := funext (fun x => by simp [hdet x])
  simpa only [hf, Measure.restrict_univ, withDensity_one,
    image_univ, hsurj.range_eq] using h

end CoulombR3.Section2
