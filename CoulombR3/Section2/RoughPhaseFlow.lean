import CoulombR3.Section2.RoughIntegralFlow
import CoulombR3.Section2.RoughOutVelocity

/-! Forced characteristics and their initial-phase derivatives at the
pins of a long-path cut. -/

open Set MeasureTheory
open scoped Interval

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- The uniform spatial bounds used in the variational cut. Both
measurability assumptions are joint in time and position. -/
structure RoughSpatialField where
  value : ℝ → R3 → R3
  spatial : ℝ → R3 → R3 →L[ℝ] R3
  bound : ℝ
  lip : ℝ
  remainder : ℝ
  bound_nonneg : 0 ≤ bound
  lip_nonneg : 0 ≤ lip
  remainder_nonneg : 0 ≤ remainder
  measurable_value : Measurable (Function.uncurry value)
  measurable_spatial : Measurable (Function.uncurry spatial)
  value_bound : ∀ t x, ‖value t x‖ ≤ bound
  value_lipschitz : ∀ t x y, ‖value t x - value t y‖ ≤ lip * ‖x - y‖
  spatial_bound : ∀ t x, ‖spatial t x‖ ≤ lip
  spatial_taylor : ∀ t x y, ‖value t y - value t x - spatial t x (y - x)‖ ≤
    remainder * ‖y - x‖ ^ 2

namespace RoughSpatialField

variable (B : RoughSpatialField)

/-- The additive hard forcing only appears in this vector field. -/
def phase (g : ℝ → R3) (t : ℝ) (z : PhasePoint) : PhasePoint :=
  (z.2, B.value t z.1 + g t)

/-- The phase derivative has no contribution from the fixed hard forcing. -/
noncomputable def phaseLinear (t : ℝ) (z : PhasePoint) : PhasePoint →L[ℝ] PhasePoint :=
  (ContinuousLinearMap.snd ℝ R3 R3).prod
    ((B.spatial t z.1).comp (ContinuousLinearMap.fst ℝ R3 R3))

lemma phase_lipschitz (g : ℝ → R3) (t : ℝ) (x y : PhasePoint) :
    ‖B.phase g t x - B.phase g t y‖ ≤ max 1 B.lip * ‖x - y‖ := by
  rw [show B.phase g t x - B.phase g t y =
    (x.2 - y.2, B.value t x.1 - B.value t y.1) by
      ext
      · rfl
      · exact add_sub_add_right_eq_sub ..]
  apply max_le
  · calc
      _ ≤ ‖x - y‖ := le_max_right .. 
      _ = 1 * ‖x - y‖ := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)
  · exact (B.value_lipschitz t x.1 y.1).trans
      (mul_le_mul (le_max_right ..) (le_max_left ..) (norm_nonneg _) (by positivity))

lemma phaseLinear_bound (t : ℝ) (z : PhasePoint) : ‖B.phaseLinear t z‖ ≤ max 1 B.lip := by
  apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (le_max_left ..))
  intro y
  apply max_le
  · calc
      ‖y.2‖ ≤ ‖y‖ := le_max_right ..
      _ = 1 * ‖y‖ := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)
  · exact ((B.spatial t z.1).le_opNorm y.1).trans
      (mul_le_mul ((B.spatial_bound t z.1).trans (le_max_right ..))
        (le_max_left ..) (norm_nonneg _) (zero_le_one.trans (le_max_left ..)))

lemma phase_taylor (g : ℝ → R3) (t : ℝ) (x y : PhasePoint) :
    ‖B.phase g t y - B.phase g t x - B.phaseLinear t x (y - x)‖ ≤
      B.remainder * ‖y - x‖ ^ 2 := by
  change max ‖(y.2 - x.2) - (y.2 - x.2)‖
    ‖(B.value t y.1 + g t - (B.value t x.1 + g t)) - B.spatial t x.1 (y.1 - x.1)‖ ≤ _
  rw [sub_self, norm_zero, add_sub_add_right_eq_sub]
  exact max_le (by positivity [B.remainder_nonneg])
    ((B.spatial_taylor t x.1 y.1).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_left ..) 2) B.remainder_nonneg))

theorem phase_integrable {a b : ℝ} {g : ℝ → R3} (hg : IntegrableOn g (Icc a b))
    {z : ℝ → PhasePoint} (hz : ContinuousOn z (Icc a b)) :
    IntegrableOn (fun t => B.phase g t (z t)) (Icc a b) := by
  have hZ : AEStronglyMeasurable z (volume.restrict (Icc a b)) :=
    hz.aestronglyMeasurable measurableSet_Icc
  have hm : AEStronglyMeasurable (fun t => B.value t (z t).1) (volume.restrict (Icc a b)) :=
    (B.measurable_value.comp_aemeasurable (measurable_id.aemeasurable.prodMk hZ.aemeasurable.fst)).aestronglyMeasurable
  have hC : IntegrableOn (fun _ : ℝ => B.bound) (Icc a b) := integrableOn_const measure_Icc_lt_top.ne
  have hb : IntegrableOn (fun t => B.value t (z t).1) (Icc a b) :=
    hC.mono' hm (ae_of_all _ fun t => B.value_bound t _)
  have hv : IntegrableOn (fun t => (z t).2) (Icc a b) :=
    (continuous_snd.comp_continuousOn hz).integrableOn_Icc
  exact hv.prodMk (hb.add hg)

/-- Actual trajectory with the frozen hard force, at every initial phase. -/
noncomputable def flow {a b s : ℝ} (hs : s ∈ Icc a b) {g : ℝ → R3}
    (hg : IntegrableOn g (Icc a b)) : RoughIntegralFlow a b s (B.phase g) :=
  RoughIntegralFlow.construct hs (zero_le_one.trans (le_max_left ..)) (B.phase g)
    (fun _ h => B.phase_integrable hg h) (fun t _ => B.phase_lipschitz g t)

lemma continuous_phaseOperator : Continuous (fun A : R3 →L[ℝ] R3 =>
    (ContinuousLinearMap.snd ℝ R3 R3).prod (A.comp (ContinuousLinearMap.fst ℝ R3 R3))) :=
  (ContinuousLinearMap.prodₗᵢ ℝ :
    ((PhasePoint →L[ℝ] R3) × (PhasePoint →L[ℝ] R3)) ≃ₗᵢ[ℝ]
      PhasePoint →L[ℝ] PhasePoint).continuous.comp
    (continuous_const.prodMk (continuous_id.clm_comp continuous_const))

lemma phaseLinear_aestronglyMeasurable {a b : ℝ} {z : ℝ → PhasePoint}
    (hz : ContinuousOn z (Icc a b)) :
    AEStronglyMeasurable (fun t => B.phaseLinear t (z t)) (volume.restrict (Icc a b)) := by
  have hZ : AEStronglyMeasurable z (volume.restrict (Icc a b)) :=
    hz.aestronglyMeasurable measurableSet_Icc
  have hD := B.measurable_spatial.comp_aemeasurable
    (measurable_id.aemeasurable.prodMk hZ.aemeasurable.fst)
  let f (A : R3 →L[ℝ] R3) : PhasePoint →L[ℝ] PhasePoint :=
    (ContinuousLinearMap.snd ℝ R3 R3).prod (A.comp (ContinuousLinearMap.fst ℝ R3 R3))
  have hc : Continuous f := continuous_phaseOperator
  exact (hc.measurable.comp_aemeasurable hD).aestronglyMeasurable

theorem flow_variational {a b s : ℝ} (hs : s ∈ Icc a b) {g : ℝ → R3}
    (hg : IntegrableOn g (Icc a b)) (z : PhasePoint) :
    let U := (B.flow hs hg).atPhase
    let A (t : ℝ) := B.phaseLinear t (U z t)
    ∃ V : ℝ → PhasePoint →L[ℝ] PhasePoint, ContinuousOn V (Icc a b) ∧
      (∀ t ∈ Icc a b, V t = ContinuousLinearMap.id ℝ PhasePoint + ∫ u in s..t, (A u).comp (V u)) ∧
      (∀ t ∈ Icc a b, HasFDerivAt (fun u => U u t) (V t) z) ∧
      (∀ t ∈ Icc a b, ∀ h : PhasePoint, ‖U (z + h) t - U z t - V t h‖ ≤
        B.remainder * (b - a) * Real.exp (3 * max 1 B.lip * (b - a)) * ‖h‖ ^ 2) :=
  (B.flow hs hg).variational hs (zero_le_one.trans (le_max_left ..)) B.remainder_nonneg
    (fun _ h => B.phase_integrable hg h) (fun t _ => B.phase_lipschitz g t) z _
    (B.phaseLinear_aestronglyMeasurable ((B.flow hs hg).continuousOn _))
    (fun t _ => B.phaseLinear_bound t _)
    (fun t _ v => B.phase_taylor g t _ v)

/-- Initial velocity perturbations of an actual forced leg. Along a
smooth time piece their position and velocity derivatives solve
(M'=P, P'=D_x E(t,Z(t))M). -/
theorem flow_variational_velocity {a b s : ℝ} (hs : s ∈ Icc a b) {g : ℝ → R3}
    (hg : IntegrableOn g (Icc a b)) (x u : R3) :
    let U := (B.flow hs hg).atPhase
    ∃ M P : ℝ → R3 →L[ℝ] R3, ContinuousOn M (Icc a b) ∧ ContinuousOn P (Icc a b) ∧
      M s = 0 ∧ P s = ContinuousLinearMap.id ℝ R3 ∧
      (∀ t ∈ Icc a b,
        HasFDerivAt (fun v => (U (x, v) t).1) (M t) u ∧
        HasFDerivAt (fun v => (U (x, v) t).2) (P t) u) ∧
      (∀ t ∈ interior (Icc a b),
        ContinuousAt (fun r => B.spatial r (U (x, u) r).1) t →
        HasDerivAt M (P t) t ∧ HasDerivAt P ((B.spatial t (U (x, u) t).1).comp (M t)) t) := by
  dsimp only
  let U := (B.flow hs hg).atPhase
  obtain ⟨V, hVc, hVe, hVd, _⟩ := B.flow_variational hs hg (x, u)
  let pr₁ := ContinuousLinearMap.fst ℝ R3 R3
  let pr₂ := ContinuousLinearMap.snd ℝ R3 R3
  let inj := ContinuousLinearMap.inr ℝ R3 R3
  let lift : (PhasePoint →L[ℝ] PhasePoint) →L[ℝ] R3 →L[ℝ] PhasePoint :=
    (ContinuousLinearMap.compL ℝ R3 PhasePoint PhasePoint).flip inj
  let Mmap : (PhasePoint →L[ℝ] PhasePoint) →L[ℝ] R3 →L[ℝ] R3 :=
    (ContinuousLinearMap.compL ℝ R3 PhasePoint R3 pr₁).comp lift
  let Pmap : (PhasePoint →L[ℝ] PhasePoint) →L[ℝ] R3 →L[ℝ] R3 :=
    (ContinuousLinearMap.compL ℝ R3 PhasePoint R3 pr₂).comp lift
  let M (t : ℝ) := Mmap (V t)
  let P (t : ℝ) := Pmap (V t)
  have hv0 : V s = ContinuousLinearMap.id ℝ PhasePoint := by
    rw [hVe s hs, intervalIntegral.integral_same, add_zero]
  have hentry : HasFDerivAt (fun v : R3 => (x, v)) inj u := by
    have hx : HasFDerivAt (fun _ : R3 => x) 0 u := hasFDerivAt_const (𝕜 := ℝ) x u
    exact hx.prodMk (hasFDerivAt_id u)
  refine ⟨M, P, Mmap.continuous.comp_continuousOn hVc, Pmap.continuous.comp_continuousOn hVc, ?_, ?_, ?_, ?_⟩
  · change Mmap (V s) = _
    rw [hv0]
    ext v i
    rfl
  · change Pmap (V s) = _
    rw [hv0]
    ext v i
    rfl
  · intro t ht
    have hd := (hVd t ht).comp u hentry
    exact ⟨pr₁.hasFDerivAt.comp u hd, pr₂.hasFDerivAt.comp u hd⟩
  · intro t ht hcont
    let A (r : ℝ) := B.phaseLinear r (U (x, u) r)
    have hAc : ContinuousAt A t :=
      (continuous_phaseOperator).continuousAt.comp hcont
    have hVt : HasDerivAt V ((A t).comp (V t)) t :=
      rough_variational_time_derivative hs (zero_le_one.trans (le_max_left (1 : ℝ) B.lip))
        (B.phaseLinear_aestronglyMeasurable ((B.flow hs hg).continuousOn _))
        (fun r _ => B.phaseLinear_bound r _) hVc hVe ht hAc
    exact ⟨Mmap.hasFDerivAt.comp_hasDerivAt t hVt, Pmap.hasFDerivAt.comp_hasDerivAt t hVt⟩

theorem flow_restart {a b s t₀ t : ℝ} (hs : s ∈ Icc a b) (ht₀ : t₀ ∈ Icc a b)
    (ht : t ∈ Icc a b) {g : ℝ → R3} (hg : IntegrableOn g (Icc a b)) (z : PhasePoint) :
    (B.flow ht₀ hg).atPhase ((B.flow hs hg).atPhase z t₀) t = (B.flow hs hg).atPhase z t :=
  (B.flow hs hg).restart (B.flow ht₀ hg) hs ht₀ (zero_le_one.trans (le_max_left ..))
    (fun _ h => B.phase_integrable hg h) (fun t _ => B.phase_lipschitz g t) z ht

theorem flow_injective {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {g : ℝ → R3} (hg : IntegrableOn g (Icc a b)) :
    Function.Injective (fun z => (B.flow hs hg).atPhase z t) := by
  intro x y h
  have hh := congrArg (fun z => (B.flow ht hg).atPhase z s) h
  rw [B.flow_restart hs ht hs hg x, B.flow_restart hs ht hs hg y,
    (B.flow hs hg).initial hs, (B.flow hs hg).initial hs] at hh
  exact hh

theorem flow_uniform_lip {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {g : ℝ → R3} (hg : IntegrableOn g (Icc a b)) :
    LipschitzWith ⟨Real.exp (max 1 B.lip * (b - a)), Real.exp_nonneg _⟩
      (fun z => (B.flow hs hg).atPhase z t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (B.flow hs hg).phase_lipschitz hs (zero_le_one.trans (le_max_left ..))
    (fun _ h => B.phase_integrable hg h) (fun t _ => B.phase_lipschitz g t) x y t ht
  simp only [dist_eq_norm, NNReal.coe_mk]
  refine h.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)).trans_eq
    (mul_comm ..))
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (le_max_left ..))
  exact abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩

/-- The linearized phase flow has the same uniform upper bound as the
flow, and the lower bound from its reverse characteristic. -/
theorem flow_response_norm {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {g : ℝ → R3} (hg : IntegrableOn g (Icc a b)) {z : PhasePoint}
    {V : PhasePoint →L[ℝ] PhasePoint}
    (hV : HasFDerivAt (fun w => (B.flow hs hg).atPhase w t) V z) :
    let G := Real.exp (max 1 B.lip * (b - a))
    ‖V‖ ≤ G ∧ ∀ q, ‖q‖ ≤ G * ‖V q‖ := by
  dsimp only
  have hN := norm_fderiv_le_of_lipschitz ℝ (x₀ := z) (B.flow_uniform_lip hs ht hg)
  rw [hV.fderiv] at hN
  refine ⟨hN, fun q => ?_⟩
  obtain ⟨W, _, _, hd, _⟩ := B.flow_variational ht hg ((B.flow hs hg).atPhase z t)
  have hW := hd s hs
  have hNW := norm_fderiv_le_of_lipschitz ℝ (x₀ := (B.flow hs hg).atPhase z t)
    (B.flow_uniform_lip ht hs hg)
  rw [hW.fderiv] at hNW
  have he : (fun w => (B.flow ht hg).atPhase ((B.flow hs hg).atPhase w t) s) = id := by
    funext w
    rw [B.flow_restart hs ht hs hg, (B.flow hs hg).initial hs]
    rfl
  have hi := hW.comp z hV
  change HasFDerivAt (fun w => (B.flow ht hg).atPhase ((B.flow hs hg).atPhase w t) s)
    ((W s).comp V) z at hi
  rw [he] at hi
  have hh := congrArg (fun A : PhasePoint →L[ℝ] PhasePoint => A q)
    (hi.unique (hasFDerivAt_id z))
  change W s (V q) = q at hh
  exact (congrArg norm hh).ge.trans (((W s).le_opNorm (V q)).trans
    (mul_le_mul_of_nonneg_right hNW (norm_nonneg _)))

theorem flow_measurable {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {g : ℝ → R3} (hg : IntegrableOn g (Icc a b)) :
    Measurable (fun z => (B.flow hs hg).atPhase z t) :=
  (B.flow_uniform_lip hs ht hg).continuous.measurable

end RoughSpatialField

end CoulombR3.Section2
