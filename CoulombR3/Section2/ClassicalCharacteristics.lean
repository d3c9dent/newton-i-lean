import CoulombR3.Section2.RoughFieldData
import CoulombR3.Section2.BackgroundShear
open MeasureTheory Set Filter Function
open scoped Interval Topology RealInnerProductSpace
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section

/-- Classical solution data. No flow, change-of-variables or transport fields. -/
structure Solution (a T : ℝ) extends RoughFieldData a T where
  f : ℝ → PhasePoint → ℝ
  c₀ : ℝ
  cf : ℝ
  hc₀ : 1 ≤ c₀
  hcf : 0 < cf
  fc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)
  df : ℝ → PhasePoint → (ℝ × PhasePoint) →L[ℝ] ℝ
  derivative : ∀ t ∈ Ioo 0 T, ∀ z, HasFDerivAt (uncurry f) (df t z) (t,z)
  vlasov : ∀ t ∈ Ioo 0 T, ∀ z, df t z (1,z.2,E t z.1) = 0
  phaseD : ℝ → PhasePoint → PhasePoint →L[ℝ] ℝ
  phaseDeriv : ∀ t ∈ Icc 0 T, ∀ z, HasFDerivAt (f t) (phaseD t z) z
  derivBound : ∀ t ∈ Icc 0 T, ∀ z, ‖phaseD t z‖ ≤ cf
  nonneg : ∀ t ∈ Icc 0 T, ∀ z, 0 ≤ f t z
  bounded : ∀ t ∈ Icc 0 T, ∀ z, f t z ≤ cf
  support : ∀ t ∈ Icc 0 T, ∀ z, f t z ≠ 0 → ‖z.1‖ + ‖z.2‖ ≤ c₀
  prob : IsProbabilityMeasure (phaseDensity (f 0))
  poisson : ∀ t ∈ Icc 0 T, ∀ x : R3,
    Integrable (fun z : PhasePoint => f t z • coulombK (x - z.1)) volume ∧
    E t x = ∫ z, f t z • coulombK (x - z.1)

namespace Solution
variable {a T : ℝ} (S : Solution a T)
include S in
theorem origin : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,S.ha.le.trans S.haT⟩
def U := S.field.flow S.origin (integrableOn_zero (μ := volume) (s := Icc (0:ℝ) T) )
def Φ (t : ℝ) (z : PhasePoint) := S.U.atPhase z (max 0 (min T t))

theorem eval {t : ℝ} (ht : t ∈ Icc 0 T) (z : PhasePoint) : S.Φ t z = S.U.atPhase z t := by
  rw [Φ,min_eq_right ht.2,max_eq_right ht.1]

set_option maxHeartbeats 2000000 in
theorem joint : Continuous (fun p : ℝ × PhasePoint => S.Φ p.1 p.2) := by
  let clamp (t : ℝ) : Icc 0 T := ⟨max 0 (min T t),le_max_left ..,max_le S.origin.2 (min_le_left ..)⟩
  have hc : Continuous clamp := (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  let arg (p : ℝ × PhasePoint) : Icc 0 T × PhasePoint × Icc 0 T :=
    (⟨0,S.origin⟩,p.2,clamp p.1)
  have hc' : Continuous arg := continuous_const.prodMk
    (continuous_snd.prodMk (hc.comp continuous_fst))
  let f (p : Icc 0 T × PhasePoint × Icc 0 T) :=
    S.field.transport (g := fun _ => 0) (integrableOn_zero) p.1 p.2.1 p.2.2
  have hf : Continuous f := S.field.continuous_transport (g := fun _ => 0) integrableOn_zero
  have he : (fun p : ℝ × PhasePoint => S.Φ p.1 p.2) = f ∘ arg := by
    funext p
    unfold Φ U f arg RoughSpatialField.transport clamp
    rfl
  rw [he]
  exact hf.comp hc'

theorem preserves {t : ℝ} (ht : t ∈ Icc 0 T) :
    MeasurePreserving (S.Φ t) volume volume := by
  rw [show S.Φ t = fun z => S.U.atPhase z t from funext (S.eval ht)]
  apply S.field.flow_measurePreserving S.origin ht
  intro r hr x u v
  simpa [RoughFieldData.field,RoughFieldData.extend,hr] using S.sym r hr x u v

theorem eqn (z : PhasePoint) {t : ℝ} (ht : t ∈ Icc 0 T) :
    S.Φ t z = z + ∫ r in (0:ℝ)..t, ((S.Φ r z).2,S.E r (S.Φ r z).1) := by
  rw [S.eval ht,S.U.equation z t ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  have h := uIcc_subset_Icc S.origin ht hr
  simp [S.eval h,RoughSpatialField.phase,RoughFieldData.field,RoughFieldData.extend,h]

theorem curve (z : PhasePoint) : Continuous (fun t => S.Φ t z) :=
  S.joint.comp (continuous_id.prodMk continuous_const)

theorem tangent (z : PhasePoint) :
    ContinuousOn (fun r => ((S.Φ r z).2,S.E r (S.Φ r z).1)) (Icc 0 T) :=
  (S.curve z).snd.continuousOn.prodMk (S.ce.comp
    (continuousOn_id.prodMk (S.curve z).fst.continuousOn) (fun _ ht => ⟨ht,trivial⟩))

theorem velocity (z : PhasePoint) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => S.Φ r z) ((S.Φ t z).2,S.E t (S.Φ t z).1) t := by
  have hJ : Icc 0 T ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp (by rwa [interior_Icc])
  have hc := S.tangent z
  have hi := hc.integrableOn_Icc (μ := volume)
  have hm := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hi.aestronglyMeasurable hJ
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hi.mono_set (uIcc_subset_Icc S.origin (Ioo_subset_Icc_self ht))).intervalIntegrable hm
    (hc.continuousAt hJ)).const_add z
  exact hd.congr_of_eventuallyEq (by filter_upwards [hJ] with u hu using S.eqn z hu)

theorem conserved (z : PhasePoint) {t : ℝ} (ht : t ∈ Icc 0 T) :
    S.f t (S.Φ t z) = S.f 0 z := by
  have h0 : S.Φ 0 z = z := (S.eval S.origin z).trans (S.U.initial S.origin z)
  rcases ht.1.eq_or_lt with he|h
  · rw [← he,h0]
  let g (r : ℝ) := S.f r (S.Φ r z)
  have hc : ContinuousOn g (Icc 0 t) :=
    S.fc.comp (continuousOn_id.prodMk (S.curve z).continuousOn)
      (fun _ hr => ⟨Icc_subset_Icc_right ht.2 hr,trivial⟩)
  have hd (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt g 0 r := by
    have hu : r ∈ Ioo 0 T := ⟨hr.1,hr.2.trans_le ht.2⟩
    have hder := (hasDerivAt_id' r).prodMk (S.velocity z hu)
    rw [← S.vlasov r hu (S.Φ r z)]
    exact (S.derivative r hu _).comp_hasDerivAt r hder
  obtain ⟨u,_,he⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) h hc hd
  have heq := sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr h).ne')
  unfold g at heq
  rwa [h0] at heq

theorem measurable_f {t : ℝ} (ht : t ∈ Icc 0 T) : Measurable (S.f t) :=
  (show Continuous (S.f t) from continuous_iff_continuousAt.mpr
    (fun z => (S.phaseDeriv t ht z).continuousAt)).measurable

theorem transport {t : ℝ} (ht : t ∈ Icc 0 T) :
    Measure.map (S.Φ t) (phaseDensity (S.f 0)) = phaseDensity (S.f t) := by
  have hp := S.preserves ht
  ext E hE
  rw [Measure.map_apply hp.measurable hE,phaseDensity,phaseDensity,
    withDensity_apply _ (hp.measurable hE),withDensity_apply _ hE,
    ← lintegral_indicator (hp.measurable hE),← lintegral_indicator hE]
  let F := E.indicator fun z => ENNReal.ofReal (S.f t z)
  have hm : Measurable F := (S.measurable_f ht).ennreal_ofReal.indicator hE
  have he : ∫⁻ x, F (S.Φ t x) = ∫⁻ x, F x := by rw [← lintegral_map hm hp.measurable,hp.map_eq]
  refine Eq.trans ?_ he
  apply lintegral_congr
  intro z
  simp only [F,indicator,S.conserved z ht] <;> rfl
end Solution
end
end CoulombR3.Section2.Background
