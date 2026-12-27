import NewtonI.VP.Flow

/-! Newton-I §1.1. Attractive analogue of CoulombR3.Section2
ClassicalCharacteristics, ClassicalBackground, PositiveData. -/
open CoulombR3.Section1 CoulombR3.Section2

/- ClassicalCharacteristics -/
section
open MeasureTheory Set Filter Function
open scoped Interval Topology RealInnerProductSpace
namespace NewtonI.VP
noncomputable section

/-- Classical solution data. No flow, change-of-variables or transport fields. -/
structure NewtonSolution (a T : ℝ) extends RoughFieldData a T where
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
    Integrable (fun z : PhasePoint => f t z • gravity (x - z.1)) volume ∧
    E t x = ∫ z, f t z • gravity (x - z.1)

namespace NewtonSolution
variable {a T : ℝ} (S : NewtonSolution a T)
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
end NewtonSolution
end
end NewtonI.VP
end

/- ClassicalBackground -/
section
open MeasureTheory Set Filter Function
open scoped Interval
namespace NewtonI.VP.NewtonSolution
noncomputable section
variable {a T : ℝ} (S : NewtonSolution a T)

def clippedDensity (t : ℝ) := if t ∈ Icc 0 T then S.f t else 0

theorem f_eq {t : ℝ} (ht : t ∈ Icc 0 T) : S.clippedDensity t = S.f t := by simp [clippedDensity,ht]

theorem e_eq {t : ℝ} (ht : t ∈ Icc 0 T) (x : R3) : S.field.value t x = S.E t x := by
  simp [RoughFieldData.field,RoughFieldData.extend,ht]

theorem ode_pos {t : ℝ} (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    (S.Φ t z).1 - z.1 = ∫ r in (0:ℝ)..t, (S.Φ r z).2 := by
  have hi := (((S.tangent z).integrableOn_Icc (μ := volume)).mono_set (uIcc_subset_Icc S.origin ht)).intervalIntegrable
  have he := congrArg (ContinuousLinearMap.fst ℝ R3 R3) (S.eqn z ht)
  rw [map_add,← ContinuousLinearMap.intervalIntegral_comp_comm _ hi,add_comm] at he
  exact sub_eq_iff_eq_add.mpr he

theorem ode_vel {t : ℝ} (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    (S.Φ t z).2 - z.2 = ∫ r in (0:ℝ)..t, S.field.value r (S.Φ r z).1 := by
  have hi := (((S.tangent z).integrableOn_Icc (μ := volume)).mono_set (uIcc_subset_Icc S.origin ht)).intervalIntegrable
  have he := congrArg (ContinuousLinearMap.snd ℝ R3 R3) (S.eqn z ht)
  rw [map_add,← ContinuousLinearMap.intervalIntegral_comp_comm _ hi,add_comm] at he
  refine (sub_eq_iff_eq_add.mpr he).trans (intervalIntegral.integral_congr ?_)
  exact fun r hr => (S.e_eq (uIcc_subset_Icc S.origin ht hr) _).symm

def base : NewtonBackground where
  T := T
  hT := S.ha.trans_le S.haT
  hT_le_one := S.hT
  L0 := S.C
  hL0 := S.pos
  C0 := S.c₀
  hC0 := S.hc₀
  Emax := S.C
  hEmax := S.pos
  E := S.field.value
  f := S.clippedDensity
  Cf := S.cf
  hCf := S.hcf
  hE_cont := S.ce.congr (fun p hp => S.e_eq hp.1 p.2)
  hE_bound _ _ := S.field.value_bound _
  hE_lip _ _ := S.field.value_lipschitz _
  hE_bound_global := S.field.value_bound
  hE_lip_global := S.field.value_lipschitz
  hE_self t ht x := by rw [S.f_eq ht,S.e_eq ht]; exact S.poisson t ht x
  hf_meas t := by
    unfold clippedDensity
    split
    · exact S.measurable_f (by assumption)
    · exact measurable_const
  hf_nonneg t ht := by rw [S.f_eq ht]; exact S.nonneg t ht
  hf_bound t ht := by rw [S.f_eq ht]; exact S.bounded t ht
  hf_lip t ht x y := by
    rw [S.f_eq ht,← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (S.phaseDeriv t ht z).hasFDerivWithinAt) (fun z _ => S.derivBound t ht z)
      convex_univ (mem_univ y) (mem_univ x)
  hf_support t ht := by rw [S.f_eq ht]; exact S.support t ht
  hf_prob t ht := by
    rw [S.f_eq ht,← S.transport ht]
    exact (Measure.isProbabilityMeasure_map_iff (S.preserves ht).measurable.aemeasurable).mpr S.prob
  Φ := S.Φ
  hΦ_meas t := (S.joint.comp (continuous_const.prodMk continuous_id)).measurable
  hΦ_joint := S.joint.measurable
  hΦ_ode_pos _ ht := S.ode_pos ht
  hΦ_ode_vel _ ht := S.ode_vel ht
  hΦ_cont_pos z := (S.curve z).fst.continuousOn
  hΦ_cont_vel z := (S.curve z).snd.continuousOn
  hΦ_transport t ht := by rw [S.f_eq ht,S.f_eq S.origin]; exact S.transport ht

def window : FieldWindow S.base where
  a := a
  ha := S.ha
  ht := S.haT
  D := S.D
  nn t _ := S.nn t
  int := S.integrable
  budget := S.budget
  lip t ht x y := by
    change ‖S.field.value t x - S.field.value t y‖ ≤ _
    rw [S.e_eq ht,S.e_eq ht]
    exact S.lip_bound ht (S.bd t ht) x y

def extended : NewtonExtended := extend S.window
end
end NewtonI.VP.NewtonSolution
end

/- PositiveData -/
section
open Set MeasureTheory Function
open scoped RealInnerProductSpace
namespace NewtonI.VP
noncomputable section

structure NewtonData (a T : ℝ) where
  ha : 0 < a
  haT : a ≤ T
  hT : T ≤ 1
  E : ℝ → R3 → R3
  J : ℝ → R3 → R3 →L[ℝ] R3
  Hess : ℝ → R3 → R3 →L[ℝ] (R3 →L[ℝ] R3)
  C : ℝ
  D : ℝ → ℝ
  pos : 0 ≤ C
  nn : ∀ t ∈ Icc 0 T, 0 ≤ D t
  integrable : IntegrableOn D (Icc 0 T)
  budget : ∫ t in Icc 0 T, (t+a)*D t ≤ 1/16
  ce : ContinuousOn (uncurry E) (Icc 0 T ×ˢ univ)
  cj : ContinuousOn (uncurry J) (Icc 0 T ×ˢ univ)
  de : ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (E t) (J t x) x
  dj : ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (J t) (Hess t x) x
  be : ∀ t ∈ Icc 0 T, ∀ x, ‖E t x‖ ≤ C
  bj : ∀ t ∈ Icc 0 T, ∀ x, ‖J t x‖ ≤ C
  bd : ∀ t ∈ Icc 0 T, ∀ x, ‖J t x‖ ≤ D t
  bh : ∀ t ∈ Icc 0 T, ∀ x, ‖Hess t x‖ ≤ C
  sym : ∀ t ∈ Icc 0 T, ∀ x u v, ⟪J t x u,v⟫ = ⟪u,J t x v⟫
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
    Integrable (fun z : PhasePoint => f t z • gravity (x - z.1)) volume ∧
    E t x = ∫ z, f t z • gravity (x - z.1)

namespace NewtonData
variable {a T : ℝ} (P : NewtonData a T)

def solution : NewtonSolution a T where
  ha := P.ha
  haT := P.haT
  hT := P.hT
  E := P.E
  J := P.J
  Hess := P.Hess
  C := P.C
  pos := P.pos
  ce := P.ce
  cj := P.cj
  de := P.de
  dj := P.dj
  be := P.be
  bj := P.bj
  bh := P.bh
  sym := P.sym
  f := P.f
  c₀ := P.c₀
  cf := P.cf
  hc₀ := P.hc₀
  hcf := P.hcf
  fc := P.fc
  df := P.df
  derivative := P.derivative
  vlasov := P.vlasov
  phaseD := P.phaseD
  phaseDeriv := P.phaseDeriv
  derivBound := P.derivBound
  nonneg := P.nonneg
  bounded := P.bounded
  support := P.support
  prob := P.prob
  poisson := P.poisson
  D := (Icc 0 T).indicator P.D
  nn t := by
    by_cases h : t ∈ Icc 0 T
    · simpa [h] using P.nn t h
    · simp [h]
  neg t h := indicator_of_notMem (fun ht : t ∈ Icc 0 T => not_lt.mpr ht.1 h) _
  integrable := P.integrable.congr_fun (fun t ht => (indicator_of_mem ht P.D).symm) measurableSet_Icc
  bd t ht x := by rw [indicator_of_mem ht]; exact P.bd t ht x
  budget := by
    refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Icc ?_)) P.budget
    intro t ht
    simp [ht]

def extended := P.solution.extended
end NewtonData
end
end NewtonI.VP
end
