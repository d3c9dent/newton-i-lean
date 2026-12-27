import CoulombR3.Section2.RoughCutParameters
import CoulombR3.Section2.RoughCutUniform

/-! Measurability and Fubini for the singular-time exclusion in a
frozen long cut. -/

open Set MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace CoulombR3.Section2
open CoulombR3.Section1

private theorem rough_param_direction {Y : Type*} [MeasurableSpace Y]
    (F : Y × R3 → R3) (hF : Measurable F)
    (hD : ∀ y x, DifferentiableAt ℝ (fun v => F (y,v)) x) (z : R3) :
    Measurable (fun p : Y × R3 => fderiv ℝ (fun v => F (p.1,v)) p.2 z) := by
  let h (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hh : Tendsto h atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop), ?_⟩
    exact Eventually.of_forall fun n => by
      change h n ≠ 0
      dsimp [h]
      positivity
  let q (n : ℕ) (p : Y × R3) := (h n)⁻¹ • (F (p.1,p.2 + h n • z) - F p)
  apply measurable_of_tendsto_metrizable (f := q)
  · intro n
    have hshift : Measurable (fun p : Y × R3 => p.2 + h n • z) :=
      measurable_snd.add measurable_const
    have hs : Measurable (fun _ : Y × R3 => (h n)⁻¹) := measurable_const
    have hd : Measurable (fun p : Y × R3 => F (p.1,p.2 + h n • z) - F p) :=
      (hF.comp (measurable_fst.prodMk hshift)).sub hF
    exact hs.smul hd
  · apply tendsto_pi_nhds.mpr
    rintro ⟨y,x⟩
    let D := fderiv ℝ (fun v => F (y,v)) x
    have hr : HasDerivAt (fun r : ℝ => x + r • z) z 0 := by
      have ht := ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add x
      rw [one_smul] at ht
      exact ht
    have h₀ : HasFDerivAt (fun v => F (y,v)) D (x + (0 : ℝ) • z) := by
      rw [zero_smul, add_zero]
      exact (hD y x).hasFDerivAt
    have he : HasDerivAt (fun r : ℝ => F (y,x + r • z)) (D z) 0 :=
      h₀.comp_hasDerivAt (l := fun v => F (y,v)) (f := fun r : ℝ => x + r • z) 0 hr
    change Tendsto (fun n => (h n)⁻¹ • (F (y,x + h n • z) - F (y,x))) atTop (𝓝 (D z))
    simpa only [Function.comp_def, zero_smul, add_zero, zero_add] using he.tendsto_slope_zero.comp hh

/-- Jointly measurable families of differentiable position maps have a
jointly measurable linear response in the finite-dimensional velocity. -/
theorem rough_measurable_param_fderiv {Y : Type*} [MeasurableSpace Y]
    (F : Y × R3 → R3) (hF : Measurable F)
    (hD : ∀ y x, DifferentiableAt ℝ (fun v => F (y,v)) x) :
    Measurable (fun p : Y × R3 => fderiv ℝ (fun v => F (p.1,v)) p.2) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let recover : (Fin 3 → R3) →L[ℝ] (R3 →L[ℝ] R3) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (b.constr ℝ).toLinearMap).toContinuousLinearMap
  let entries (p : Y × R3) (i : Fin 3) := fderiv ℝ (fun v => F (p.1,v)) p.2 (b i)
  have hm : Measurable entries := Measurable.of_eval (fun i => rough_param_direction F hF hD (b i))
  have he : (fun p => recover (entries p)) = (fun p : Y × R3 => fderiv ℝ (fun v => F (p.1,v)) p.2) := by
    funext p
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    exact b.constr_basis ℝ (entries p) i
  rw [← he]
  exact recover.continuous.measurable.comp hm

/-- The bad derivative region is closed by compactness of the sphere
of possible unit witnesses. -/
theorem rough_badOperator_closed (δ : ℝ) :
    IsClosed {A : R3 →L[ℝ] R3 | ∃ x : R3, x ≠ 0 ∧ ‖A x‖ ≤ δ * ‖x‖} := by
  let S := Metric.sphere (0 : R3) 1
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let W : Set ((R3 →L[ℝ] R3) × S) := {p | ‖p.1 (p.2 : R3)‖ ≤ δ}
  have hW : IsClosed W :=
    isClosed_le (continuous_fst.clm_apply (continuous_subtypeVal.comp continuous_snd)).norm continuous_const
  have he : {A : R3 →L[ℝ] R3 | ∃ x : R3, x ≠ 0 ∧ ‖A x‖ ≤ δ * ‖x‖} = Prod.fst '' W := by
    ext A
    constructor
    · rintro ⟨x, hx, h⟩
      have hn := norm_pos_iff.mpr hx
      let v := ‖x‖⁻¹ • x
      have hnorm : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hn.ne']
      have hv : v ∈ S := by simpa [S, Metric.mem_sphere, dist_zero_right] using hnorm
      refine ⟨(A, ⟨v,hv⟩), ?_, rfl⟩
      change ‖A v‖ ≤ δ
      rw [show A v = ‖x‖⁻¹ • A x from map_smul _ _ _, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn), ← div_eq_inv_mul, div_le_iff₀ hn]
      exact h
    · rintro ⟨⟨A', x⟩, hx, rfl⟩
      have hn : ‖(x : R3)‖ = 1 := by
        simpa [S, Metric.mem_sphere, dist_zero_right] using x.property
      change ‖A' (x : R3)‖ ≤ δ at hx
      exact ⟨x, by intro hz; rw [hz, norm_zero] at hn; norm_num at hn, by simpa [hn] using hx⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hW

set_option maxHeartbeats 1800000 in
theorem RoughActualCut.parent_measurable_time {B : RoughSpatialField} {a b : ℝ}
    (C : RoughActualCut B a b) :
    Measurable (fun p : Icc a b × R3 => (C.parent p.2 p.1).1) := by
  have hfirst : Continuous C.firstPhase := continuous_const.prodMk (continuous_const.add continuous_id)
  have hBridge : Measurable C.bridgePhase :=
    ((B.flow_measurable C.entryTime_mem C.bridgeTime_mem C.firstForce_int).comp hfirst.measurable).add
      measurable_const
  let W (p : Icc a b × R3) := ((⟨C.bridgeTime,C.bridgeTime_mem⟩ : Icc a b), C.bridgePhase p.2, p.1)
  have hW : Measurable W := measurable_const.prodMk ((hBridge.comp measurable_snd).prodMk measurable_fst)
  have h := ((B.continuous_transport C.bridgeForce_int).measurable.comp hW).fst
  exact h
set_option maxHeartbeats 1500000 in
/-- Borel bad-time event in the joint second-time / first-velocity
coordinates of the actual cut. -/
theorem RoughActualCut.badTime_measurable {B : RoughSpatialField} {a b : ℝ}
    (C : RoughActualCut B a b) (δ : ℝ) :
    MeasurableSet {p : ℝ × R3 | p.1 ∈ Icc a b ∧ ∃ x : R3, x ≠ 0 ∧
      ‖fderiv ℝ (fun v => (C.parent v p.1).1) p.2 x‖ ≤ δ * ‖x‖} := by
  let F (p : Icc a b × R3) := (C.parent p.2 p.1).1
  have hF : Measurable F := C.parent_measurable_time
  have hd (t : Icc a b) (u : R3) : DifferentiableAt ℝ (fun v => F (t,v)) u := by
    obtain ⟨M, P, _, _, hh, _⟩ := C.parent_variational u
    exact ((hh t t.property).1).differentiableAt
  have hm := (rough_measurable_param_fderiv F hF hd) (rough_badOperator_closed δ).measurableSet
  let e : Icc a b × R3 → ℝ × R3 := fun p => (p.1,p.2)
  have he : MeasurableEmbedding e :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap MeasurableEmbedding.id
  convert he.measurableSet_image.mpr hm using 1
  ext ⟨t, u⟩
  constructor
  · rintro ⟨ht, hh⟩
    exact ⟨(⟨t,ht⟩, u), hh, rfl⟩
  · rintro ⟨⟨s,v⟩, hh, heq⟩
    obtain ⟨ht,hv⟩ := Prod.mk.inj heq
    subst t
    subst u
    exact ⟨s.property, hh⟩

/-- Integrating the bad-time section against the first velocity law
costs only its total mass, times the uniform bad-time factor. -/
theorem rough_actual_bad_time_fiber {B : RoughSpatialField} {a b : ℝ} (h0 : 0 ∈ Icc a b)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y,
      ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫) :
    ∃ H : ℝ, 0 < H ∧ ∀ (C : RoughActualCut B a b) {δ : ℝ}, 0 ≤ δ →
      ∀ (μ : Measure R3) [SFinite μ],
      (∀ u, ∀ t ∈ interior (Icc a 0), ContinuousAt (fun r => B.spatial r (C.parent u r).1) t) →
      (∀ u, ∀ t ∈ interior (Icc 0 b), ContinuousAt (fun r => B.spatial r (C.parent u r).1) t) →
      (volume.prod μ) {p : ℝ × R3 | p.1 ∈ Icc a b ∧ ∃ x : R3, x ≠ 0 ∧
        ‖fderiv ℝ (fun v => (C.parent v p.1).1) p.2 x‖ ≤ δ * ‖x‖} ≤
        ENNReal.ofReal (H * δ) * μ univ := by
  obtain ⟨H, hH, huse⟩ := rough_actual_bad_time_split h0 hSym
  refine ⟨H, hH, ?_⟩
  intro C δ hδ μ _ hs ht
  rw [Measure.prod_apply_symm (C.badTime_measurable δ), ← lintegral_const]
  apply lintegral_mono
  intro u
  exact huse C u hδ (hs u) (ht u)

/-- Bad-cut section with the actual two velocity laws. Small velocities
cost their quadratic ball mass, and a singular second time costs its
linear time window. -/
theorem rough_actual_bad_cut_reference {B : RoughSpatialField} {a b R : ℝ}
    (h0 : 0 ∈ Icc a b) (hR : 0 < R)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ (C : RoughActualCut B a b) {δ : ℝ}, 0 < δ → δ ≤ 1 →
      (∀ u, ∀ t ∈ interior (Icc a 0), ContinuousAt (fun r => B.spatial r (C.parent u r).1) t) →
      (∀ u, ∀ t ∈ interior (Icc 0 b), ContinuousAt (fun r => B.spatial r (C.parent u r).1) t) →
      (((volume : Measure ℝ).restrict (Icc a b)).prod
        ((roughPinVelocityLaw R).prod (roughPinVelocityLaw R)))
        {p : ℝ × PhasePoint | (p.1 ∈ Icc a b ∧ ∃ x : R3, x ≠ 0 ∧
          ‖fderiv ℝ (fun v => (C.parent v p.1).1) p.2.1 x‖ ≤ δ * ‖x‖) ∨
          ‖p.2.1‖ ≤ δ ∨ ‖p.2.2‖ ≤ δ} ≤ K * ENNReal.ofReal δ := by
  let vel := roughPinVelocityLaw R
  let τ := (volume : Measure ℝ).restrict (Icc a b)
  let V := ENNReal.ofReal (257 * unitBallVolumeR3 * R ^ 2)
  let A := ENNReal.ofReal (257 * unitBallVolumeR3)
  let L := ENNReal.ofReal (b - a)
  have hv : vel univ ≤ V := roughPinVelocityLaw_total hR
  let : IsFiniteMeasure vel := ⟨hv.trans_lt ENNReal.ofReal_lt_top⟩
  have ht : τ univ = L := by simp [τ, L, Real.volume_Icc]
  obtain ⟨H, hH, hsing⟩ := rough_actual_bad_time_fiber h0 hSym
  let K := ENNReal.ofReal H * V * V + (L * A * V + L * V * A)
  refine ⟨K, by dsimp [K, V, A, L]; finiteness, ?_⟩
  intro C δ hδ hδ1 hleft hright
  let X := {p : ℝ × R3 | p.1 ∈ Icc a b ∧ ∃ x : R3, x ≠ 0 ∧
    ‖fderiv ℝ (fun v => (C.parent v p.1).1) p.2 x‖ ≤ δ * ‖x‖}
  let S := {p : ℝ × PhasePoint | (p.1,p.2.1) ∈ X}
  let r := Metric.closedBall (0 : R3) δ
  let P : Set (ℝ × PhasePoint) := univ ×ˢ (r ×ˢ univ)
  let Q : Set (ℝ × PhasePoint) := univ ×ˢ (univ ×ˢ r)
  have hset : {p : ℝ × PhasePoint | (p.1 ∈ Icc a b ∧ ∃ x : R3, x ≠ 0 ∧
        ‖fderiv ℝ (fun v => (C.parent v p.1).1) p.2.1 x‖ ≤ δ * ‖x‖) ∨
        ‖p.2.1‖ ≤ δ ∨ ‖p.2.2‖ ≤ δ} = S ∪ (P ∪ Q) := by
    ext p
    simp [S, X, P, Q, r, Metric.mem_closedBall, dist_zero_right]
  have hr : vel r ≤ A * ENNReal.ofReal δ := by
    refine (roughPinVelocityLaw_ball R 0 hδ).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity [unitBallVolumeR3_nonneg])]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (by nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hδ1), show δ * (1 - δ) = δ - δ^2 by ring])
      (by positivity [unitBallVolumeR3_nonneg]))
  have hvolS : (τ.prod (vel.prod vel)) S ≤ (ENNReal.ofReal H * V * V) * ENNReal.ofReal δ := by
    have hA := measurePreserving_prodAssoc τ vel vel
    have hpre : MeasurableEquiv.prodAssoc ⁻¹' S = X ×ˢ (univ : Set R3) := by ext ⟨⟨t,u⟩,v⟩; change (t,u) ∈ X ↔ (t,u) ∈ X ∧ v ∈ univ; simp
    have hSm : MeasurableSet S :=
      (measurable_fst.prodMk measurable_snd.fst) (C.badTime_measurable δ)
    rw [← hA.map_eq, Measure.map_apply hA.measurable hSm, hpre, Measure.prod_prod]
    have hh₀ : τ.prod vel ≤ (volume : Measure ℝ).prod vel :=
      Measure.prod_mono (show τ ≤ volume from Measure.restrict_le_self) le_rfl
    have hh := (Measure.le_iff'.mp hh₀ X).trans (hsing C hδ.le vel hleft hright)
    refine (mul_le_mul' (hh.trans (mul_le_mul' le_rfl hv)) hv).trans_eq ?_
    rw [ENNReal.ofReal_mul hH.le]
    ac_rfl
  have hvolP : (τ.prod (vel.prod vel)) P ≤ (L * A * V) * ENNReal.ofReal δ := by
    dsimp only [P]
    rw [Measure.prod_prod, Measure.prod_prod, ht]
    exact (mul_le_mul' le_rfl (mul_le_mul' hr hv)).trans_eq (by ac_rfl)
  have hvolQ : (τ.prod (vel.prod vel)) Q ≤ (L * V * A) * ENNReal.ofReal δ := by
    dsimp only [Q]
    rw [Measure.prod_prod, Measure.prod_prod, ht]
    exact (mul_le_mul' le_rfl (mul_le_mul' hv hr)).trans_eq (by ac_rfl)
  rw [hset]
  exact (measure_union_le _ _).trans ((add_le_add hvolS
    ((measure_union_le _ _).trans (add_le_add hvolP hvolQ))).trans_eq (by simp [K, add_mul]))

end CoulombR3.Section2
