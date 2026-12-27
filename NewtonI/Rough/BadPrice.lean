import NewtonI.Rough.Room

open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal NNReal Interval Topology Sym2 RealInnerProductSpace Classical
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Rough
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

variable {a b : ℝ}

def badCost (a b R H : ℝ) : ℝ≥0∞ :=
  let V := ENNReal.ofReal (257*unitBallVolumeR3*R^2)
  let A := ENNReal.ofReal (257*unitBallVolumeR3)
  let L := ENNReal.ofReal (b-a)
  ENNReal.ofReal H*V*V + (L*A*V+L*V*A)

theorem bad_reference {B : RoughSpatialField} {a b R : ℝ}
    (h0 : 0 ∈ Icc a b) (hR : 0 < R)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ K = badCost a b R (rough_actual_bad_time_fiber h0 hSym).choose ∧ ∀ (C : RoughActualCut B a b) {δ : ℝ}, 0 < δ → δ ≤ 1 →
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
  let H := (rough_actual_bad_time_fiber h0 hSym).choose
  obtain ⟨hH,hsing⟩ := (rough_actual_bad_time_fiber h0 hSym).choose_spec
  let K := ENNReal.ofReal H * V * V + (L * A * V + L * V * A)
  refine ⟨K, by dsimp [K, V, A, L]; finiteness, rfl, ?_⟩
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
    unfold H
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

theorem bad_params {Y : Type*} [MeasurableSpace Y]
    {B : RoughSpatialField} {a b R : ℝ}
    (h0 : 0 ∈ Icc a b) (hR : 0 < R)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ K = badCost a b R (rough_actual_bad_time_fiber h0 hSym).choose ∧ ∀ (C : Y → RoughActualCut B a b) {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ (μ : Measure Y) [SFinite μ] (bad : Set ((ℝ × PhasePoint) × Y)),
      MeasurableSet bad →
      (∀ y p, (p,y) ∈ bad → (p.1 ∈ Icc a b ∧ ∃ x : R3, x ≠ 0 ∧
          ‖fderiv ℝ (fun v => ((C y).parent v p.1).1) p.2.1 x‖ ≤ δ * ‖x‖) ∨
          ‖p.2.1‖ ≤ δ ∨ ‖p.2.2‖ ≤ δ) →
      (∀ y u, ∀ t ∈ interior (Icc a 0),
        ContinuousAt (fun r => B.spatial r ((C y).parent u r).1) t) →
      (∀ y u, ∀ t ∈ interior (Icc 0 b),
        ContinuousAt (fun r => B.spatial r ((C y).parent u r).1) t) →
      ((((volume : Measure ℝ).restrict (Icc a b)).prod
        ((roughPinVelocityLaw R).prod (roughPinVelocityLaw R))).prod μ) bad ≤
        K * ENNReal.ofReal δ * μ univ := by
  obtain ⟨K,hK,hk,huse⟩ := bad_reference h0 hR hSym
  let : IsFiniteMeasure (roughPinVelocityLaw R) :=
    ⟨(roughPinVelocityLaw_total hR).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨K,hK,hk,?_⟩
  intro C δ hδ hδ1 μ _ bad hb hsub hl hr
  rw [Measure.prod_apply_symm hb, ← lintegral_const]
  exact lintegral_mono (fun y => (measure_mono (fun p hp => hsub y p hp)).trans
    (huse (C y) hδ hδ1 (hl y) (hr y)))

theorem bad_pins {B : RoughSpatialField} {a b R : ℝ}
    (h0 : 0 ∈ Icc a b) (hR : 0 < R)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ K = badCost a b R (rough_actual_bad_time_fiber h0 hSym).choose * ENNReal.ofReal (b-a) ∧ ∀ (ν₁ ν₂ : Measure RoughPin) (m₁ m₂ : Measure R3)
    [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    {A₁ A₂ : ℝ≥0∞} {δ : ℝ}, 0 < δ → δ ≤ 1 →
    let τ := (volume : Measure ℝ).restrict (Icc a b)
    (ν₁ ≤ A₁ • (τ.prod (m₁.prod (roughPinVelocityLaw R)))) →
    (ν₂ ≤ A₂ • (τ.prod (m₂.prod (roughPinVelocityLaw R)))) →
    ∀ (C : RoughBadParameters → RoughActualCut B a b)
      (bad : Set ((ℝ × PhasePoint) × RoughBadParameters)), MeasurableSet bad →
      (∀ y p, (p,y) ∈ bad → (p.1 ∈ Icc a b ∧ ∃ x : R3, x ≠ 0 ∧
          ‖fderiv ℝ (fun v => ((C y).parent v p.1).1) p.2.1 x‖ ≤ δ * ‖x‖) ∨
          ‖p.2.1‖ ≤ δ ∨ ‖p.2.2‖ ≤ δ) →
      (∀ y u, ∀ t ∈ interior (Icc a 0),
        ContinuousAt (fun r => B.spatial r ((C y).parent u r).1) t) →
      (∀ y u, ∀ t ∈ interior (Icc 0 b),
        ContinuousAt (fun r => B.spatial r ((C y).parent u r).1) t) →
      (ν₁.prod ν₂) (roughBadCutCoordinates ⁻¹' bad) ≤ A₁ * A₂ * K * ENNReal.ofReal δ := by
  obtain ⟨K,hK,hk,huse⟩ := bad_params (Y := RoughBadParameters) h0 hR hSym
  let τ := (volume : Measure ℝ).restrict (Icc a b)
  let vel := roughPinVelocityLaw R
  let : IsFiniteMeasure vel := ⟨(roughPinVelocityLaw_total hR).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨K * ENNReal.ofReal (b - a), ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top, by rw [hk], ?_⟩
  dsimp only

  intro ν₁ ν₂ m₁ m₂ _ _ A₁ A₂ δ hδ hδ1 h₁ h₂ C bad hb hsub hl hr
  have h := roughBadCutCoordinates_reference τ τ vel vel m₁ m₂
  have hm := Measure.prod_mono h₁ h₂
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] at hm
  have hlaw := Measure.le_iff'.mp (Measure.map_mono hm h.measurable) bad
  rw [Measure.map_apply h.measurable hb, Measure.map_smul _ h.measurable.aemeasurable,
    h.map_eq, Measure.smul_apply, smul_eq_mul] at hlaw
  have hf := huse C hδ hδ1 ((τ.prod m₁).prod m₂) bad hb hsub hl hr
  have htotal : ((τ.prod m₁).prod m₂) univ = ENNReal.ofReal (b - a) := by
    have h₁ : (τ.prod m₁) univ = τ univ := by
      rw [← univ_prod_univ, Measure.prod_prod, (show m₁ univ = 1 from measure_univ), mul_one]
    rw [← univ_prod_univ, Measure.prod_prod, h₁, (show m₂ univ = 1 from measure_univ), mul_one]
    simp [τ, Real.volume_Icc]
  rw [htotal] at hf
  exact hlaw.trans ((mul_le_mul' le_rfl hf).trans_eq (by ac_rfl))

theorem bad_frame (B : RoughSpatialField) (h0 : 0 ∈ Icc a b) {R : ℝ}
    (hR : 0 < R)
    (hSym : ∀ t ∈ Icc a b, ∀ z x y, ⟪B.spatial t z x,y⟫ = ⟪x,B.spatial t z y⟫)
    (hSpatialNeg : ∀ t ∈ interior (Icc a 0), ∀ x,
      ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hSpatialPos : ∀ t ∈ interior (Icc 0 b), ∀ x,
      ContinuousAt (Function.uncurry B.spatial) (t,x)) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ K = badCost a b R (rough_actual_bad_time_fiber h0 hSym).choose * ENNReal.ofReal (b-a) ∧
      ∀ (g₀ g₁ g₂ g₃ : ℝ → R3)
        (h₀ : IntegrableOn g₀ (Icc a b)) (h₁ : IntegrableOn g₁ (Icc a b))
        (h₂ : IntegrableOn g₂ (Icc a b)) (h₃ : IntegrableOn g₃ (Icc a b))
        (frame : PhasePoint × RoughPin)
        (ν₁ ν₂ : Measure RoughPin) (m₁ m₂ : Measure R3)
        [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
        {A₁ A₂ : ℝ≥0∞} {δ : ℝ}, 0 < δ → δ ≤ 1 →
      let τ := (volume : Measure ℝ).restrict (Icc a b)
      ν₁ ≤ A₁ • (τ.prod (m₁.prod (roughPinVelocityLaw R))) →
      ν₂ ≤ A₂ • (τ.prod (m₂.prod (roughPinVelocityLaw R))) →
      let D := roughBadCutData (a := a) (b := b) B h0 g₀ g₁ g₂ g₃ h₀ h₁ h₂ h₃
      (ν₁.prod ν₂) ((fun p => (frame,roughBadCutCoordinates p)) ⁻¹' D.badCut B δ) ≤
        A₁ * A₂ * K * ENNReal.ofReal δ := by
  obtain ⟨K,hK,hk,huse⟩ := bad_pins h0 hR hSym
  refine ⟨K,hK,hk,?_⟩
  intro g₀ g₁ g₂ g₃ h₀ h₁ h₂ h₃ frame ν₁ ν₂ m₁ m₂ _ _ A₁ A₂ δ hδ hδ1 τ hν₁ hν₂ D
  let C (y : RoughBadParameters) := D.actual B (frame,0,y)
  let E := (fun p => (frame,p)) ⁻¹' D.badCut B δ
  have hm : MeasurableSet E := (measurable_const.prodMk measurable_id) (D.badCut_measurable B δ)
  apply huse ν₁ ν₂ m₁ m₂ hδ hδ1 hν₁ hν₂ C E hm
  · intro y p hp
    rcases hp with h | h | h
    · left
      refine ⟨h.1,?_⟩
      have ht : D.t₂ (frame,p.1,y) = (⟨p.1,h.1⟩ : Icc a b) :=
        projIcc_of_mem (h0.1.trans h0.2) h.1
      have hh := h.2
      change ∃ x : R3, x ≠ 0 ∧
        ‖fderiv ℝ (fun u => ((D.actual B (frame,p.1,y)).parent u (D.t₂ (frame,p.1,y))).1)
          p.2.1 x‖ ≤ δ * ‖x‖ at hh
      rwa [ht] at hh
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro y u t ht
    have ht' : t ∈ interior (Icc a b) :=
      interior_mono (Icc_subset_Icc_right h0.2) ht
    have hC : ContinuousAt (fun r => ((C y).parent u r).1) t :=
      (((B.flow (C y).bridgeTime_mem (C y).bridgeForce_int).continuousOn
        ((C y).bridgePhase u)) _ (interior_subset ht')).continuousAt
        (mem_interior_iff_mem_nhds.mp ht') |>.fst
    exact (hSpatialNeg t ht (((C y).parent u t).1)).comp₂ continuousAt_id hC
  · intro y u t ht
    have ht' : t ∈ interior (Icc a b) :=
      interior_mono (Icc_subset_Icc_left h0.1) ht
    have hC : ContinuousAt (fun r => ((C y).parent u r).1) t :=
      (((B.flow (C y).bridgeTime_mem (C y).bridgeForce_int).continuousOn
        ((C y).bridgePhase u)) _ (interior_subset ht')).continuousAt
        (mem_interior_iff_mem_nhds.mp ht') |>.fst
    exact (hSpatialPos t ht (((C y).parent u t).1)).comp₂ continuousAt_id hC

end
end NewtonI.Rough

