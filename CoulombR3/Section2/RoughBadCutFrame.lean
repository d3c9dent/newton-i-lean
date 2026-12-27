import CoulombR3.Section2.RoughCutRoots
import CoulombR3.Section2.RoughPinProduct

/-! Bad-time tests with the same cut data as the good-branch replacement. -/

open Set SimpleGraph MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace CoulombR3.Section2
open CoulombR3.Section1

variable {a b : ℝ}

abbrev RoughBadInput := (PhasePoint × RoughPin) × ℝ × RoughBadParameters

private noncomputable def roughBadUpstream (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    {g₀ : ℝ → R3} (h₀ : IntegrableOn g₀ (Icc a b)) (p : RoughBadInput) : PhasePoint :=
  B.transport h₀ ⟨0,h0⟩ p.1.1 (projIcc a b (h0.1.trans h0.2) p.2.2.1.1)

private theorem roughBadUpstream_measurable (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    {g₀ : ℝ → R3} (h₀ : IntegrableOn g₀ (Icc a b)) :
    Measurable (roughBadUpstream B h0 h₀) := by
  let f (p : RoughBadInput) : Icc a b × PhasePoint × Icc a b :=
    (⟨0,h0⟩, p.1.1, projIcc a b (h0.1.trans h0.2) p.2.2.1.1)
  have hh : Measurable (fun p : RoughBadInput => projIcc a b (h0.1.trans h0.2) p.2.2.1.1) :=
    continuous_projIcc.measurable.comp measurable_snd.snd.fst.fst
  have hf : Measurable f := measurable_const.prodMk
    ((measurable_fst.fst : Measurable (fun p : RoughBadInput => p.1.1)).prodMk hh)
  change Measurable ((fun q : Icc a b × PhasePoint × Icc a b =>
    B.transport h₀ q.1 q.2.1 q.2.2) ∘ f)
  exact (B.continuous_transport h₀).measurable.comp hf

/-- The frozen phase at time zero and the fixed hard bridge determine
the cut once the two ordinary offsets and first pin time are known. -/
noncomputable def roughBadCutData (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (g₀ g₁ g₂ g₃ : ℝ → R3)
    (h₀ : IntegrableOn g₀ (Icc a b)) (h₁ : IntegrableOn g₁ (Icc a b))
    (h₂ : IntegrableOn g₂ (Icc a b)) (h₃ : IntegrableOn g₃ (Icc a b)) :
    RoughGoodCutData a b RoughBadInput where
  t₁ := fun p => projIcc a b (h0.1.trans h0.2) p.2.2.1.1
  t₂ := fun p => projIcc a b (h0.1.trans h0.2) p.2.1
  bridge := fun p => projIcc a b (h0.1.trans h0.2) p.1.2.1
  upstream := roughBadUpstream B h0 h₀
  x₁ := fun p => p.2.2.1.2
  x₂ := fun p => p.2.2.2
  jump := fun p => p.1.2.2
  g₁ := g₁
  g₂ := g₂
  g₃ := g₃
  hg₁ := h₁
  hg₂ := h₂
  hg₃ := h₃
  ht₁ := continuous_projIcc.measurable.comp measurable_snd.snd.fst.fst
  ht₂ := continuous_projIcc.measurable.comp measurable_snd.fst
  hbridge := continuous_projIcc.measurable.comp measurable_fst.snd.fst
  hupstream := roughBadUpstream_measurable B h0 h₀
  hx₁ := measurable_snd.snd.fst.snd
  hx₂ := measurable_snd.snd.snd
  hjump := measurable_fst.snd.snd

namespace RoughGoodCutData

variable (B : RoughSpatialField)
variable (D : RoughGoodCutData a b RoughBadInput)

noncomputable def badCut (δ : ℝ) :
    Set ((PhasePoint × RoughPin) × ((ℝ × PhasePoint) × RoughBadParameters)) :=
  {p | (p.2.1.1 ∈ Icc a b ∧ ∃ x : R3, x ≠ 0 ∧
      ‖fderiv ℝ (fun u => D.parentPosition B ((p.1,p.2.1.1,p.2.2),u)) p.2.1.2.1 x‖ ≤
        δ * ‖x‖) ∨ ‖p.2.1.2.1‖ ≤ δ ∨ ‖p.2.1.2.2‖ ≤ δ}

theorem badCut_measurable (δ : ℝ) : MeasurableSet (D.badCut B δ) := by
  have hμ := D.response_measurable B
  have hargs : Measurable (fun p : (PhasePoint × RoughPin) × ((ℝ × PhasePoint) × RoughBadParameters) =>
      ((p.1,p.2.1.1,p.2.2),p.2.1.2.1)) :=
    (measurable_fst.prodMk (measurable_snd.fst.fst.prodMk measurable_snd.snd)).prodMk
      measurable_snd.fst.snd.fst
  exact (measurableSnd_fst_fst_Icc.inter
    ((hμ.comp hargs) (rough_badOperator_closed δ).measurableSet)).union
    ((measurableSet_le measurable_snd.fst.snd.fst.norm measurable_const).union
      (measurableSet_le measurable_snd.fst.snd.snd.norm measurable_const))
where
  measurableSnd_fst_fst_Icc :
      MeasurableSet {p : (PhasePoint × RoughPin) × ((ℝ × PhasePoint) × RoughBadParameters) |
        p.2.1.1 ∈ Icc a b} :=
    measurable_snd.fst.fst measurableSet_Icc

end RoughGoodCutData

set_option maxHeartbeats 1500000 in
/-- Freeze the upstream phase and bridge; integrate the actual bad
test against the two original ordinary pin laws. The constant is
uniform over the frozen phase and bridge. -/
theorem rough_bad_cut_frame_bound (B : RoughSpatialField) (h0 : 0 ∈ Icc a b) {R : ℝ}
    (hR : 0 < R)
    (hSym : ∀ t ∈ Icc a b, ∀ z x y, ⟪B.spatial t z x,y⟫ = ⟪x,B.spatial t z y⟫)
    (hSpatialNeg : ∀ t ∈ interior (Icc a 0), ∀ x,
      ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hSpatialPos : ∀ t ∈ interior (Icc 0 b), ∀ x,
      ContinuousAt (Function.uncurry B.spatial) (t,x)) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧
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
  obtain ⟨K,hK,huse⟩ := rough_actual_bad_pin_pair h0 hR hSym
  refine ⟨K,hK,?_⟩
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

end CoulombR3.Section2
