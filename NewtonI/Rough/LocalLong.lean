import NewtonI.Rough.FixedChord

open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal NNReal Interval Topology Sym2 RealInnerProductSpace Classical
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Rough
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

open CoulombR3.Section2.RoughCutLayout
universe u

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The fixed-pin single-chord integral with eight exterior edges.
The cut pair is chosen from the chord and its remaining ordinary
marginals. The only encounter test is the original endpoint hit. -/
theorem fixed_chord
    {V : Type u} [Fintype V] [DecidableEq V] (U : SimpleGraph V) (hU : U.IsTree)
    [DecidableRel U.Adj] (root v w : V)
    (hSpan : ∀ x, x ∈ (treePath U hU root v).support ∨ x ∈ (treePath U hU root w).support)
    (hard : SimpleGraph V) (matching : ∀ {v x y : V}, hard.Adj v x → hard.Adj v y → x = y)
    {a b : ℝ} (B : RoughSpatialField) (g : (V → RoughPin) → RoughVertexForces V a b)
    (h0 : 0 ∈ Icc a b) (z : PhasePoint)
    {R δ T η C : ℝ}
    (hSym : ∀ t ∈ Icc a b, ∀ z x y, ⟪B.spatial t z x, y⟫ = ⟪x, B.spatial t z y⟫)
    (hSpatialNeg : ∀ t ∈ interior (Icc a 0), ∀ x,
      ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hSpatialPos : ∀ t ∈ interior (Icc 0 b), ∀ x,
      ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hTb : T ≤ b) (hT : 0 ≤ T) (hη : 0 < η) (hC : 0 ≤ C)
    (ν : V → Measure RoughPin) [∀ x, IsFiniteMeasure (ν x)]
    (free : V → Prop) [DecidablePred free] (fixed : {x // ¬ free x} → RoughPin)
    (hclosed : ∀ x, ¬ free x → ∀ y ∈ (treePath U hU root x).support, ¬ free y)
    (hcount : 8 ≤ (treePath U hU v w).edges.countP (roughExteriorEdge free))
    (m : V → Measure R3) [∀ x, IsProbabilityMeasure (m x)]
    (A : ℝ) (hA : 0 ≤ A)
    (hν : ∀ {x} (hx : 0 < U.dist root x),
      ¬ hard.Adj (treeParent U hU root x hx) x → free x →
      ν x ≤ ENNReal.ofReal A •
        (((volume : Measure ℝ).restrict (Icc a b)).prod ((m x).prod (roughPinVelocityLaw R))))
    {Q : Set PhasePoint} (hQ : MeasurableSet Q) (hQfin : (volume : Measure PhasePoint) Q < ⊤)
    {E : Set (V → RoughPin)} (hE : MeasurableSet E)
    (locality : ∀ p q, (∀ x (hx : 0 < U.dist root x),
      hard.Adj (treeParent U hU root x hx) x → p x = q x) → g p = g q)
    (M : ℝ≥0∞) (hM : 1 ≤ M) (hm : ∀ x, ν x univ ≤ M)
    (hSupport : ∀ p ∈ E, ∀ x, free x → (p x).1 ∈ Icc a b ∧ ‖(p x).2.2‖ ≤ R ∧
      (roughArrayForest U hU root (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x ∈ Q)
    (hDynamics : ∀ p ∈ E,
      let trajectory := fun x (t : Icc a b) => B.transport ((g p).integrable x) ⟨0,h0⟩
        ((roughArrayForest U hU root (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x) t
      (∀ x t, ‖(trajectory x t).2‖ ≤ C) ∧
      ∃ t : Icc 0 T, let t' : Icc a b := ⟨t,h0.1.trans t.property.1,t.property.2.trans hTb⟩
        ‖(trajectory v t').1 - (trajectory w t').1‖ ≤ η) :
    let K := (bad_frame B h0 hR hSym hSpatialNeg hSpatialPos).choose
    let W := RoughGoodCutData.phaseWeight B (a := a) (b := b) R δ (A * A)
    let G := ENNReal.ofReal ((T + η) * (1 + 2 * C) ^ 3 * C ^ 3 * unitBallVolumeR3 ^ 2 * η ^ 2)
    Measure.pi (fun x : Subtype free => ν x) (roughPinSection free fixed E) ≤
      (ENNReal.ofReal A * ENNReal.ofReal A * K * ENNReal.ofReal δ +
        W * G * ENNReal.ofReal (b-a) ^ 2) * M ^ Fintype.card V * M ^ Fintype.card V := by
  classical
  intro K W G
  let ordinary (x : V) := ∀ hx : 0 < U.dist root x,
    ¬ hard.Adj (treeParent U hU root x hx) x
  have ho {x : V} (hx : 0 < U.dist root x)
      (hn : ¬ hard.Adj (treeParent U hU root x hx) x) (_ : free x) : ordinary x := fun _ => hn
  have hloc (p q : V → RoughPin) (he : ∀ x, ¬ ordinary x → p x = q x) : g p = g q := by
    exact locality p q (fun x hx ha => he x (fun ho => ho hx ha))
  let D := ENNReal.ofReal A * ENNReal.ofReal A * K * ENNReal.ofReal δ +
    W * G * ENNReal.ofReal (b-a) ^ 2
  let μ (x : V) := if h : free x then ν x else Measure.dirac (fixed ⟨x,h⟩)
  haveI : ∀ x, IsFiniteMeasure (μ x) := fun x => by
    unfold μ
    split <;> infer_instance
  have hμ x : μ x univ ≤ M := by
    unfold μ
    split
    · exact hm x
    · simpa using hM
  rw [← roughPi_apply_fixed ν free fixed hE]
  change Measure.pi μ E ≤ _
  rw [roughPi_apply_sections μ ordinary hE]
  let J := {x // ¬ ordinary x}
  let ξ := Measure.pi fun x : J => μ x
  have fiber (y : J → RoughPin) :
      Measure.pi (fun x : Subtype ordinary => μ x) (roughPinSection ordinary y E) ≤
        D * M ^ Fintype.card V := by
    let pin (x : V) : RoughPin := if h : ordinary x then (0,0,0) else y ⟨x,h⟩
    let F := E ∩ ⋂ x : J, {p : V → RoughPin | p x = y x}
    have hF : MeasurableSet F := hE.inter (MeasurableSet.iInter fun x =>
      (measurable_pi_apply (x : V) : Measurable (fun p : V → RoughPin => p x)) (measurableSet_singleton (y x)))
    have hg (p : V → RoughPin) (hp : p ∈ F) : g p = g pin := by
      apply hloc
      intro x hx
      simpa only [pin,dif_neg hx] using
        (show p x = y ⟨x,hx⟩ from mem_iInter.mp hp.2 ⟨x,hx⟩)
    let ρ (x : V) := if h : ordinary x then μ x else Measure.dirac (y ⟨x,h⟩)
    haveI : ∀ x, IsFiniteMeasure (ρ x) := fun x => by
      unfold ρ
      split <;> infer_instance
    have hρ x : ρ x univ ≤ M := by
      unfold ρ
      split
      · exact hμ x
      · simpa using hM
    have hsub : roughPinSection ordinary y E ⊆ roughPinSection ordinary y F := by
      intro u hu
      refine ⟨hu,mem_iInter.mpr fun x => ?_⟩
      let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => RoughPin) ordinary
      exact congrArg (fun pair : (Subtype ordinary → RoughPin) × (J → RoughPin) =>
        pair.2 x) (e.apply_symm_apply (u,y))
    refine (measure_mono hsub).trans ?_
    rw [← roughPi_apply_fixed μ ordinary y hF]
    let prescribed (x : {v // ¬ free v}) :=
      if h : ordinary x.val then fixed x else y ⟨x.val,h⟩
    have hρfix : (fun x => if h : free x then ρ x else Measure.dirac (prescribed ⟨x,h⟩)) = ρ := by
      funext x
      by_cases hf : free x
      · simp [hf]
      · by_cases hx : ordinary x <;> simp [hf,ρ,hx,μ,prescribed]
    have eq := roughPi_apply_fixed ρ free prescribed hF
    rw [hρfix] at eq
    change Measure.pi ρ F ≤ _
    rw [eq]
    have hden : ∀ {x} (hx : 0 < U.dist root x),
        ¬ hard.Adj (treeParent U hU root x hx) x → free x →
        ρ x ≤ ENNReal.ofReal A •
          (((volume : Measure ℝ).restrict (Icc a b)).prod ((m x).prod (roughPinVelocityLaw R))) := by
      intro x hx hn hf
      simpa only [ρ,μ,dif_pos (ho hx hn hf),dif_pos hf] using hν hx hn hf
    obtain ⟨Rest,hRest,L,K',_,hEq,hb⟩ := eight_exterior U hU root v w
      hSpan hard matching B (g pin) h0 z hSym hSpatialNeg hSpatialPos hR hδ hδ1 hTb hT hη hC
      ρ free prescribed hclosed hcount m A hA hden hQ hQfin hF
      (fun p hp => by rw [← hg p hp]; exact hSupport p hp.1)
      (fun p hp => by rw [← hg p hp]; exact hDynamics p hp.1)
    rw [hEq] at hb
    refine hb.trans (mul_le_mul' le_rfl ?_)
    have hcard : Fintype.card Rest ≤ Fintype.card V :=
      Fintype.card_le_of_injective (fun x : Rest => L.index (.inr x))
        (fun _ _ h => Sum.inr.inj (L.index.injective h))
    refine le_trans (Finset.prod_le_prod' (g := fun _ => M) ?_) ?_
    · intro x _
      split
      · exact hρ _
      · exact hM
    · rw [Finset.prod_const,Finset.card_univ]
      exact pow_le_pow_right₀ hM hcard
  calc
    _ ≤ ∫⁻ _y, D * M ^ Fintype.card V ∂ξ := lintegral_mono fiber
    _ ≤ _ := by
      rw [lintegral_const]
      apply mul_le_mul' le_rfl
      unfold ξ
      rw [Measure.pi_univ]
      refine (Finset.prod_le_prod' (fun x _ => hμ x.val)).trans ?_
      rw [Finset.prod_const,Finset.card_univ]
      exact pow_le_pow_right₀ hM (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
end
end NewtonI.Rough
