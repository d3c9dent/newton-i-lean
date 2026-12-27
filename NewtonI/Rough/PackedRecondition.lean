import NewtonI.Rough.GoodGroups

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
lemma group_decay {N : ℝ} (h : 1 ≤ N) {r : ℕ} :
    (roughDelta N)^((r:ℝ)/2) ≤ N ^ (-double * r) := by
  rw [roughDelta,←Real.rpow_mul (zero_le_one.trans h)]
  apply Real.rpow_le_rpow_of_exponent_le h
  rw [double,roughD0_eq]
  linarith only [Nat.cast_nonneg (α:=ℝ) r]

lemma cycle_decay {N : ℝ} (h : 1 ≤ N) {r : ℕ} :
    (roughDelta N)^((2*r:ℝ)/3) ≤ N ^ (-double * r) := by
  rw [roughDelta,←Real.rpow_mul (zero_le_one.trans h)]
  apply Real.rpow_le_rpow_of_exponent_le h
  rw [double,roughD0_eq]
  linarith only [Nat.cast_nonneg (α:=ℝ) r]

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}

/-- Convert the two per-group costs in the actual packed integral to
the manuscript exponent, retaining the mass of all unused coordinates. -/
theorem packed_rate {N : ℝ} (hN : 1 ≤ N) {r m n : ℕ}
    {bad good weight mass integral : ℝ≥0∞}
    (hb : 5 * bad ≤ ENNReal.ofReal (roughDelta N ^ (1/2 : ℝ)))
    (hg : good * weight ^ 5 ≤ ENNReal.ofReal (roughDelta N ^ (1/2 : ℝ)))
    (hi : integral ≤ (2 : ℝ≥0∞)^m *
      (5^r * (bad^r * mass^n) + good^r * weight^(5*r) * mass^n) * mass^n) :
    integral ≤ (2 : ℝ≥0∞)^m *
      (2 * ENNReal.ofReal (N ^ (-double * r)) * mass^n) * mass^n := by
  have hn : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hd : 0 < roughDelta N := Real.rpow_pos_of_pos hn _
  have bound (x : ℝ≥0∞) (hx : x ≤ ENNReal.ofReal (roughDelta N ^ (1/2 : ℝ))) :
      x^r ≤ ENNReal.ofReal (N ^ (-double * r)) := by
    refine (pow_le_pow_left' hx r).trans ?_
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hd.le _),← Real.rpow_natCast,
      ← Real.rpow_mul hd.le,show (1/2 : ℝ) * r = (r : ℝ)/2 by ring]
    exact ENNReal.ofReal_le_ofReal (group_decay hN)
  refine hi.trans (mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl)
  rw [← mul_assoc,← mul_pow,pow_mul,← mul_pow,← add_mul,two_mul]
  exact mul_le_mul' (add_le_add (bound _ hb) (bound _ hg)) le_rfl


variable {Rest Rest' : Type*} [Fintype Rest] [Fintype Rest']
variable {n m k : ℕ} (L : RoughCutLayout n Rest U hU root)
variable {a b : ℝ} (B : RoughSpatialField) (g : (V → RoughPin) → RoughVertexForces V a b)
variable (h0 : 0 ∈ Icc a b) (z : PhasePoint)

set_option maxHeartbeats 2200000 in
theorem reconditioned {G : Type*} [DecidableEq G]
    (group : Fin (n+1) → G) (hsurj : Function.Surjective group) (groups : Finset G)
    {r : ℕ} (hr : 0 < r) (hr2 : 2 * r ≤ groups.card)
    (hfive : ∀ j ∈ groups, Fintype.card {i : Fin (n+1) // group i = j} ≤ 5)
    (centre opp : G → V) (level : G → ℕ)
    (hpos : ∀ j, 0 < level j) (hlevel : ∀ j, level j + 4 ≤ 32)
    (hrt : ∀ j, 32 < U.dist (centre j) root)
    (hc : ∀ i j, i ≠ j → 64 < U.dist (centre i) (centre j))
    (ho : ∀ i j, 32 < U.dist (centre i) (opp j))
    (hband : ∀ i v, v ∈ (L.cut i).segment.walk.support →
      level (group i) ≤ U.dist (centre (group i)) v ∧
      U.dist (centre (group i)) v ≤ level (group i) + 4)
    (hsep : ∀ (D : SimpleGraph V), D ≤ U → ∀ j,
      (∀ i, group i = j → ∃ e ∈ (L.cut i).segment.walk.edges, e ∉ D.edgeSet) →
      ∀ v, level j + 4 ≤ U.dist (centre j) v → ¬ D.Reachable (centre j) v)
    {R δ T η C W : ℝ}
    (hSym : ∀ t ∈ Icc a b, ∀ z x y, ⟪B.spatial t z x, y⟫ = ⟪x, B.spatial t z y⟫)
    (hSpatialNeg : ∀ t ∈ interior (Icc a 0), ∀ x,
      ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hSpatialPos : ∀ t ∈ interior (Icc 0 b), ∀ x,
      ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hTb : T ≤ b) (hT : 0 ≤ T) (hη : 0 < η) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (ν : V → Measure RoughPin) [∀ v, IsFiniteMeasure (ν v)]
    (m₁ m₂ : Fin (n+1) → Measure R3) [∀ i, IsProbabilityMeasure (m₁ i)]
    [∀ i, IsProbabilityMeasure (m₂ i)]
    (A₁ A₂ : ℝ) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (M : ℝ≥0∞) (hM : 1 ≤ M) (hν : ∀ v, ν v univ ≤ M)
    (hν₁ : ∀ i, ν (L.index (.inl (.inl i))) ≤ ENNReal.ofReal A₁ •
      (((volume : Measure ℝ).restrict (Icc a b)).prod ((m₁ i).prod (roughPinVelocityLaw R))))
    (hν₂ : ∀ i, ν (L.index (.inl (.inr i))) ≤ ENNReal.ofReal A₂ •
      (((volume : Measure ℝ).restrict (Icc a b)).prod ((m₂ i).prod (roughPinVelocityLaw R))))
    {Q : Set PhasePoint} (hQ : MeasurableSet Q) (hQfin : (volume : Measure PhasePoint) Q < ⊤)
    {E : Set (V → RoughPin)}
    (hE : MeasurableSet E)
    (ordinary : V → Prop) [DecidablePred ordinary]
    (hfirst : ∀ i, ordinary (L.index (.inl (.inl i))))
    (hsecond : ∀ i, ordinary (L.index (.inl (.inr i))))
    (hlocal : ∀ p q, (∀ x, ¬ ordinary x → p x = q x) → g p = g q)
    (hHit : ∀ p ∈ E, ∀ j ∈ groups, p ∈
      L.originalEndpointHit B (g p) h0 z (η := η) (C := C) (W := W) hTb (centre j) (opp j))
    (hSupport : ∀ p ∈ E, ∀ i,
      let s := roughReadRawPairs L.index p
      (s.1 i).2.1 ∈ Icc a b ∧ ‖(s.1 i).1.2.2‖ ≤ R ∧
      (L.originalCut B (g p) h0 z (cells s) i).cut
        (projIcc a b (h0.1.trans h0.2) (s.1 i).2.1).property
        ((s.1 i).1.2.2,(s.1 i).2.2.2) ∈ Q) :
    let Kbad := Classical.choose (bad_frame B h0 hR hSym hSpatialNeg hSpatialPos)
    let w := RoughGoodCutData.phaseWeight B (a := a) (b := b) R δ (A₁ * A₂)
    let K := ENNReal.ofReal ((T + η) * (1 + 2 * W) ^ 3 * C ^ 3 * unitBallVolumeR3 ^ 2 * η ^ 2)
    let μQ := (volume : Measure PhasePoint) Q
    let τ := ENNReal.ofReal (b-a) ^ 2
    let bad := (5 : ℝ≥0∞) ^ r *
      ((ENNReal.ofReal A₁ * ENNReal.ofReal A₂ * Kbad * ENNReal.ofReal δ) ^ r * M ^ Fintype.card V)
    let good := K ^ r * (max 1 w * max 1 μQ * max 1 τ) ^ (5 * r) * M ^ Fintype.card V
    ∀ N : ℝ, 1 ≤ N →
    5 * (ENNReal.ofReal A₁ * ENNReal.ofReal A₂ * Kbad * ENNReal.ofReal δ) ≤
      ENNReal.ofReal (roughDelta N ^ (1/2 : ℝ)) →
    K * (max 1 w * max 1 μQ * max 1 τ)^5 ≤ ENNReal.ofReal (roughDelta N ^ (1/2 : ℝ)) →
    Measure.pi ν E ≤ (2 : ℝ≥0∞)^groups.card *
      (2 * ENNReal.ofReal (N ^ (-double * r)) * M ^ Fintype.card V) * M ^ Fintype.card V := by
  classical
  intro Kbad w K μQ τ bad good N hN hb hgCost
  refine packed_rate hN hb hgCost ?_
  let D := (2 : ℝ≥0∞) ^ groups.card * (bad + good)
  let J := {x // ¬ ordinary x}
  let ξ := Measure.pi fun x : J => ν x
  rw [roughPi_apply_sections ν ordinary hE]
  have fiber (y : J → RoughPin) :
      Measure.pi (fun x : Subtype ordinary => ν x) (roughPinSection ordinary y E) ≤ D := by
    let pin (x : V) : RoughPin := if h : ordinary x then (0,0,0) else y ⟨x,h⟩
    let F := E ∩ ⋂ x : J, {p : V → RoughPin | p x = y x}
    have hF : MeasurableSet F := hE.inter (MeasurableSet.iInter fun x =>
      (measurable_pi_apply (x : V) : Measurable (fun p : V → RoughPin => p x))
        (measurableSet_singleton (y x)))
    have hg (p : V → RoughPin) (hp : p ∈ F) : g p = g pin := by
      apply hlocal
      intro x hx
      simpa only [pin,dif_neg hx] using
        (show p x = y ⟨x,hx⟩ from mem_iInter.mp hp.2 ⟨x,hx⟩)
    let ρ (x : V) := if h : ordinary x then ν x else Measure.dirac (y ⟨x,h⟩)
    haveI : ∀ x, IsFiniteMeasure (ρ x) := fun x => by
      unfold ρ
      split <;> infer_instance
    have hρ x : ρ x univ ≤ M := by
      unfold ρ
      split
      · exact hν x
      · simpa using hM
    have hsub : roughPinSection ordinary y E ⊆ roughPinSection ordinary y F := by
      intro u hu
      refine ⟨hu,mem_iInter.mpr fun x => ?_⟩
      let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => RoughPin) ordinary
      exact congrArg (fun pair : (Subtype ordinary → RoughPin) × (J → RoughPin) =>
        pair.2 x) (e.apply_symm_apply (u,y))
    refine (measure_mono hsub).trans ?_
    rw [← roughPi_apply_fixed ν ordinary y hF]
    exact cut_packed L B (g pin) h0 z group hsurj groups hr hr2 hfive
      centre opp level hpos hlevel hrt hc ho hband hsep hSym hSpatialNeg hSpatialPos
      hR hδ hδ1 hTb hT hη hC hW ρ m₁ m₂ A₁ A₂ hA₁ hA₂ M hM hρ
      (fun i => by simpa only [ρ,dif_pos (hfirst i)] using hν₁ i)
      (fun i => by simpa only [ρ,dif_pos (hsecond i)] using hν₂ i)
      hQ hQfin (E := F) (fun p hp => by rw [← hg p hp]; exact hHit p hp.1)
      (fun p hp => by rw [← hg p hp]; exact hSupport p hp.1)
  calc
    _ ≤ ∫⁻ _y, D ∂ξ := lintegral_mono fiber
    _ ≤ _ := by
      rw [lintegral_const]
      apply mul_le_mul' le_rfl
      unfold ξ
      rw [Measure.pi_univ]
      refine (Finset.prod_le_prod' (fun x _ => hν x.val)).trans ?_
      rw [Finset.prod_const,Finset.card_univ]
      exact pow_le_pow_right₀ hM (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)


end
end NewtonI.Rough
