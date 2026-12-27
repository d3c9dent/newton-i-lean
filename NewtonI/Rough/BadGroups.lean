import NewtonI.Rough.ActualBad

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
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}


variable {Rest : Type*} [Fintype Rest] {n : ℕ} (L : RoughCutLayout n Rest U hU root)
variable {a b : ℝ} (B : RoughSpatialField) (g : RoughVertexForces V a b)
variable (h0 : 0 ∈ Icc a b) (z : PhasePoint)

noncomputable def badGroup {G : Type*} (group : Fin (n+1) → G) (δ : ℝ) (j : G) :
    Set (V → RoughPin) :=
  {p | ∃ i, group i = j ∧ roughReadRawPairs L.index p ∈ L.badTest B g h0 z δ i}

set_option maxHeartbeats 2200000 in
/-- Select one original bad pair in each retained group. The bound
pays the finite number of such selections and the original unused
pin masses. -/
theorem cut_groups {G : Type*} [DecidableEq G]
    (group : Fin (n+1) → G) (J : Finset G) (hJ : 0 < J.card)
    (hfive : ∀ j ∈ J, Fintype.card {i : Fin (n+1) // group i = j} ≤ 5)
    {R : ℝ} (hR : 0 < R)
    (hSym : ∀ t ∈ Icc a b, ∀ z x y, ⟪B.spatial t z x,y⟫ = ⟪x,B.spatial t z y⟫)
    (hSpatialNeg : ∀ t ∈ interior (Icc a 0), ∀ x,
      ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hSpatialPos : ∀ t ∈ interior (Icc 0 b), ∀ x,
      ContinuousAt (Function.uncurry B.spatial) (t,x))
    (ν : V → Measure RoughPin) [∀ v, IsFiniteMeasure (ν v)]
    (m₁ m₂ : Fin (n+1) → Measure R3) [∀ i, IsProbabilityMeasure (m₁ i)]
    [∀ i, IsProbabilityMeasure (m₂ i)] (A₁ A₂ M : ℝ≥0∞) (hM : 1 ≤ M)
    (hν : ∀ v, ν v univ ≤ M) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hν₁ : ∀ i, ν (L.index (.inl (.inl i))) ≤ A₁ •
      (((volume : Measure ℝ).restrict (Icc a b)).prod ((m₁ i).prod (roughPinVelocityLaw R))))
    (hν₂ : ∀ i, ν (L.index (.inl (.inr i))) ≤ A₂ •
      (((volume : Measure ℝ).restrict (Icc a b)).prod ((m₂ i).prod (roughPinVelocityLaw R)))) :
    let K := Classical.choose (bad_frame B h0 hR hSym hSpatialNeg hSpatialPos)
    Measure.pi ν {p | ∀ j ∈ J, p ∈ L.badGroup B g h0 z group δ j} ≤
      (5 : ℝ≥0∞) ^ J.card * ((A₁ * A₂ * K * ENNReal.ofReal δ) ^ J.card * M ^ Fintype.card V) := by
  classical
  intro K
  let P := (j : J) → {i : Fin (n+1) // group i = j.val}
  let A (i : Fin (n+1)) := roughReadRawPairs L.index ⁻¹' L.badTest B g h0 z δ i
  let E (p : P) := ⋂ j : J, A (p j).val
  have hcover : {p | ∀ j ∈ J, p ∈ L.badGroup B g h0 z group δ j} ⊆ ⋃ s : P, E s := by
    intro p hp
    have hex (j : J) : ∃ i : {i : Fin (n+1) // group i = j.val}, p ∈ A i.val := by
      obtain ⟨i,hi,hp⟩ := hp j.val j.property
      exact ⟨⟨i,hi⟩,hp⟩
    choose f hf using hex
    exact mem_iUnion.mpr ⟨f, mem_iInter.mpr hf⟩
  have hc : Fintype.card P ≤ 5 ^ J.card := by
    rw [Fintype.card_pi]
    calc
      _ ≤ ∏ _j : J, 5 := Finset.prod_le_prod' (fun j _ => hfive j j.property)
      _ = _ := by simp
  let cost := (A₁ * A₂ * K * ENNReal.ofReal δ) ^ J.card * M ^ Fintype.card V
  suffices hE : ∀ p : P, Measure.pi ν (E p) ≤ cost by
    refine (measure_mono hcover).trans ((measure_iUnion_le E).trans ?_)
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _p : P, cost := Finset.sum_le_sum (fun p _ => hE p)
      _ = (Fintype.card P : ℝ≥0∞) * cost := by simp [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul' (by exact_mod_cast hc) le_rfl
  intro p
  let f (j : J) := (p j).val
  have hi : Function.Injective f := fun j j' h =>
    Subtype.ext ((p j).property.symm.trans ((congrArg group h).trans (p j').property))
  let S := Finset.univ.image f
  have hS : S.card = J.card := by
    rw [Finset.card_image_of_injective _ hi]
    simp
  let m := J.card - 1
  have hm : m + 1 = J.card := Nat.sub_add_cancel hJ
  let e := S.orderEmbOfFin (hS.trans hm.symm)
  obtain ⟨R',iR',L',hL'⟩ := L.restrictSlots e
  have hfirst (i : Fin (m+1)) : L'.index (.inl (.inl i)) = L.index (.inl (.inl (e i))) := by
    rw [L'.first_eq,L.first_eq,hL']
  have hsecond (i : Fin (m+1)) : L'.index (.inl (.inr i)) = L.index (.inl (.inr (e i))) := by
    rw [L'.second_eq,L.second_eq,hL']
  have hsub : E p ⊆ roughReadRawPairs L'.index ⁻¹' (⋂ i, L'.badTest B g h0 z δ i) := by
    intro x hx
    apply mem_iInter.mpr
    intro i
    change x ∈ roughReadRawPairs L'.index ⁻¹' L'.badTest B g h0 z δ i
    rw [L.badTest_eq_of_cut_eq B g h0 z L' (e i) i (hL' i) δ]
    have he := S.orderEmbOfFin_mem (hS.trans hm.symm) i
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
    rw [← hj]
    exact mem_iInter.mp hx j
  refine (measure_mono hsub).trans ((cut_bad L' B g h0 z hR hSym hSpatialNeg hSpatialPos
    ν (fun i => m₁ (e i)) (fun i => m₂ (e i)) (fun _ => A₁) (fun _ => A₂) hδ hδ1
    (fun i => by simpa only [hfirst] using hν₁ (e i))
    (fun i => by simpa only [hsecond] using hν₂ (e i))).trans ?_)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,hm]
  apply mul_le_mul' le_rfl
  calc
    _ ≤ ∏ _j : R', M := Finset.prod_le_prod' (fun _ _ => hν _)
    _ = M ^ Fintype.card R' := by simp
    _ ≤ _ := pow_le_pow_right₀ hM (Fintype.card_le_of_injective
      (fun j : R' => L'.index (.inr j)) (fun _ _ h => Sum.inr.inj (L'.index.injective h)))


end
end NewtonI.Rough
