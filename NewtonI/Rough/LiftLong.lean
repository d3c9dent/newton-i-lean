import NewtonI.Rough.SmallLong

open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal NNReal Interval Topology Sym2 RealInnerProductSpace Classical
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Rough
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

universe u
open CoulombR3.Section2.RoughCutLayout
set_option maxHeartbeats 4000000 in
theorem lift_long {a b T R C A q : ℝ} (B : RoughSpatialField)
    (h0 : 0 ∈ Icc a b) (hTb : T ≤ b) (hT : 0 ≤ T) (hR : 0 < R)
    (hC : 0 < C) (hA : 1 ≤ A) (hq : 0 ≤ q)
    (hSym : ∀ t ∈ Icc a b, ∀ z x y, ⟪B.spatial t z x, y⟫ = ⟪x, B.spatial t z y⟫)
    (hNeg : ∀ t ∈ interior (Icc a 0), ∀ x, ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hPos : ∀ t ∈ interior (Icc 0 b), ∀ x, ContinuousAt (Function.uncurry B.spatial) (t,x))
    {Q : Set PhasePoint} (hQ : MeasurableSet Q) (hQfin : (volume : Measure PhasePoint) Q < ⊤) 
    {N Λ : ℝ} (room : Room N Λ B a b) (rΛ : R ≤ Λ) (cΛ : C ≤ Λ)
    (dΛ : A * Real.log N ^ q ≤ Λ) (qΛ : (volume Q).toReal ≤ Λ^30)
    (hhΛ : (rough_actual_bad_time_fiber h0 hSym).choose ≤ Λ) :
    let δ := roughDelta N
    let η := C * δ ^ (150 : ℝ)
    let D := A * Real.log N ^ q
    ∀ {X : Type u} [Fintype X] [DecidableEq X] (U : SimpleGraph X) (hU : U.IsTree)
      [DecidableRel U.Adj] (root v w : X),
    ∀ (hard : SimpleGraph X), (∀ {v x y : X}, hard.Adj v x → hard.Adj v y → x = y) →
    ∀ (g : (X → RoughPin) → RoughVertexForces X a b) (z : PhasePoint)
      (ν : X → Measure RoughPin) [∀ x, IsFiniteMeasure (ν x)]
      (free : X → Prop) [DecidablePred free],
    (∀ x, ¬ free x → ∀ y ∈ (treePath U hU root x).support, ¬ free y) →
    8 ≤ (treePath U hU v w).edges.countP (roughExteriorEdge free) →
    ∀ (m : X → Measure R3) [∀ x, IsProbabilityMeasure (m x)],
    (∀ x (hx : 0 < U.dist root x), ¬ hard.Adj (treeParent U hU root x hx) x → free x →
      ν x ≤ ENNReal.ofReal D •
        (((volume : Measure ℝ).restrict (Icc a b)).prod ((m x).prod (roughPinVelocityLaw R)))) →
    (∀ p q, (∀ x (hx : 0 < U.dist root x), hard.Adj (treeParent U hU root x hx) x → p x = q x) →
      g p = g q) →
    ∀ M : ℝ≥0∞, 1 ≤ M → (∀ x, ν x univ ≤ M) →
    ∀ E : Set (X → RoughPin), MeasurableSet E →
    (∀ p ∈ E, ∀ x, free x → (p x).1 ∈ Icc a b ∧ ‖(p x).2.2‖ ≤ R ∧
      (roughArrayForest U hU root (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x ∈ Q) →
    (∀ p ∈ E,
      let traj := fun x (t : Icc a b) => B.transport ((g p).integrable x) ⟨0,h0⟩
        ((roughArrayForest U hU root (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x) t
      (∀ x t, ‖(traj x t).2‖ ≤ C) ∧
      ∃ t : Icc 0 T, let t' : Icc a b := ⟨t,h0.1.trans t.property.1,t.property.2.trans hTb⟩
        ‖(traj v t').1 - (traj w t').1‖ ≤ η) →
    let J := M ^ Fintype.card X
    Measure.pi ν E ≤ 2 * ENNReal.ofReal (N ^ (-double)) * J * J * J * J := by
  classical
  intro δ η D X _ _ Dt ht _ rt l r H matchH g z ν _ outer _ closed count m _ hdom
    hforce M hM hν E hE hsup hdyn L
  let n := Fintype.card X
  let S : Finset X := insert rt {l,r}
  let free := fun x => x ∈ spanVerts Dt ht rt S
  let V := Subtype free
  let U := spanTree Dt ht rt S
  let hu := spanTree_isTree Dt ht rt S (Finset.mem_insert_self _ _)
  let root : V := ⟨rt,subset_spanVerts Dt ht rt S (Finset.mem_insert_self _ _)⟩
  let := Classical.decRel U.Adj
  let x₀ : V := ⟨l,subset_spanVerts Dt ht rt S (by simp [S])⟩
  let x₁ : V := ⟨r,subset_spanVerts Dt ht rt S (by simp [S])⟩
  let f : U →g Dt := ⟨Subtype.val,fun h => h⟩
  have map (x y : V) : (treePath U hu x y).map f = treePath Dt ht x.val y.val := by
    apply eq_treePath_of_isPath Dt ht
    apply Walk.isPath_of_length_eq_dist
    rw [Walk.length_map,treePath_length]
    exact spanTree_dist Dt ht rt S x y
  have mem (x y : V) : x ∈ (treePath U hu root y).support ↔
      x.val ∈ (treePath Dt ht rt y.val).support := by
    change _ ↔ x.val ∈ (treePath Dt ht root.val y.val).support
    rw [← map,Walk.support_map,List.mem_map]
    constructor
    · intro hx
      exact ⟨x,hx,rfl⟩
    · rintro ⟨w,hw,he⟩
      exact (show w = x from Subtype.ext he) ▸ hw
  have span : ∀ x : V, x ∈ (treePath U hu root x₀).support ∨
      x ∈ (treePath U hu root x₁).support := by
    intro x
    rw [mem,mem]
    obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp x.property
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hi
    have h := List.mem_toFinset.mp hx
    rcases hi with rfl|rfl|rfl
    · have hs := rough_treePath_convex Dt ht (treePath Dt ht i l).start_mem_support
        (treePath Dt ht i l).start_mem_support
      exact Or.inl (hs h)
    · exact Or.inl h
    · exact Or.inr h
  let active (x : V) := outer x.val
  have cl : ∀ x, ¬active x → ∀ y ∈ (treePath U hu root x).support, ¬active y :=
    fun x hx y hy => closed x.val hx y.val ((mem y x).mp hy)
  have cnt : 8 ≤ (treePath U hu x₀ x₁).edges.countP (roughExteriorEdge active) := by
    have eq : roughExteriorEdge outer ∘ Sym2.map f = roughExteriorEdge active := by
      funext e
      induction e using Sym2.ind with
      | _ x y =>
        simp [roughExteriorEdge,Function.comp,active,f,Sym2.mem_iff]
        change (decide (outer x.val) || decide (outer y.val)) = _
        by_cases hx : outer x.val <;> by_cases hy : outer y.val <;> simp [hx,hy]
    change 8 ≤ (treePath Dt ht x₀.val x₁.val).edges.countP (roughExteriorEdge outer) at count
    rwa [← map,Walk.edges_map,List.countP_map,eq] at count
  let K := H.induce {x | free x}
  have hadj : ∀ x y : V, U.Adj x y → Dt.Adj x.val y.val := fun _ _ h => h
  have dist : ∀ x : V, U.dist root x = Dt.dist root.val x.val :=
    spanTree_dist Dt ht rt S root
  have par := rough_emb_parent U hu root Dt ht Subtype.val hadj dist
  have card (s : X → Prop) [DecidablePred s] : Fintype.card (Subtype s) ≤ n :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hV : M ^ Fintype.card V ≤ L := pow_le_pow_right₀ hM (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
  rw [roughPi_apply_sections ν free hE]
  let cost := 2 * ENNReal.ofReal (N ^ (-double)) * L * L * L
  refine le_trans (lintegral_mono (g := fun _ => cost) ?_) ?_
  · intro fixed
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : X => RoughPin) free
    let read (p : V → RoughPin) := e.symm (p,fixed)
    have hread : Measurable read := e.symm.measurable.comp (measurable_id.prodMk measurable_const)
    have eq (p : V → RoughPin) (x : V) : read p x = p x :=
      congrArg (fun z : (V → RoughPin) × ({v // ¬ free v} → RoughPin) => z.1 x)
        (e.apply_symm_apply (p,fixed))
    have out (p : V → RoughPin) (x : {v // ¬ free v}) : read p x = fixed x :=
      congrArg (fun z : (V → RoughPin) × ({v // ¬ free v} → RoughPin) => z.2 x)
        (e.apply_symm_apply (p,fixed))
    let g' := fun p => roughPullForce (@Subtype.val X free) (g (read p))
    have phase p := rough_emb_phase U hu root Dt ht Subtype.val hadj dist (g (read p))
      B h0 z p (read p) (eq p)
    rw [show Subtype.fintype free = Finset.Subtype.fintype (spanVerts Dt ht rt S) from Subsingleton.elim _ _]
    refine le_trans (long_one.{u} B h0 hTb hT hR hC hA hq hSym hNeg hPos hQ hQfin
      room rΛ cΛ dΛ qΛ hhΛ U hu root x₀ x₁ span K (by intro v x y ha hb; exact Subtype.ext (matchH ha hb))
      g' z (fun x => ν x.val) active cl cnt (fun x => m x.val) ?_ ?_ M hM (fun x => hν x.val)
      (roughPinSection free fixed E) (hread hE) ?_ ?_) ?_
    · intro x hx hn hf
      apply hdom x.val (hx.trans_eq (dist x)) _ hf
      rw [← par x hx]
      exact hn
    · intro p q he
      apply congrArg (roughPullForce (@Subtype.val X free))
      apply hforce
      intro x hx hh
      by_cases hf : free x
      · let y : V := ⟨x,hf⟩
        have hy : 0 < U.dist root y := by rw [dist]; exact hx
        exact (eq p y).trans ((he y hy (by
          change H.Adj (treeParent U hu root y hy).val y.val
          rw [par]; exact hh)).trans (eq q y).symm)
      · exact (out p ⟨x,hf⟩).trans (out q ⟨x,hf⟩).symm
    · intro p hp x hx
      have h := hsup (read p) hp x.val hx
      rw [eq p x] at h
      exact ⟨h.1,h.2.1,(phase p x).symm ▸ h.2.2⟩
    · intro p hp
      have h := hdyn (read p) hp
      constructor
      · intro x t
        dsimp only [g']
        rw [phase p x]
        exact h.1 x.val t
      · obtain ⟨t,ht'⟩ := h.2
        refine ⟨t,?_⟩
        dsimp only [g']
        rw [phase p,phase p]
        exact ht'
    · unfold cost
      dsimp only
      gcongr
  · rw [lintegral_const,Measure.pi_univ]
    apply mul_le_mul_right
    refine le_trans (Finset.prod_le_prod' (fun x _ => hν x.val)) ?_
    rw [Finset.prod_const,Finset.card_univ]
    exact pow_le_pow_right₀ hM (card _)
end
end NewtonI.Rough
