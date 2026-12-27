import NewtonI.Rough.FixedExterior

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
theorem eight_exterior
    {V : Type u} [Fintype V] [DecidableEq V] (U : SimpleGraph V) (hU : U.IsTree)
    [DecidableRel U.Adj] (root v w : V)
    (hSpan : ∀ x, x ∈ (treePath U hU root v).support ∨ x ∈ (treePath U hU root w).support)
    (hard : SimpleGraph V) (matching : ∀ {v x y : V}, hard.Adj v x → hard.Adj v y → x = y)
    {a b : ℝ} (B : RoughSpatialField) (g : RoughVertexForces V a b)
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
    (hSupport : ∀ p ∈ E, ∀ x, free x → (p x).1 ∈ Icc a b ∧ ‖(p x).2.2‖ ≤ R ∧
      (roughArrayForest U hU root g h0 ∅ p).vertexPhase B h0 (fun _ => z) x ∈ Q)
    (hDynamics : ∀ p ∈ E,
      let trajectory := fun x (t : Icc a b) => B.transport (g.integrable x) ⟨0,h0⟩
        ((roughArrayForest U hU root g h0 ∅ p).vertexPhase B h0 (fun _ => z) x) t
      (∀ x t, ‖(trajectory x t).2‖ ≤ C) ∧
      ∃ t : Icc 0 T, let t' : Icc a b := ⟨t,h0.1.trans t.property.1,t.property.2.trans hTb⟩
        ‖(trajectory v t').1 - (trajectory w t').1‖ ≤ η) :
    ∃ (Rest : Type u) (_ : Fintype Rest) (L : RoughCutLayout 0 Rest U hU root) (K : ℝ≥0∞),
      K < ⊤ ∧ K = (bad_frame B h0 hR hSym hSpatialNeg hSpatialPos).choose ∧
      let W := RoughGoodCutData.phaseWeight B (a := a) (b := b) R δ (A * A)
      let G := ENNReal.ofReal ((T + η) * (1 + 2 * C) ^ 3 * C ^ 3 * unitBallVolumeR3 ^ 2 * η ^ 2)
      Measure.pi (fun x : Subtype free => ν x) (roughPinSection free fixed E) ≤
        (ENNReal.ofReal A * ENNReal.ofReal A * K * ENNReal.ofReal δ +
          W * G * ENNReal.ofReal (b-a) ^ 2) *
        ∏ x : Rest, if free (L.index (.inr x)) then ν (L.index (.inr x)) univ else 1 := by
  classical
  obtain ⟨S,i,j,hEnd,hFree,hChord,hi,hj,hij,hgap⟩ :=
    rough_chord_exterior_pairs (root := root) (hU := hU) v w free hclosed hcount hard matching
  have hfar : 4 < U.dist v w := by
    have h := hcount.trans List.countP_le_length
    rw [Walk.length_edges,treePath_length] at h
    omega
  have hDensity (l : Fin 4) (hl : ¬ hard.Adj (S.walk.getVert l) (S.child l)) :
      ν (S.child l) ≤ ENNReal.ofReal A •
        (((volume : Measure ℝ).restrict (Icc a b)).prod
          ((m (S.child l)).prod (roughPinVelocityLaw R))) := by
    have hdepth : 0 < U.dist root (S.child l) := by
      change 0 < U.dist root (S.walk.getVert (l.val+1))
      rw [S.walk_root_depth (by have := l.isLt; omega)]
      omega
    have hpar : treeParent U hU root (S.child l) hdepth = S.walk.getVert l := by
      apply (exists_unique_treeParent U hU root (S.child l) hdepth).unique
        (treeParent_spec U hU root (S.child l) hdepth)
      refine ⟨(S.walk.adj_getVert_succ (i := l.val) (S.length_eq.symm ▸ l.isLt)).symm,?_⟩
      change _ = U.dist root (S.walk.getVert (l.val+1))
      rw [S.walk_root_depth (by have := l.isLt; omega),
        S.walk_root_depth (by have := l.isLt; omega)]
      omega
    exact hν hdepth (hpar.symm ▸ hl) (hFree l)
  have hPairSupport p (hp : p ∈ E) :
      (p (S.child j)).1 ∈ Icc a b ∧ ‖(p (S.child i)).2.2‖ ≤ R ∧
      (roughArrayForest U hU root g h0 ∅ p).vertexPhase B h0 (fun _ => z) (S.child j) ∈ Q :=
    ⟨(hSupport p hp _ (hFree j)).1,(hSupport p hp _ (hFree i)).2.1,
      (hSupport p hp _ (hFree j)).2.2⟩
  have run (opp : V) (span : ∀ x, x ∈ (treePath U hU root S.last).support ∨
        x ∈ (treePath U hU root opp).support)
      (chord : S.walk.edges ⊆ (treePath U hU S.last opp).edges)
      (far : 4 < U.dist opp S.last)
      (dynamics : ∀ p ∈ E,
        let trajectory := fun x (t : Icc a b) => B.transport (g.integrable x) ⟨0,h0⟩
          ((roughArrayForest U hU root g h0 ∅ p).vertexPhase B h0 (fun _ => z) x) t
        (∀ x t, ‖(trajectory x t).2‖ ≤ C) ∧
        ∃ t : Icc 0 T, let t' : Icc a b := ⟨t,h0.1.trans t.property.1,t.property.2.trans hTb⟩
          ‖(trajectory S.last t').1 - (trajectory opp t').1‖ ≤ η) := by
    have hdeg k (hk : i.val < k) (hle : k ≤ j.val) : U.degree (S.walk.getVert k) = 2 :=
      rough_exterior_interior_degree S span chord (by omega) (by have := j.isLt; omega)
    exact exterior_section S i j chord far hij hgap hdeg B g h0 z
      hSym hSpatialNeg hSpatialPos hR hδ hδ1 hTb hT hη hC ν free fixed (hFree i) (hFree j)
      (m (S.child i)) (m (S.child j)) A A hA hA (hDensity i hi) (hDensity j hj) hQ hQfin
      hE hPairSupport dynamics
  let dynamics (x y : V) := ∀ p ∈ E,
    let trajectory := fun x (t : Icc a b) => B.transport (g.integrable x) ⟨0,h0⟩
      ((roughArrayForest U hU root g h0 ∅ p).vertexPhase B h0 (fun _ => z) x) t
    (∀ x t, ‖(trajectory x t).2‖ ≤ C) ∧
    ∃ t : Icc 0 T, let t' : Icc a b := ⟨t,h0.1.trans t.property.1,t.property.2.trans hTb⟩
      ‖(trajectory x t').1 - (trajectory y t').1‖ ≤ η
  have spanV (x : V) : (v = S.last) →
      x ∈ (treePath U hU root S.last).support ∨ x ∈ (treePath U hU root w).support :=
    fun h => (hSpan x).imp (fun hx => (congrArg (fun y => x ∈ (treePath U hU root y).support) h).mp hx) id
  have spanW (x : V) : (w = S.last) →
      x ∈ (treePath U hU root S.last).support ∨ x ∈ (treePath U hU root v).support :=
    fun h => (Or.symm (hSpan x)).imp (fun hx => (congrArg (fun y => x ∈ (treePath U hU root y).support) h).mp hx) id
  rcases hEnd with hEnd | hEnd
  · have chord : S.walk.edges ⊆ (treePath U hU S.last w).edges := by
      intro e he
      exact (congrArg (fun x => e ∈ (treePath U hU x w).edges) hEnd.symm).mp (hChord he)
    have far : 4 < U.dist w S.last := (congrArg (fun x => 4 < U.dist w x) hEnd.symm).mp
      (by rwa [SimpleGraph.dist_comm])
    have dyn : dynamics S.last w :=
      (congrArg (fun x => dynamics x w) hEnd.symm).mp hDynamics
    obtain ⟨Rest,hRest,L,K,hK,hEq,_,_,hb⟩ := run w (fun x => spanV x hEnd.symm) chord far dyn
    exact ⟨Rest,hRest,L,K,hK,hEq,hb⟩
  · have chord : S.walk.edges ⊆ (treePath U hU S.last v).edges := by
      intro e he
      apply (congrArg (fun x => e ∈ (treePath U hU x v).edges) hEnd.symm).mp
      rw [← treePath_reverse U hU v w,Walk.edges_reverse,List.mem_reverse]
      exact hChord he
    have far : 4 < U.dist v S.last := (congrArg (fun x => 4 < U.dist v x) hEnd.symm).mp hfar
    have hrev : dynamics w v := by
      intro p hp
      obtain ⟨hs,t,ht⟩ := hDynamics p hp
      exact ⟨hs,t,by dsimp only at ht ⊢; rwa [norm_sub_rev]⟩
    have dyn : dynamics S.last v :=
      (congrArg (fun x => dynamics x v) hEnd.symm).mp hrev
    obtain ⟨Rest,hRest,L,K,hK,hEq,_,_,hb⟩ := run v (fun x => spanW x hEnd.symm) chord far dyn
    exact ⟨Rest,hRest,L,K,hK,hEq,hb⟩
end
end NewtonI.Rough
