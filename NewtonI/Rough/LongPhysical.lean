import NewtonI.Rough.PackedRecondition
import NewtonI.Rough.LongRoom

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
set_option maxHeartbeats 3000000 in
/-- The threshold precedes the choice of tree, hard matching, packed
shells, pin laws and event. Every endpoint test is on the uncut array. -/
theorem long_many {a b T R C A q : ℝ} (B : RoughSpatialField)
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
    ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : Type u} [Fintype G] [DecidableEq G]
      [Nonempty G] (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
      (centre opp : G → V) (level : G → ℕ) {r : ℕ}, 0 < r → 2*r ≤ Fintype.card G →
    (∀ i, 0 < level i) → (∀ i, level i + 4 ≤ 32) →
    (∀ i j, i ≠ j → 64 < U.dist (centre i) (centre j)) →
    (∀ i, 32 < U.dist (centre i) root) → (∀ i j, 32 < U.dist (centre i) (opp j)) →
    (∀ i, 1 ≤ (treeLevel U (centre i) (level i)).card) →
    (∀ i, (treeLevel U (centre i) (level i)).card ≤ 5) →
    (∀ i v, level i ≤ U.dist (centre i) v → U.dist (centre i) v ≤ level i + 4 → U.degree v = 2) →
    (∀ i v, U.dist (centre i) v = level i →
      ∃ u, U.dist (centre i) u = level i + 4 ∧ ∃ p : U.Walk v u, p.length = 4) →
    ∀ (H : SimpleGraph V), (∀ {v x y}, H.Adj v x → H.Adj v y → x = y) →
    ∀ (g : (V → RoughPin) → RoughVertexForces V a b) (z : PhasePoint)
      (ν : V → Measure RoughPin) [∀ v, IsFiniteMeasure (ν v)]
      (m : V → Measure R3) [∀ v, IsProbabilityMeasure (m v)] (M : ℝ≥0∞),
    1 ≤ M → (∀ x, ν x univ ≤ M) →
    (∀ x (hx : 0 < U.dist root x), ¬ H.Adj (treeParent U hU root x hx) x →
      ν x ≤ ENNReal.ofReal D •
        (((volume : Measure ℝ).restrict (Icc a b)).prod ((m x).prod (roughPinVelocityLaw R)))) →
    (∀ p q, (∀ x (hx : 0 < U.dist root x), H.Adj (treeParent U hU root x hx) x → p x = q x) →
      g p = g q) →
    ∀ E : Set (V → RoughPin), MeasurableSet E →
    (∀ p ∈ E, ∀ x, (p x).1 ∈ Icc a b ∧ ‖(p x).2.2‖ ≤ R ∧
      (roughArrayForest U hU root (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x ∈ Q) →
    (∀ p ∈ E,
      let X := fun x (t : Icc a b) => B.transport ((g p).integrable x) ⟨0,h0⟩
        ((roughArrayForest U hU root (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x) t
      (∀ x t, ‖(X x t).2‖ ≤ C) ∧
      ∀ j, ∃ t : Icc 0 T, let t' : Icc a b := ⟨t,h0.1.trans t.property.1,t.property.2.trans hTb⟩
        ‖(X (centre j) t').1 - (X (opp j) t').1‖ ≤ η) →
    Measure.pi ν E ≤ (2 : ℝ≥0∞)^Fintype.card G *
      (2 * ENNReal.ofReal (N ^ (-double * r)) * M ^ Fintype.card V) * M ^ Fintype.card V := by
  classical
  let Kb := (bad_frame B h0 hR hSym hNeg hPos).choose
  let c := Real.exp (max 1 B.lip * (b-a))
  let l := B.remainder * (b-a) * Real.exp (3 * max 1 B.lip * (b-a)) * (c^2+c)
  let F := (12 * R * (1+l)+1)^3
  let P := (T+C)*(1+2*C)^3*C^3*unitBallVolumeR3^2*C^2
  have hab := sub_nonneg.mpr (h0.1.trans h0.2)
  have hl : 0 ≤ l := by
    have := B.remainder_nonneg
    unfold l c
    positivity
  have hF : 1 ≤ F := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  have hp : 0 ≤ P := by unfold P; positivity
  have hKb : Kb < ⊤ := (bad_frame B h0 hR hSym hNeg hPos).choose_spec.1
  have leak : Kb.toReal ≤ Λ^30 := by
    unfold Kb
    rw [(bad_frame B h0 hR hSym hNeg hPos).choose_spec.2.1]
    exact room.bad h0 hR rΛ (rough_actual_bad_time_fiber h0 hSym).choose_spec.1 hhΛ
  have hcost := long_price room.toLarge A q F P hA hq hF hp Kb _ (ENNReal.ofReal (b-a)^2)
    hKb hQfin (by finiteness) dΛ (room.phase h0 hR rΛ) (room.hit h0 hT hTb hC cΛ)
      leak qΛ (room.duration h0)
  have hN := room.toLarge.ge
  intro δ η D V _ _ G _ _ _ U hU _ root centre opp level r hr hr2 hpos hlevel hc hrt ho
    hlo hhi hdegree hband H hm g z ν _ m _ M hM hν hden hlocal E hE hs hdyn
  obtain ⟨n,Rest,hRest,L,group,surj,five,ord,band,sep⟩ :=
    rough_packed_layout_groups U hU root centre level hpos hlevel hc hrt hlo hhi hdegree hband H hm
  let ordinary (x : V) := ∀ hx : 0 < U.dist root x, ¬ H.Adj (treeParent U hU root x hx) x
  have pair (S : RoughOutwardFour U hU root) (i : Fin 4) (x : V) (he : x = S.child i)
      (hn : ¬ H.Adj (S.walk.getVert i) x) :
      ordinary x ∧ ν x ≤ ENNReal.ofReal D •
        (((volume : Measure ℝ).restrict (Icc a b)).prod ((m x).prod (roughPinVelocityLaw R))) := by
    subst x
    have hx : 0 < U.dist root (S.child i) := by
      change 0 < U.dist root (S.walk.getVert (i.val+1))
      rw [S.walk_root_depth (by have := i.isLt; omega)]
      omega
    have heq : treeParent U hU root (S.child i) hx = S.walk.getVert i := by
      apply (exists_unique_treeParent U hU root (S.child i) hx).unique
        (treeParent_spec U hU root (S.child i) hx)
      refine ⟨(S.walk.adj_getVert_succ (i := i.val) (S.length_eq.symm ▸ i.isLt)).symm,?_⟩
      change _ = U.dist root (S.walk.getVert (i.val+1))
      rw [S.walk_root_depth (by have := i.isLt; omega),S.walk_root_depth (by have := i.isLt; omega)]
      omega
    have he' : ¬ H.Adj (treeParent U hU root (S.child i) hx) (S.child i) := by rwa [heq]
    exact ⟨fun _ => he',hden _ hx he'⟩
  have h₁ i := pair (L.cut i).segment (L.cut i).first _ (L.first_eq i) (ord i).1
  have h₂ i := pair (L.cut i).segment (L.cut i).second _ (L.second_eq i) (ord i).2
  have hn : 0 < N := zero_lt_one.trans_le hN
  have hδ : 0 < δ := Real.rpow_pos_of_pos hn _
  have hδ1 : δ ≤ 1 := by
    simpa [δ,roughDelta] using Real.rpow_le_rpow_of_exponent_le hN
      (show -(1/3000 : ℝ) ≤ 0 by norm_num)
  have hη : 0 < η := mul_pos hC (Real.rpow_pos_of_pos hδ _)
  have hη1 : η ≤ C := mul_le_of_le_one_right hC.le (Real.rpow_le_one hδ.le hδ1 (by norm_num))
  have hD : 0 ≤ D := mul_nonneg (zero_le_one.trans hA) (Real.rpow_nonneg (Real.log_nonneg hN) _)
  have hhit : ∀ p ∈ E, ∀ j ∈ (Finset.univ : Finset G), p ∈
      L.originalEndpointHit B (g p) h0 z (η := η) (C := C) (W := C) hTb (centre j) (opp j) := by
    intro p hp j _
    have he x t : L.trajectory B (g p) h0 z ∅ (roughReadPinPairs L.index p) x t =
        B.transport ((g p).integrable x) ⟨0,h0⟩
          ((roughArrayForest U hU root (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x) t := by
      unfold RoughCutLayout.trajectory
      rw [L.original_vertexPhase]
    apply L.endpointTests_of_actual_hits B (g p) h0 z hTb (fun _ : Fin 1 => centre j)
      (fun _ => opp j) _ (fun x t => ?_) (fun _ => ?_)
    · rw [he]
      exact (hdyn p hp).1 x t
    · simpa only [he] using (hdyn p hp).2 j
  have hloc p q (h : ∀ x, ¬ ordinary x → p x = q x) : g p = g q :=
    hlocal p q (fun x hx hh => h x (fun ho => ho hx hh))
  have hgood : ENNReal.ofReal ((T+η)*(1+2*C)^3*C^3*unitBallVolumeR3^2*η^2) ≤
      ENNReal.ofReal (P*(δ ^ (150 : ℝ))^2) := by
    apply ENNReal.ofReal_le_ofReal
    unfold P
    rw [mul_assoc _ (C^2),← mul_pow]
    change _ ≤ (T+C)*(1+2*C)^3*C^3*unitBallVolumeR3^2*η^2
    gcongr
  refine reconditioned L B g h0 z group surj Finset.univ hr
    (by simpa using hr2) (fun j _ => five j) centre opp level hpos hlevel hrt hc ho band sep
    hSym hNeg hPos hR hδ hδ1 hTb hT hη hC.le hC.le ν
    (fun i => m (L.index (.inl (.inl i)))) (fun i => m (L.index (.inl (.inr i))))
    D D hD hD M hM hν (fun i => (h₁ i).2) (fun i => (h₂ i).2) hQ hQfin hE ordinary
    (fun i => (h₁ i).1) (fun i => (h₂ i).1) hloc hhit ?_ N hN hcost.1
    ((mul_le_mul' hgood le_rfl).trans hcost.2)
  intro p hp i
  exact L.cut_support_of_original B (g p) h0 z p i (hs p hp _).1 (hs p hp _).2.1
    (by rw [L.original_vertexPhase]; exact (hs p hp _).2.2)
end
end NewtonI.Rough
