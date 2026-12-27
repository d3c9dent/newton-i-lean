import CoulombR3.Section2.RoughBadGroups
import CoulombR3.Section2.RoughActualHit

open Set SimpleGraph MeasureTheory
open scoped ENNReal BigOperators RealInnerProductSpace

namespace CoulombR3.Section2
open CoulombR3.Section1

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}

namespace RoughCutLayout

variable {Rest Rest' : Type*} [Fintype Rest] [Fintype Rest']
variable {n m k : ℕ} (L : RoughCutLayout n Rest U hU root)
variable {a b : ℝ} (B : RoughSpatialField) (g : RoughVertexForces V a b)
variable (h0 : 0 ∈ Icc a b) (z : PhasePoint)

noncomputable def originalEndpointHit {T η C W : ℝ} (hT : T ≤ b) (v w : V) : Set (V → RoughPin) :=
  roughReadPinPairs L.index ⁻¹' L.EndpointTests B g h0 z
    (η := η) (C := C) (W := W) hT (fun _ : Fin 1 => v) (fun _ : Fin 1 => w) ∅

/-- The good-branch hit restriction is the same for every sublayout
because all trajectories here are evaluated before any detachments. -/
theorem originalEndpointHit_eq (L' : RoughCutLayout m Rest' U hU root)
    {T η C W : ℝ} (hT : T ≤ b) (v w : V) :
    L.originalEndpointHit B g h0 z (η := η) (C := C) (W := W) hT v w =
      L'.originalEndpointHit B g h0 z (η := η) (C := C) (W := W) hT v w := by
  ext p
  have h (x : V) : L.trajectory B g h0 z ∅ (roughReadPinPairs L.index p) x =
      L'.trajectory B g h0 z ∅ (roughReadPinPairs L'.index p) x := by
    funext t
    unfold trajectory
    rw [L.original_vertexPhase B g h0 z,L'.original_vertexPhase B g h0 z]
  simp only [originalEndpointHit,Set.mem_preimage,EndpointTests,Set.mem_ofPred_eq,h v,h w]

set_option maxHeartbeats 1800000 in
/-- All-good selected groups with actual endpoint hits lie in the
measurable good-branch event of their restricted cut schedule.
No cut test is recomputed with a different ordinary pair. -/
theorem goodGroups_subset {G : Type*}
    (group : Fin (n+1) → G) (J : Finset G) (centre opp : G → V)
    (e : Fin (m+1) ↪o Fin (n+1)) (L' : RoughCutLayout m Rest' U hU root)
    (hL' : ∀ i, L'.cut i = L.cut (e i)) (hgroups : ∀ i, group (e i) ∈ J)
    (f : Fin k → G) (hf : ∀ i, f i ∈ J)
    {R δ T η C W : ℝ} {Q : Set PhasePoint} (hT : T ≤ b)
    {E : Set (V → RoughPin)}
    (hSupport : ∀ p ∈ E, ∀ i,
      let s := roughReadRawPairs L.index p
      (s.1 i).2.1 ∈ Icc a b ∧ ‖(s.1 i).1.2.2‖ ≤ R ∧
      (L.originalCut B g h0 z (cells s) i).cut
        (projIcc a b (h0.1.trans h0.2) (s.1 i).2.1).property
        ((s.1 i).1.2.2,(s.1 i).2.2.2) ∈ Q) :
    {p | p ∈ E ∧ ∀ j ∈ J,
      p ∉ L.badGroup B g h0 z group δ j ∧
      p ∈ L.originalEndpointHit B g h0 z (η := η) (C := C) (W := W) hT (centre j) (opp j)} ⊆
      L'.originalGood B g h0 z (η := η) (C := C) (W := W) hT (centre ∘ f) (opp ∘ f) R δ Q := by
  intro p hp
  apply (L'.mem_originalGood B g h0 z).mpr
  refine ⟨?_,?_⟩
  · intro i
    have hh := (hp.2 (f i) (hf i)).2
    rw [L.originalEndpointHit_eq B g h0 z L' hT] at hh
    exact hh (0 : Fin 1)
  · intro i
    let s := roughReadRawPairs L.index p
    let s' := roughReadRawPairs L'.index p
    have hraw : s'.1 i = s.1 (e i) := L.raw_eq_of_cut_eq L' (e i) i (hL' i) p
    have hc : L'.originalCut B g h0 z (cells s') i = L.originalCut B g h0 z (cells s) (e i) :=
      L.originalCut_eq B g h0 z L' (e i) i (hL' i) p
    have hbad : s' ∉ L'.badTest B g h0 z δ i := by
      intro h
      have hh : p ∈ roughReadRawPairs L'.index ⁻¹' L'.badTest B g h0 z δ i := h
      rw [L.badTest_eq_of_cut_eq B g h0 z L' (e i) i (hL' i) δ] at hh
      exact (hp.2 (group (e i)) (hgroups i)).1 ⟨e i,rfl,hh⟩
    obtain ⟨ht,hr,hq⟩ := hSupport p hp.1 (e i)
    apply L'.originalGoodAt_of_not_bad B g h0 z s' i
    · rwa [hraw]
    · rwa [hraw]
    · rw [hc]
      simpa only [hraw] using hq
    · exact hbad

/-- Every cut in a selected group is still present in the restricted
deepest-first schedule. The missing-edge argument therefore separates
that centre even when all other groups have been left uncut. -/
theorem selectedGroups_geometry {G : Type*} [DecidableEq G]
    (group : Fin (n+1) → G) (hsurj : Function.Surjective group) (J : Finset G)
    (hJ : 0 < J.card) (f : Fin k ≃ J) (centre opp : G → V) (level : G → ℕ)
    (hpos : ∀ j, 0 < level j) (hlevel : ∀ j, level j + 4 ≤ 32)
    (hr : ∀ j, 32 < U.dist (centre j) root)
    (hc : ∀ i j, i ≠ j → 64 < U.dist (centre i) (centre j))
    (ho : ∀ i j, 32 < U.dist (centre i) (opp j))
    (hband : ∀ i v, v ∈ (L.cut i).segment.walk.support →
      level (group i) ≤ U.dist (centre (group i)) v ∧
      U.dist (centre (group i)) v ≤ level (group i) + 4)
    (hsep : ∀ (D : SimpleGraph V), D ≤ U → ∀ j,
      (∀ i, group i = j → ∃ e ∈ (L.cut i).segment.walk.edges, e ∉ D.edgeSet) →
      ∀ v, level j + 4 ≤ U.dist (centre j) v → ¬ D.Reachable (centre j) v) :
    ∃ (m : ℕ) (e : Fin (m+1) ↪o Fin (n+1)) (Rest' : Type u) (_ : Fintype Rest')
      (L' : RoughCutLayout m Rest' U hU root) (Extra : Type) (_ : Fintype Extra)
      (r : Fin k ⊕ Extra ≃ Fin (m+1)),
      (∀ i, L'.cut i = L.cut (e i)) ∧ (∀ i, group (e i) ∈ J) ∧
      (∀ y i, (L'.finalForest g h0 r y).root (centre (f i)) = L'.index (.inl (.inr (r (.inl i))))) ∧
      (∀ y i j, (L'.finalForest g h0 r y).root (centre (f i)) ≠ (L'.finalForest g h0 r y).root (opp (f j))) ∧
      (∀ i j, centre (f i) ∉ (L'.cut j).segment.discarded (L'.cut j).first (L'.cut j).second) ∧
      (∀ i j, opp (f i) ∉ (L'.cut j).segment.discarded (L'.cut j).first (L'.cut j).second) := by
  classical
  let I := Finset.univ.filter (fun i => group i ∈ J)
  have hI : 0 < I.card := by
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hJ
    obtain ⟨i,rfl⟩ := hsurj j
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let m := I.card - 1
  have hm : I.card = m + 1 := (Nat.sub_add_cancel hI).symm
  let e := I.orderEmbOfFin hm
  obtain ⟨R,instR,L',hL'⟩ := L.restrictSlots e
  have hg (i : Fin (m+1)) : group (e i) ∈ J := (Finset.mem_filter.mp (I.orderEmbOfFin_mem hm i)).2
  have hmissing (j : J) (i : Fin (n+1)) (hi : group i = j.val) :
      ∃ d ∈ (L.cut i).segment.walk.edges, d ∉ L'.remainingGraph.edgeSet := by
    have hI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.symm ▸ j.property⟩
    have hrange : i ∈ Set.range e := by rwa [I.range_orderEmbOfFin hm]
    obtain ⟨q,rfl⟩ := hrange
    rw [← hL']
    exact L'.remainingGraph_missing q
  have hlocal (j : J) := hsep L'.remainingGraph L'.remainingGraph_le j (hmissing j)
  let c (i : Fin k) := centre (f i)
  let w (i : Fin k) := opp (f i)
  obtain ⟨X,instX,r,hroot,hopp⟩ := L'.finalRoots_of_separation g h0 c w
    (fun i => hlocal (f i) root ((hlevel _).trans (hr _).le))
    (fun i j hij => hlocal (f i) (c j) ((hlevel _).trans
      (by have ht := hc (f i) (f j) (fun hh => hij (f.injective (Subtype.ext hh))); linarith)))
    (fun i j => hlocal (f i) (w j) ((hlevel _).trans (ho _ _).le))
  have far (j : Fin (m+1)) (v : V) (hv : v ∈ (L'.cut j).segment.walk.support) :
      level (group (e j)) ≤ U.dist (centre (group (e j))) v ∧
      U.dist (centre (group (e j))) v ≤ level (group (e j)) + 4 := by
    have he := congrArg (fun c : RoughBandCutSpec U hU root => c.segment.walk.support) (hL' j)
    exact hband (e j) v (he ▸ hv)
  refine ⟨m,e,R,instR,L',X,instX,r,hL',hg,hroot,hopp,?_,?_⟩
  · rintro i j ⟨q,_,_,hq⟩
    have hmem : c i ∈ (L'.cut j).segment.walk.support := by
      change centre (f i) ∈ _
      rw [← hq]
      exact (L'.cut j).segment.walk.getVert_mem_support q
    have hf' := far j (c i) hmem
    by_cases he : group (e j) = (f i).val
    · change _ ≤ U.dist (centre (group (e j))) (centre (f i)) ∧ _ at hf'
      rw [he,U.dist_self] at hf'
      exact (not_lt_of_ge hf'.1) (hpos _)
    · exact (not_lt_of_ge (hf'.2.trans (by linarith [hlevel (group (e j))]))) (hc _ _ he)
  · rintro i j ⟨q,_,_,hq⟩
    have hmem : w i ∈ (L'.cut j).segment.walk.support := by
      change opp (f i) ∈ _
      rw [← hq]
      exact (L'.cut j).segment.walk.getVert_mem_support q
    have hf' := far j (w i) hmem
    exact (not_lt_of_ge (hf'.2.trans (hlevel _))) (ho _ _)

set_option maxHeartbeats 2400000 in
/-- The original event for a selected set of all-good groups has one
joint hit factor per group and at most five cut factors per group. -/
theorem originalGoodGroups_bound {G : Type*} [DecidableEq G]
    (group : Fin (n+1) → G) (hsurj : Function.Surjective group) (J : Finset G)
    (hJ : 0 < J.card) (hfive : ∀ j ∈ J, Fintype.card {i : Fin (n+1) // group i = j} ≤ 5)
    (centre opp : G → V) (level : G → ℕ)
    (hpos : ∀ j, 0 < level j) (hlevel : ∀ j, level j + 4 ≤ 32)
    (hr : ∀ j, 32 < U.dist (centre j) root)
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
    (hSupport : ∀ p ∈ E, ∀ i,
      let s := roughReadRawPairs L.index p
      (s.1 i).2.1 ∈ Icc a b ∧ ‖(s.1 i).1.2.2‖ ≤ R ∧
      (L.originalCut B g h0 z (cells s) i).cut
        (projIcc a b (h0.1.trans h0.2) (s.1 i).2.1).property
        ((s.1 i).1.2.2,(s.1 i).2.2.2) ∈ Q) :
    let w := RoughGoodCutData.phaseWeight B (a := a) (b := b) R δ (A₁ * A₂)
    let K := ENNReal.ofReal ((T + η) * (1 + 2 * W) ^ 3 * C ^ 3 * unitBallVolumeR3 ^ 2 * η ^ 2)
    let μQ := (volume : Measure PhasePoint) Q
    let τ := ENNReal.ofReal (b-a) ^ 2
    Measure.pi ν {p | p ∈ E ∧ ∀ j ∈ J, p ∉ L.badGroup B g h0 z group δ j ∧
      p ∈ L.originalEndpointHit B g h0 z (η := η) (C := C) (W := W) hTb (centre j) (opp j)} ≤
      K ^ J.card * (max 1 w * max 1 μQ * max 1 τ) ^ (5 * J.card) * M ^ Fintype.card V := by
  classical
  intro w K μQ τ
  let f : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  obtain ⟨m,e,R',instR',L',X,instX,r,hL',hg,hr',ho',hv,hw⟩ :=
    L.selectedGroups_geometry g h0 group hsurj J hJ f centre opp level hpos hlevel hr hc ho hband hsep
  have hfirst (i : Fin (m+1)) : L'.index (.inl (.inl i)) = L.index (.inl (.inl (e i))) := by
    rw [L'.first_eq,L.first_eq,hL']
  have hsecond (i : Fin (m+1)) : L'.index (.inl (.inr i)) = L.index (.inl (.inr (e i))) := by
    rw [L'.second_eq,L.second_eq,hL']
  have hcover := L.goodGroups_subset B g h0 z group J centre opp e L' hL' hg
    (fun i => (f i).val) (fun i => (f i).property) hTb (δ := δ) (η := η) (C := C) (W := W) hSupport
  refine (measure_mono hcover).trans ((L'.originalGood_bound B g h0 z r hSym hR hδ hδ1
    hTb hT hη hC hW ν (fun i => m₁ (e i)) (fun i => m₂ (e i)) (fun _ => A₁) (fun _ => A₂)
    (fun _ => hA₁) (fun _ => hA₂)
    (fun i => by simpa only [hfirst] using hν₁ (e i))
    (fun i => by simpa only [hsecond] using hν₂ (e i))
    hQ hQfin (fun i => centre (f i)) (fun i => opp (f i)) hr' ho' hv hw).trans ?_)
  have hsize : m + 1 ≤ 5 * J.card := by
    let ψ (i : Fin (m+1)) : Σ j : J, {i : Fin (n+1) // group i = j.val} :=
      ⟨⟨group (e i),hg i⟩,⟨e i,rfl⟩⟩
    have hinj : Function.Injective ψ := fun _ _ he => e.injective (congrArg (fun t => t.2.val) he)
    have hh := Fintype.card_le_of_injective ψ hinj
    rw [Fintype.card_fin,Fintype.card_sigma] at hh
    refine hh.trans ?_
    calc
      _ ≤ ∑ _j : J, 5 := Finset.sum_le_sum (fun j _ => hfive j j.property)
      _ = _ := by simp [Nat.mul_comm]
  have hX : J.card + Fintype.card X = m + 1 := by
    simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_congr r
  have hrest : ∏ j : R', ν (L'.index (.inr j)) univ ≤ M ^ Fintype.card V := by
    calc
      _ ≤ ∏ _j : R', M := Finset.prod_le_prod' (fun _ _ => hν _)
      _ = M ^ Fintype.card R' := by simp
      _ ≤ _ := pow_le_pow_right₀ hM (Fintype.card_le_of_injective
        (fun j : R' => L'.index (.inr j)) (fun _ _ h => Sum.inr.inj (L'.index.injective h)))
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  change (w * K) ^ J.card * ((w * μQ) ^ Fintype.card X * τ ^ (m + 1) *
    ∏ j : R', ν (L'.index (.inr j)) univ) ≤ _
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hrest)).trans ?_
  rw [mul_pow,mul_pow]
  calc
    _ = K ^ J.card * (w ^ (J.card + Fintype.card X) *
          (μQ ^ Fintype.card X * τ ^ (m+1))) * M ^ Fintype.card V := by
      rw [pow_add w J.card (Fintype.card X)]
      ring
    _ ≤ _ := by
      rw [hX, mul_pow, mul_pow]
      apply mul_le_mul' _ le_rfl
      apply mul_le_mul' le_rfl
      rw [mul_assoc]
      refine mul_le_mul' ((pow_le_pow_left' (le_max_right 1 w) _).trans
        (pow_le_pow_right₀ (le_max_left 1 w) hsize)) ?_
      exact mul_le_mul'
        ((pow_le_pow_left' (le_max_right 1 μQ) _).trans
          (pow_le_pow_right₀ (le_max_left 1 μQ) (by omega)))
        ((pow_le_pow_left' (le_max_right 1 τ) _).trans
          (pow_le_pow_right₀ (le_max_left 1 τ) hsize))

set_option maxHeartbeats 2000000 in
/-- Combine the actual good and bad branches on any packed family of
long groups. The common event and all pin laws are the original ones. -/
theorem originalPackedLong_bound {G : Type*} [DecidableEq G]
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
    (hHit : ∀ p ∈ E, ∀ j ∈ groups, p ∈
      L.originalEndpointHit B g h0 z (η := η) (C := C) (W := W) hTb (centre j) (opp j))
    (hSupport : ∀ p ∈ E, ∀ i,
      let s := roughReadRawPairs L.index p
      (s.1 i).2.1 ∈ Icc a b ∧ ‖(s.1 i).1.2.2‖ ≤ R ∧
      (L.originalCut B g h0 z (cells s) i).cut
        (projIcc a b (h0.1.trans h0.2) (s.1 i).2.1).property
        ((s.1 i).1.2.2,(s.1 i).2.2.2) ∈ Q) :
    let Kbad := Classical.choose (rough_bad_cut_frame_bound B h0 hR hSym hSpatialNeg hSpatialPos)
    let w := RoughGoodCutData.phaseWeight B (a := a) (b := b) R δ (A₁ * A₂)
    let K := ENNReal.ofReal ((T + η) * (1 + 2 * W) ^ 3 * C ^ 3 * unitBallVolumeR3 ^ 2 * η ^ 2)
    let μQ := (volume : Measure PhasePoint) Q
    let τ := ENNReal.ofReal (b-a) ^ 2
    let bad := (5 : ℝ≥0∞) ^ r *
      ((ENNReal.ofReal A₁ * ENNReal.ofReal A₂ * Kbad * ENNReal.ofReal δ) ^ r * M ^ Fintype.card V)
    let good := K ^ r * (max 1 w * max 1 μQ * max 1 τ) ^ (5 * r) * M ^ Fintype.card V
    Measure.pi ν E ≤ (2 : ℝ≥0∞) ^ groups.card * (bad + good) := by
  intro Kbad w K μQ τ bad good
  let hit (j : G) := E ∩
    L.originalEndpointHit B g h0 z (η := η) (C := C) (W := W) hTb (centre j) (opp j)
  apply rough_groups_branch_union (Measure.pi ν) groups r hr2
    (L.badGroup B g h0 z group δ) hit (fun p hp j hj => ⟨hp,hHit p hp j hj⟩) bad good
  · intro J hJ hn
    have hb := L.originalBadGroups_bound B g h0 z group J (hn.symm ▸ hr)
      (fun j hj => hfive j (hJ hj)) hR hSym hSpatialNeg hSpatialPos ν m₁ m₂
      (ENNReal.ofReal A₁) (ENNReal.ofReal A₂) M hM hν hδ hδ1 hν₁ hν₂
    simpa only [hn,bad] using hb
  · intro J hJ hn
    have hJne : J.Nonempty := Finset.card_pos.mp (hn.symm ▸ hr)
    have hh := L.originalGoodGroups_bound B g h0 z group hsurj J (hn.symm ▸ hr)
      (fun j hj => hfive j (hJ hj)) centre opp level hpos hlevel hrt hc ho hband hsep hSym
      hR hδ hδ1 hTb hT hη hC hW ν m₁ m₂ A₁ A₂ hA₁ hA₂ M hM hν hν₁ hν₂ hQ hQfin
      (η := η) (C := C) (W := W) hSupport
    refine (measure_mono (fun p hp => ?_)).trans (by simpa only [good,hn] using hh)
    obtain ⟨j,hj⟩ := hJne
    exact ⟨(hp j hj).2.1,fun j hj => ⟨(hp j hj).1,(hp j hj).2.2⟩⟩

end RoughCutLayout
end CoulombR3.Section2
