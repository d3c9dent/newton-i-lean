import CoulombR3.Section2.RoughFixedChain
open Set SimpleGraph Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Sym2
namespace CoulombR3.Section2
open CoulombR3.Section1
universe u

set_option maxHeartbeats 3200000 in
theorem rough_mixed_integral {M : ℝ} (hm : 1 ≤ M) {a T R C A q : ℝ} (B : RoughSpatialField)
    (HB : RoughShortField B a T) (h0 : 0 ∈ Icc (-a) T) (hT : 0 ≤ T) (hR : 0 < R)
    (hC : 0 < C) (hA : 1 ≤ A) (hq : 0 ≤ q)
    (hSym : ∀ t ∈ Icc (-a) T, ∀ z x y, ⟪B.spatial t z x, y⟫ = ⟪x, B.spatial t z y⟫)
    (hNeg : ∀ t ∈ interior (Icc (-a) 0), ∀ x, ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hPos : ∀ t ∈ interior (Icc 0 T), ∀ x, ContinuousAt (Function.uncurry B.spatial) (t,x))
    {Q : Set PhasePoint} (hQ : MeasurableSet Q) (hQfin : (volume : Measure PhasePoint) Q < ⊤) :
    ∀ᶠ N : ℝ in atTop,
    let δ := roughDelta N
    let η := C * δ ^ (150 : ℝ)
    let D := A * Real.log N ^ q
    ∀ {X : Type u} [Fintype X] [DecidableEq X] (Dtree : SimpleGraph X) (htree : Dtree.IsTree) [DecidableRel Dtree.Adj]
      (root₀ : X) (P : SimpleGraph X) {r M₀ : ℕ}, 0 < r → FanPathBound P M₀ →
    ∀ chords : Finset (Sym2 X), (∀ e ∈ chords, IsPresentChord Dtree htree P e) →
    packK (2*r) M₀ ≤ chords.card →
    ∀ (H : SimpleGraph X), (∀ {v x y}, H.Adj v x → H.Adj v y → x = y) →
    ∀ (F : X → RoughPin → ℝ → R3)
      (hi : ∀ x p, IntegrableOn (F x p) (Icc (-a) T)),
    (∀ x, Measurable (Function.uncurry (F x))) →
    let g := roughIncident Dtree htree root₀ H F hi
    ∀ (z : PhasePoint)
      (ν : X → Measure RoughPin) [∀ x, IsFiniteMeasure (ν x)]
      (m : X → Measure R3) [∀ x, IsProbabilityMeasure (m x)],
    (∀ x, ν x univ ≤ ENNReal.ofReal M) →
    (∀ x (hx : 0 < Dtree.dist root₀ x), ¬ H.Adj (treeParent Dtree htree root₀ x hx) x →
      ν x ≤ ENNReal.ofReal D •
        (((volume : Measure ℝ).restrict (Icc (-a) T)).prod ((m x).prod (roughPinVelocityLaw R)))) →
    ∀ E : Set (X → RoughPin), MeasurableSet E →
    (∀ p ∈ E, ∀ x, (p x).1 ∈ Icc (-a) T ∧ ‖(p x).2.2‖ ≤ R ∧
      (roughArrayForest Dtree htree root₀ (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x ∈ Q) →
    (∀ p ∈ E,
      let Y := fun x (t : Icc (-a) T) => B.transport ((g p).integrable x) ⟨0,h0⟩
        ((roughArrayForest Dtree htree root₀ (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x) t
      (∀ x t, ‖(Y x t).2‖ ≤ C) ∧
      ∀ x y, s(x,y) ∈ chords → ∃ t : Icc 0 T,
        let t' : Icc (-a) T := ⟨t,h0.1.trans t.property.1,t.property.2⟩
        ‖(Y x t').1 - (Y y t').1‖ ≤ η) →
    ∀ l d : Sym2 X → X,
    (∀ e ∈ chords, chordCycleLen Dtree e ≤ 300 →
      let S := chordCycleVerts Dtree htree e
      let free := roughPathPin Dtree htree root₀ e
      let w := l e
      let y := d e
      s(w,y) = e ∧ w ∈ S ∧ y ∈ S ∧ free w ∧
      (∀ p ∈ E, ∀ x, free x → ‖(p x).2.1‖ ≤ η) ∧
      ((w ≠ y ∧ free y ∧
        ∀ x z, (x = w ∧ z = y) ∨ (x = y ∧ z = w) →
          x ∉ (treePath Dtree htree root₀ z).support ∧
          ∃ hx, ¬ H.Adj (treeParent Dtree htree root₀ x hx) x) ∨
       ∃ v, free v ∧ ∃ hv hw, treeParent Dtree htree root₀ w hw = v ∧
        ¬ H.Adj (treeParent Dtree htree root₀ v hv) v ∧ ¬ H.Adj v w ∧
        v ∉ (treePath Dtree htree root₀ y).support ∧
        w ∉ (treePath Dtree htree root₀ y).support)) →
    let n := Fintype.card X
    Measure.pi ν E ≤ (4 * ENNReal.ofReal M ^ 3)^n *
      ENNReal.ofReal (N ^ (-roughD0 * r)) := by
  classical

  have hd0 : 0 < roughD0/2 := by norm_num [roughD0]
  filter_upwards [rough_physical_from_pack.{u} B h0 le_rfl hT hR hC hA hq hSym hNeg hPos hQ hQfin,
    rough_fixed_chain.{u} hm B HB h0 hT hR hC hA hq,
    rough_fixed_two_ends.{u} hm B HB h0 hT hR hC hA hq,
    (tendsto_rpow_atTop hd0).eventually_ge_atTop (M^300),eventually_ge_atTop (1:ℝ)]
    with N pack chain pair hscale hN
  intro δ η D X _ _ Dt ht _ rt P r m₀ hr fan chords hc hk H matchH F hi hf g z ν _ m _ hν hdom
    E hE hsup hdyn l d htest n
  obtain ⟨hforce,hg,hloc⟩ := roughIncident_inputs Dt ht rt H F hi hf
  let L := ENNReal.ofReal M ^ n
  refine le_trans (b := (2 : ℝ≥0∞)^n *
      (2 * ENNReal.ofReal (N ^ (-roughD0 * r)) * L) * L * L) ?_ ?_
  case refine_2 =>
    have hn : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨rt⟩
    have hh : (2 : ℝ≥0∞) ≤ 2^n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ≥0∞) ≤ 2) hn
    have he : (4 * ENNReal.ofReal M ^ 3)^n = (2:ℝ≥0∞)^n * 2^n * L^3 := by
      rw [show (4:ℝ≥0∞) = 2*2 by norm_num, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    rw [he]
    calc
      _ ≤ (2 : ℝ≥0∞)^n * (2^n * ENNReal.ofReal (N ^ (-roughD0 * r)) * L) * L * L := by gcongr
      _ = _ := by ring
  have hM := ENNReal.one_le_ofReal.mpr hm
  have hL : 1 ≤ L := one_le_pow₀ hM
  rcases pack Dt ht rt P hr fan chords hc hk with ⟨ls,_,hlen,hsh,hord⟩ | ⟨I,w,J,_,_,hj,long⟩
  · have h e he := htest e (hsh e he).1 (hsh e he).2

    let α := fun _ : X => z
    let test := fun e => roughPathEvent Dt ht rt B g h0 α e (l e) (d e) (l e) (l e)
      (fun _ => 0) T C C η ∩ {p : X → RoughPin | (p (l e)).1 ∈ Icc (-a) T}
    have hp : 0 < N := zero_lt_one.trans_le hN
    have hη : 0 ≤ η := (mul_pos hC (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hp _) _)).le
    have sub : E ⊆ ⋂ e ∈ ls, test e := by
      refine subset_iInter₂ fun e he p he' => ?_
      obtain ⟨eq,_,_,_,off,_⟩ := h e he
      obtain ⟨speed,hit⟩ := hdyn p he'
      obtain ⟨t,ht'⟩ := hit (l e) (d e) (eq.symm ▸ (hsh e he).1)
      refine ⟨⟨?_,off p he',t,t.property,?_,?_⟩,(hsup p he' _).1⟩
      · intro x _ u hu
        exact speed x ⟨u,hu⟩
      · exact ht'
      · simpa using hη
    have meas e (_ : e ∈ ls) : MeasurableSet (test e) :=
      (roughPathEvent_measurable Dt ht rt B g h0 α hg e _ _ _ _
        (measurable_const (a := (0:ℝ))) hT le_rfl C C η).inter
          ((measurable_pi_apply (l e)).fst measurableSet_Icc)
    let c := ENNReal.ofReal (N ^ (-(roughD0/2)))
    refine (measure_mono sub).trans ((rough_ordered_short_integral Dt ht rt B g h0 α hloc
      test ls hord meas ?_ c _ ENNReal.ofReal_ne_top hM ν hν ?_).trans ?_)
    · intro e he p q eq hp'
      obtain ⟨_,hl,hd,_,_,_⟩ := h e he
      obtain ⟨⟨hs,hoff,t,htt,hgap,_⟩,htime⟩ := hp'
      refine ⟨⟨?_,?_,t,htt,?_,?_⟩,?_⟩
      · intro x hx u hu
        unfold roughOrbit
        rw [← (eq x hx).2 u]
        exact hs x hx u hu
      · intro x hx
        rw [← (eq x hx.1).1]
        exact hoff x hx
      · unfold roughOrbit
        rw [← (eq _ hl).2 t,← (eq _ hd).2 t]
        exact hgap
      · simpa using hη
      · change (q (l e)).1 ∈ Icc (-a) T
        rw [← (eq _ hl).1]
        exact htime
    · intro e he fixed
      let free := roughPathPin Dt ht rt e
      have hj : Fintype.card (Subtype free) ≤ 300 := by
        let f (x : Subtype free) : ↥(chordCycleVerts Dt ht e) := ⟨x.val,x.property.1⟩
        have h' := Fintype.card_le_of_injective f
          (fun x y he => Subtype.ext (congrArg (fun i : ↥(chordCycleVerts Dt ht e) => i.val) he))
        rw [Fintype.card_coe] at h'
        exact h'.trans ((chordCycleVerts_card_le Dt ht e).trans (hsh e he).2)
      refine le_trans (b := ENNReal.ofReal (N ^ (-roughD0)) *
        ENNReal.ofReal M ^ Fintype.card (Subtype free)) ?_ ?_
      · obtain ⟨_,hl,hd,fl,_,cases⟩ := h e he
        rcases cases with ⟨hne,fd,ends⟩ | ⟨v,fv,hv,hw,par,hv',hw',ov,ow⟩
        · refine pair Dt ht rt H matchH F hi hf z ν m hν hdom _ _ free fixed hne fl fd ends
            _ (meas e he) ?_
          intro p hx
          obtain ⟨⟨hs,_,t,htt,gap,_⟩,_⟩ := hx
          exact ⟨fun u hu => ⟨hs _ hl u hu,hs _ hd u hu⟩,t,htt,gap⟩
        · refine chain Dt ht rt H matchH F hi hf z ν m hν hdom v (l e) (d e) free fixed fv fl
            hv hw par hv' hw' ov ow _ (meas e he) ?_
          intro p hx
          obtain ⟨⟨hs,_,t,htt,gap,_⟩,tm⟩ := hx
          exact ⟨tm,fun u hu => ⟨hs _ hd u hu,hs _ hl u hu⟩,t,htt,gap⟩
      · refine (mul_le_mul' le_rfl (pow_le_pow_right₀ hM hj)).trans ?_
        rw [← ENNReal.ofReal_pow (zero_le_one.trans hm),← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ N ^ (-roughD0))).trans ?_
        rw [← Real.rpow_add hp,show -roughD0+roughD0/2 = -(roughD0/2) by ring]
    · have eq : c ^ ls.length = ENNReal.ofReal (N ^ (-roughD0 * r)) := by
        unfold c
        rw [hlen,← ENNReal.ofReal_pow (by positivity),← Real.rpow_natCast,← Real.rpow_mul hp.le]
        congr 2
        push_cast
        ring
      rw [eq]
      apply le_trans _ (le_mul_of_one_le_right' hL)
      apply le_trans _ (le_mul_of_one_le_right' hL)
      apply le_trans _ (le_mul_of_one_le_left' (one_le_pow₀ (by norm_num : (1:ℝ≥0∞) ≤ 2)))
      exact mul_le_mul_left (le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0∞) ≤ 2)) _
  let S := insert rt (I ∪ I.image w)
  let free := fun x => x ∈ spanVerts Dt ht rt S
  let V := Subtype free
  let U := spanTree Dt ht rt S
  let hu := spanTree_isTree Dt ht rt S (Finset.mem_insert_self _ _)
  let root : V := ⟨rt,subset_spanVerts Dt ht rt S (Finset.mem_insert_self _ _)⟩
  let := Classical.decRel U.Adj
  obtain ⟨centre,opp,ends,bound⟩ := long
  let K := H.induce {x | free x}
  have hadj : ∀ x y : V, U.Adj x y → Dt.Adj x.val y.val := fun _ _ h => h
  have dist : ∀ x : V, U.dist root x = Dt.dist root.val x.val :=
    spanTree_dist Dt ht rt S root
  have par := rough_emb_parent U hu root Dt ht Subtype.val hadj dist
  have card (s : X → Prop) [DecidablePred s] : Fintype.card (Subtype s) ≤ n :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hV : ENNReal.ofReal M ^ Fintype.card V ≤ L := pow_le_pow_right₀ hM (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
  have hJ : (2:ℝ≥0∞)^Fintype.card ↥J ≤ 2^n :=
    pow_le_pow_right₀ (by norm_num) (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
  rw [roughPi_apply_sections ν free hE]
  let cost := (2 : ℝ≥0∞)^n * (2 * ENNReal.ofReal (N ^ (-roughD0 * r)) * L) * L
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
    refine le_trans (bound K (by intro v x y ha hb; exact Subtype.ext (matchH ha hb)) g' z
      (fun x => ν x.val) (fun x => m x.val) _ hM (fun x => hν x.val) ?_ ?_
      (roughPinSection free fixed E) (hread hE) ?_ ?_) ?_
    · intro x hx hn
      apply hdom x.val (hx.trans_eq (dist x))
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
    · intro p hp x
      have h := hsup (read p) hp x.val
      rw [eq p x] at h
      exact ⟨h.1,h.2.1,(phase p x).symm ▸ h.2.2⟩
    · intro p hp
      have h := hdyn (read p) hp
      constructor
      · intro x t
        dsimp only [g']
        rw [phase p x]
        exact h.1 x.val t
      · intro k
        obtain ⟨t,ht'⟩ := h.2 (centre k).val (opp k).val (by
          rw [(ends k).1,(ends k).2]; exact hj k k.property)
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
end CoulombR3.Section2
