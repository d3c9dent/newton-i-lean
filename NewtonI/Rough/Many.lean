import NewtonI.Rough.CycleSection
import NewtonI.Rough.FromPack

open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal NNReal Interval Topology Sym2 RealInnerProductSpace Classical
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Rough
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

universe u v
set_option maxHeartbeats 4800000 in
theorem many_chords {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (rot : Measure G) [IsProbabilityMeasure rot] [Measure.IsMulLeftInvariant rot]

    (A : G → R3 →L[ℝ] R3) (act : G × RoughPin → RoughPin) (hact : Measurable act)
    (hRot : ∀ r x, act (r,x) = (x.1,A r x.2.1,A r x.2.2))
    (hOrbit : ∀ u, Measurable fun r => A r u)

    (hmul : ∀ g h u, A (g*h) u = A g (A h u))
    (hiso : ∀ g, Isometry (A g)) (hzero : ∀ g, A g 0 = 0)
    (htrans : ∀ x y : R3, ‖x‖ = ‖y‖ → ∃ g, A g x = y)
    {M : ℝ} (hm : 1 ≤ M) {a T R C A₀ q : ℝ} (B : RoughSpatialField)
    (HB : RoughShortField B a T) (h0 : 0 ∈ Icc (-a) T) (hT : 0 ≤ T) (hR : 0 < R)
    (hC : 0 < C) (hA : 1 ≤ A₀) (hq : 0 ≤ q)
    (hSym : ∀ t ∈ Icc (-a) T, ∀ z x y, ⟪B.spatial t z x, y⟫ = ⟪x, B.spatial t z y⟫)
    (hNeg : ∀ t ∈ interior (Icc (-a) 0), ∀ x, ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hPos : ∀ t ∈ interior (Icc 0 T), ∀ x, ContinuousAt (Function.uncurry B.spatial) (t,x))
    {Q : Set PhasePoint} (hQ : MeasurableSet Q) (hQfin : (volume : Measure PhasePoint) Q < ⊤) 
    {N Λ : ℝ} (room : Room N Λ B (-a) T) (rΛ : R ≤ Λ) (cΛ : C ≤ Λ)
    (dΛ : A₀ * Real.log N ^ q ≤ Λ) (qΛ : (volume Q).toReal ≤ Λ^30)
    (hhΛ : (rough_actual_bad_time_fiber h0 hSym).choose ≤ Λ) (mΛ : M ≤ Λ) :
    let δ := roughDelta N
    let η := C * δ ^ (150 : ℝ)
    let h := N ^ (-(1/4:ℝ))
    let D := A₀ * Real.log N ^ q
    ∀ {X : Type v} [Fintype X] [DecidableEq X] (Dtree : SimpleGraph X) (htree : Dtree.IsTree) [DecidableRel Dtree.Adj]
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
    (∀ x, 0 < Dtree.dist root₀ x →
      ν x ≤ ENNReal.ofReal D •
        (((volume : Measure ℝ).restrict (Icc (-a) T)).prod ((m x).prod (roughPinVelocityLaw R)))) →
    ∀ (valid : X → Set RoughPin) (mv : ∀ x, MeasurableSet (valid x))
    (Qe : X → RoughPin → ℝ) (mq : ∀ x, Measurable (Qe x))
    (support : ∀ x y, y ∈ valid x → y.1 ∈ Icc (-a) T ∧ ‖y.2.2‖ ≤ R)
    (inv : ∀ x y, roughChild Dtree htree root₀ H x y → ∀ g,
      MeasurePreserving (fun p => act (g,p)) (roughInteriorLaw δ T (ν y)) (roughInteriorLaw δ T (ν y)))
    (pin : ∀ x y, roughChild Dtree htree root₀ H x y → ∀ z ∈ valid y,
      z.1 ∈ Icc (-δ) T ∧ Qe y z ≤ 1 ∧
      ‖z.2.1‖ + ‖z.2.2‖ + (∫ t in Icc (-a) T, ‖F y z t‖) ≤ C * Qe y z)
    (kick : ∀ x y, roughChild Dtree htree root₀ H x y → ∀ z ∈ valid y, z.1 ∈ Icc δ (T-δ) →
      ∀ d, d = h ∨ d = -h →
      (∫ t in {t ∈ Icc (-a) T | h ≤ |t-z.1|}, ‖F y z t‖) ≤ C*h ∧
      Qe y z / C ≤ ‖roughKick (F y) d z‖)
    (equiv : ∀ x y, roughChild Dtree htree root₀ H x y → ∀ r z, act (r,z) ∈ valid y →
      (act (r,z)).1 ∈ Icc δ (T-δ) → ∀ t, F y (act (r,z)) t = A r (F y z t)),
    ∀ E : Set (X → RoughPin), MeasurableSet E →
    (∀ p ∈ E, ∀ x, p x ∈ valid x ∧ (p x).1 ∈ Icc (-a) T ∧ ‖(p x).2.2‖ ≤ R ∧
      (roughArrayForest Dtree htree root₀ (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x ∈ Q) →
    (∀ p ∈ E,
      let Y := fun x (t : Icc (-a) T) => B.transport ((g p).integrable x) ⟨0,h0⟩
        ((roughArrayForest Dtree htree root₀ (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x) t
      (∀ x t, ‖(Y x t).2‖ ≤ C) ∧
      ∀ x y, s(x,y) ∈ chords → ∃ t : Icc 0 T,
        let t' : Icc (-a) T := ⟨t,h0.1.trans t.property.1,t.property.2⟩
        ‖(Y x t').1 - (Y y t').1‖ ≤ η) →
    (∀ l r, s(l,r) ∈ chords → chordCycleLen Dtree s(l,r) ≤ 300 →
      roughOneHard Dtree htree root₀ H s(l,r) ∧
      ∀ p ∈ E,
        let Y := roughOrbit Dtree htree root₀ B g h0 (fun _ => z) p
        (∀ y, roughPathPin Dtree htree root₀ s(l,r) y → ‖(p y).2.1‖ ≤ η) ∧
        ∃ t ∈ Icc 0 T, ‖(Y l t).1 - (Y r t).1‖ ≤ η ∧
          ∀ x y, roughOnHard Dtree htree root₀ H s(l,r) x y →
          Qe y (p y) * |t-(p y).1| ≤ C * ‖(Y x t).1 - (Y y t).1‖ + η) →
    let n := Fintype.card X
    Measure.pi ν E ≤ (4 * ENNReal.ofReal M ^ 3)^n *
      ENNReal.ofReal (N ^ (-double * r)) := by
  classical

  have hN := room.toLarge.ge
  intro δ η h D X _ _ Dt ht _ rt P r m₀ hr fan chords hc hk H matchH F hi hf g z ν _ m _ hν hdom
    valid mv Qe mq support inv pin kick equiv E hE hsup hdyn htest n
  obtain ⟨hforce,hg,hloc⟩ := roughIncident_inputs Dt ht rt H F hi hf
  let L := ENNReal.ofReal M ^ n
  refine le_trans (b := (2 : ℝ≥0∞)^n *
      (2 * ENNReal.ofReal (N ^ (-double * r)) * L) * L * L) ?_ ?_
  case refine_2 =>
    have hn : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨rt⟩
    have hh : (2 : ℝ≥0∞) ≤ 2^n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ≥0∞) ≤ 2) hn
    have he : (4 * ENNReal.ofReal M ^ 3)^n = (2:ℝ≥0∞)^n * 2^n * L^3 := by
      rw [show (4:ℝ≥0∞) = 2*2 by norm_num, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    rw [he]
    calc
      _ ≤ (2 : ℝ≥0∞)^n * (2^n * ENNReal.ofReal (N ^ (-double * r)) * L) * L * L := by gcongr
      _ = _ := by ring
  have hM := ENNReal.one_le_ofReal.mpr hm
  have hL : 1 ≤ L := one_le_pow₀ hM
  rcases from_pack.{v} B h0 le_rfl hT hR hC hA hq hSym hNeg hPos hQ hQfin
      room rΛ cΛ dΛ qΛ hhΛ Dt ht rt P hr fan chords hc hk with ⟨ls,_,hlen,hsh,hord⟩ | ⟨I,w,J,_,_,hj,long⟩
  · have ends : ∀ e : Sym2 X, ∃ l r, e = s(l,r) := by
      intro e
      induction e using Sym2.ind with
      | _ x y => exact ⟨x,y,rfl⟩
    choose l d hd using ends
    let α := fun _ : X => z
    let test := fun e => roughCycleTest Dt ht rt H B g h0 α valid Qe C η (l e) (d e)
    have hp : 0 < N := zero_lt_one.trans_le hN
    have hη : 0 ≤ η := (mul_pos hC (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hp _) _)).le
    have hl e (he : e ∈ ls) : s(l e,d e) ∈ chords ∧ chordCycleLen Dt s(l e,d e) ≤ 300 := by
      rw [← hd e]
      exact hsh e he
    have sub : E ⊆ ⋂ e ∈ ls, test e := by
      refine subset_iInter₂ fun e he p he' => ?_
      obtain ⟨off,hit⟩ := (htest _ _ (hl e he).1 (hl e he).2).2 p he'
      refine ⟨fun y _ => (hsup p he' y).1,fun _ _ y _ => (hsup p he' y).1,?_,off,hit⟩
      intro x _ t htx
      exact (hdyn p he').1 x ⟨t,htx⟩
    have meas e (he : e ∈ ls) : MeasurableSet (test e) :=
      roughCycleTest_measurable Dt ht rt H B g h0 α valid Qe C η _ _ hg mv mq hT hη
        (htest _ _ (hl e he).1 (hl e he).2).1
    let c := ENNReal.ofReal (δ ^ (1/3:ℝ))
    refine (measure_mono sub).trans ((rough_ordered_incident_integral Dt ht rt B g h0 α hloc
      test ls hord meas ?_ c _ ENNReal.ofReal_ne_top hM ν hν ?_).trans ?_)
    · intro e _ p q he hy
      rw [hd e] at he hy
      exact roughCycleTest_keep Dt ht rt H B g h0 α valid Qe C η _ _ p q he hy
    · intro e he
      unfold test
      generalize h₁ : l e = x
      generalize h₂ : d e = y
      have eq := hd e
      rw [h₁,h₂] at eq
      have ch := hc e (hsh e he).1
      have len := (hsh e he).2
      have mem := (hsh e he).1
      rw [eq] at ch len mem ⊢
      have non : x ≠ y ∧ ¬ Dt.Adj x y := by
        obtain ⟨u,v,hxy,ne,na,_⟩ := ch
        rcases Sym2.eq_iff.mp hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨ne,na⟩
        · exact ⟨ne.symm,fun h => na h.symm⟩
      exact cycle.{u,v} rot A act hact hRot hOrbit hmul hiso hzero htrans HB h0
        hA hq hR hC.le hC hC hm room cΛ cΛ mΛ rΛ cΛ dΛ Dt ht rt α H matchH F hi hf ν hν m hdom valid mv Qe mq support inv pin kick
        equiv x y non.1 non.2 len (htest _ _ mem len).1
    · have eq : c ^ ls.length ≤ ENNReal.ofReal (N ^ (-double * r)) := by
        have hδ : 0 < δ := Real.rpow_pos_of_pos hp _
        unfold c
        rw [hlen,← ENNReal.ofReal_pow (Real.rpow_nonneg hδ.le _),← Real.rpow_natCast,
          ← Real.rpow_mul hδ.le,show (1/3 : ℝ) * ↑(2*r) = 2*(r : ℝ)/3 by push_cast; ring]
        exact ENNReal.ofReal_le_ofReal (cycle_decay hN)
      refine (mul_le_mul' eq le_rfl).trans ?_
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
  let cost := (2 : ℝ≥0∞)^n * (2 * ENNReal.ofReal (N ^ (-double * r)) * L) * L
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
      exact hdom x.val (hx.trans_eq (dist x))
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
      have h := (hsup (read p) hp x.val).2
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
end
end NewtonI.Rough
