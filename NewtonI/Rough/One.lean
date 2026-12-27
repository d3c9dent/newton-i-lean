import NewtonI.Rough.CycleSection
import NewtonI.Rough.LiftLong
import NewtonI.Rough.PackedRecondition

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
theorem one_chord {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul G]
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
      (root₀ l r : X), l ≠ r → ¬ Dtree.Adj l r →
    ∀ (free : X → Prop) [DecidablePred free] (fixed : {x // ¬ free x} → RoughPin),
    (∀ x, ¬ free x → ∀ y ∈ (treePath Dtree htree root₀ x).support, ¬ free y) →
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
      ∃ t : Icc 0 T,
        let t' : Icc (-a) T := ⟨t,h0.1.trans t.property.1,t.property.2⟩
        ‖(Y l t').1 - (Y r t').1‖ ≤ η) →
    (8 ≤ (treePath Dtree htree l r).edges.countP (roughExteriorEdge free) ∨
      ((∀ y, roughPathPin Dtree htree root₀ s(l,r) y → free y) ∧
      (chordCycleLen Dtree s(l,r) ≤ 300 →
      roughOneHard Dtree htree root₀ H s(l,r) ∧
      ∀ p ∈ E,
        let Y := roughOrbit Dtree htree root₀ B g h0 (fun _ => z) p
        (∀ y, roughPathPin Dtree htree root₀ s(l,r) y → ‖(p y).2.1‖ ≤ η) ∧
        ∃ t ∈ Icc 0 T, ‖(Y l t).1 - (Y r t).1‖ ≤ η ∧
          ∀ x y, roughOnHard Dtree htree root₀ H s(l,r) x y →
          Qe y (p y) * |t-(p y).1| ≤ C * ‖(Y x t).1 - (Y y t).1‖ + η))) →
    let J := ENNReal.ofReal M ^ Fintype.card X
    Measure.pi (fun x : Subtype free => ν x) (roughPinSection free fixed E) ≤
      2 * ENNReal.ofReal (N ^ (-double)) * J * J * J * J := by
  classical
  have hN := room.toLarge.ge
  intro δ η h D X _ _ Dt ht _ rt l r ne na free _ fixed closed H matchH F hi hf g z ν _ m _ hν hdom
    valid mv Qe mq support inv pin kick equiv E hE hsup hdyn htest J
  obtain ⟨hforce,hg,hloc⟩ := roughIncident_inputs Dt ht rt H F hi hf
  let κ (x : X) := if h : free x then ν x else Measure.dirac (fixed ⟨x,h⟩)
  haveI : ∀ x, IsFiniteMeasure (κ x) := fun x => by unfold κ; split <;> infer_instance
  have hM := ENNReal.one_le_ofReal.mpr hm
  have hJ : 1 ≤ J := one_le_pow₀ hM
  have mass (x : X) : κ x univ ≤ ENNReal.ofReal M := by
    unfold κ
    split
    · exact hν x
    · simpa using hM
  rw [← roughPi_apply_fixed ν free fixed hE]
  change Measure.pi κ E ≤ _
  by_cases count : 8 ≤ (treePath Dt ht l r).edges.countP (roughExteriorEdge free)
  · exact lift_long.{v} B h0 le_rfl hT hR hC hA hq hSym hNeg hPos hQ hQfin
      room rΛ cΛ dΛ qΛ hhΛ Dt ht rt l r H matchH g z κ free closed count m
      (fun x hx _ hf => by simpa only [κ,dif_pos hf] using hdom x hx)
      hforce _ hM mass E hE (fun p hp x _ => (hsup p hp x).2) hdyn
  obtain ⟨path,short⟩ := htest.resolve_left count
  have len : chordCycleLen Dt s(l,r) ≤ 300 := by
    let p := treePath Dt ht l r
    have allE : ∀ e ∈ p.edges, roughExteriorEdge free e = true := by
      intro e he
      unfold roughExteriorEdge
      refine @decide_eq_true (∃ v ∈ e, free v) (Classical.propDecidable _) ?_
      induction e using Sym2.ind with
      | _ x y =>
        have adj : Dt.Adj x y := p.edges_subset_edgeSet he
        have hx : x ∈ chordCycleVerts Dt ht s(l,r) :=
          List.mem_toFinset.mpr (p.fst_mem_support_of_mem_edges he)
        have hy : y ∈ chordCycleVerts Dt ht s(l,r) :=
          List.mem_toFinset.mpr (p.snd_mem_support_of_mem_edges he)
        rcases ht.dist_eq_dist_add_one_of_adj rt adj with hh|hh
        · have pos : 0 < Dt.dist rt x := by omega
          have par := (exists_unique_treeParent Dt ht rt x pos).unique
            (treeParent_spec Dt ht rt x pos) ⟨adj,hh.symm⟩
          exact ⟨x,by simp,path x ⟨hx,pos,par.symm ▸ hy⟩⟩
        · have pos : 0 < Dt.dist rt y := by omega
          have par := (exists_unique_treeParent Dt ht rt y pos).unique
            (treeParent_spec Dt ht rt y pos) ⟨adj.symm,hh.symm⟩
          exact ⟨y,by simp,path y ⟨hy,pos,par.symm ▸ hx⟩⟩
    have eq : p.edges.countP (roughExteriorEdge free) = p.edges.length :=
      List.countP_eq_length.mpr allE
    unfold p at eq
    rw [Walk.length_edges,treePath_length] at eq
    change Dt.dist l r + 1 ≤ 300
    omega
  obtain ⟨one,raw⟩ := short len
  let α := fun _ : X => z
  let test := roughCycleTest Dt ht rt H B g h0 α valid Qe C η l r
  have hp : 0 < N := zero_lt_one.trans_le hN
  have hη : 0 ≤ η := (mul_pos hC (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hp _) _)).le
  have meas : MeasurableSet test :=
    roughCycleTest_measurable Dt ht rt H B g h0 α valid Qe C η l r hg mv mq hT hη one
  have sub : E ⊆ test := by
    intro p he
    obtain ⟨off,hit⟩ := raw p he
    exact ⟨fun y _ => (hsup p he y).1,fun _ _ y _ => (hsup p he y).1,
      fun x _ t ht' => (hdyn p he).1 x ⟨t,ht'⟩,off,hit⟩
  have sec := cycle.{u,v} rot A act hact hRot hOrbit hmul hiso hzero htrans HB h0
        hA hq hR hC.le hC hC hm room cΛ cΛ mΛ rΛ cΛ dΛ Dt ht rt α H matchH F hi hf ν hν m hdom valid mv Qe mq support inv pin kick
    equiv l r ne na len one
  let S := roughPathPin Dt ht rt s(l,r)
  refine (measure_mono sub).trans ?_
  rw [roughPi_apply_sections κ S meas]
  let P := ENNReal.ofReal (N ^ (-double))
  refine le_trans (lintegral_mono (g := fun _ => P) ?_) ?_
  · intro y
    have eq : (fun x : Subtype S => κ x.val) = fun x => ν x.val := by
      funext x
      exact dif_pos (path _ x.property)
    rw [eq]
    refine (sec y).trans (ENNReal.ofReal_le_ofReal ?_)
    unfold roughDelta
    rw [← Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num [double,roughD0])
  · rw [lintegral_const,Measure.pi_univ]
    have hprod : (∏ x : {x // ¬ S x}, κ x.val univ) ≤ J := by
      refine (Finset.prod_le_prod' (fun x _ => mass x.val)).trans ?_
      rw [Finset.prod_const,Finset.card_univ]
      exact pow_le_pow_right₀ hM (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
    have hh : P ≤ 2 * P := le_mul_of_one_le_left' (by norm_num)
    exact (mul_le_mul' hh hprod).trans ((le_mul_of_one_le_right' hJ).trans
      ((le_mul_of_one_le_right' hJ).trans (le_mul_of_one_le_right' hJ)))
end
end NewtonI.Rough
