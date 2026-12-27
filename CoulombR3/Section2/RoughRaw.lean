import CoulombR3.Section2.RoughFieldData
open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal RealInnerProductSpace Sym2
namespace CoulombR3.Section2
open CoulombR3.Section1
variable {V : Type*} [Fintype V] [DecidableEq V]
    (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    {a T : ℝ} (B : RoughSpatialField) (g : (V → RoughPin) → RoughVertexForces V a T)
    (h0 : 0 ∈ Icc a T) (α : V → PhasePoint)
    (valid : V → Set RoughPin) (C η : ℝ)

def roughGlobal (p : V → RoughPin) : Prop :=
  ∀ x, p x ∈ valid x ∧
    (roughArrayForest U hU root (g p) h0 ∅ p).vertexPhase B h0 α x ∈
      Metric.closedBall (0 : PhasePoint) C ∧
    ∀ t ∈ Icc a T, ‖(roughOrbit U hU root B g h0 α p x t).2‖ ≤ C

def roughClose (l r : V) (p : V → RoughPin) : Prop :=
  ∃ t ∈ Icc 0 T, ‖(roughOrbit U hU root B g h0 α p l t).1 -
    (roughOrbit U hU root B g h0 α p r t).1‖ ≤ η

theorem roughGlobal_measurable
    (hg : ∀ x, Measurable fun z : (V → RoughPin) × ℝ => (g z.1).force x z.2)
    (mv : ∀ x, MeasurableSet (valid x)) :
    MeasurableSet {p | roughGlobal U hU root B g h0 α valid C p} ∧
    ∀ l r, MeasurableSet {p | roughClose U hU root B g h0 α η l r p} := by
  classical
  let X := roughOrbit U hU root B g h0 α
  have hm (x : V) (t : ℝ) (ht : t ∈ Icc a T) : Measurable fun p => X p x t :=
    B.pulse_flow_measurable (g := fun p => (g p).force x) (hg x)
      (fun p => (g p).integrable x) measurable_const measurable_const (fun _ => h0) (fun _ => ht)
      (rough_pulse_phase_measurable U hU root g hg B h0 ∅ id (fun _ => α)
        (fun y => measurable_pi_apply y) (fun _ => measurable_const) x)
  have hc (p : V → RoughPin) (x : V) : ContinuousOn (X p x) (Icc a T) :=
    (B.flow h0 ((g p).integrable x)).continuousOn _
  have hs (x : V) : MeasurableSet {p | ∀ t ∈ Icc a T, ‖(X p x t).2‖ ≤ C} := by
    let f (t : Icc a T) (p : V → RoughPin) := ENNReal.ofReal (‖(X p x t).2‖ - C)
    have hf (t : Icc a T) : Measurable (f t) :=
      ((hm x t t.property).snd.norm.sub measurable_const).ennreal_ofReal
    have hf' (p : V → RoughPin) : Continuous (fun t => f t p) :=
      ENNReal.continuous_ofReal.comp
        ((continuousOn_iff_continuous_domRestrict.mp (hc p x)).snd.norm.sub continuous_const)
    have h := measurable_iSup_of_lowerSemicontinuous hf (fun p => (hf' p).lowerSemicontinuous)
    have he : {p | ∀ t ∈ Icc a T, ‖(X p x t).2‖ ≤ C} = {p | (⨆ t, f t) p ≤ 0} := by
      ext p
      simp only [mem_ofPred_eq,iSup_apply,iSup_le_iff,Subtype.forall,f]
      simp only [nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero,sub_nonpos]
    rw [he]
    exact measurableSet_le h measurable_const
  constructor
  · simp only [roughGlobal,setOf_forall,setOf_and]
    exact MeasurableSet.iInter fun x => ((measurable_pi_apply x) (mv x)).inter
      (((rough_pulse_phase_measurable U hU root g hg B h0 ∅ id (fun _ => α)
        (fun y => measurable_pi_apply y) (fun _ => measurable_const) x) measurableSet_closedBall).inter (by simpa only [setOf_forall,X] using hs x))
  · intro l r
    have sub : Icc 0 T ⊆ Icc a T := Icc_subset_Icc_left h0.1
    have hit := (RoughWitness.static (Ω := V → RoughPin) True).hit (η := η)
      (gap := fun p t => ‖(X p l t).1 - (X p r t).1‖) MeasurableSet.univ h0.2
      (fun t ht => ((hm l t (sub ht)).fst.sub (hm r t (sub ht)).fst).norm)
      (fun p => (((hc p l).fst.sub (hc p r).fst).norm.mono sub))
    simpa only [mem_univ,true_and,and_true,roughClose,X] using hit

open Rotation
universe v
set_option maxHeartbeats 5000000 in
theorem proposition_2_6_rough_event
    {M : ℝ} (hm : 1 ≤ M) {a T R C A₀ q : ℝ} (data : RoughFieldData a T)
    (hR : 0 < R) (hC : 0 < C) (hA : 1 ≤ A₀) (hq : 0 ≤ q) :
    let B := data.field
    let h0 : 0 ∈ Icc (-a) T := ⟨neg_nonpos.mpr data.ha.le,data.ha.le.trans data.haT⟩
    let Q := Metric.closedBall (0 : PhasePoint) C
    ∀ᶠ N : ℝ in atTop,
    (let δ := roughDelta N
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
      (act (r,z)).1 ∈ Icc δ (T-δ) → ∀ t, F y (act (r,z)) t = matrix r (F y z t)),
    (8 ≤ (treePath Dtree htree l r).edges.countP (roughExteriorEdge free) ∨
      ((∀ y, roughPathPin Dtree htree root₀ s(l,r) y → free y) ∧
      (chordCycleLen Dtree s(l,r) ≤ 300 → roughOneHard Dtree htree root₀ H s(l,r)))) →
    let E := {p | roughGlobal Dtree htree root₀ B g h0 (fun _ => z) valid C p ∧
      roughClose Dtree htree root₀ B g h0 (fun _ => z) η l r p ∧
      (¬ 8 ≤ (treePath Dtree htree l r).edges.countP (roughExteriorEdge free) →
        chordCycleLen Dtree s(l,r) ≤ 300 →
        p ∈ roughCycleTest Dtree htree root₀ H B g h0 (fun _ => z) valid Qe C η l r)}
    MeasurableSet E ∧
    let J := ENNReal.ofReal M ^ Fintype.card X
    Measure.pi (fun x : Subtype free => ν x) (roughPinSection free fixed E) ≤
      2 * ENNReal.ofReal (N ^ (-roughD0)) * J * J * J * J) ∧
    (let δ := roughDelta N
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
      (act (r,z)).1 ∈ Icc δ (T-δ) → ∀ t, F y (act (r,z)) t = matrix r (F y z t)),
    (∀ l r, s(l,r) ∈ chords → chordCycleLen Dtree s(l,r) ≤ 300 →
      roughOneHard Dtree htree root₀ H s(l,r)) →
    let E := {p | roughGlobal Dtree htree root₀ B g h0 (fun _ => z) valid C p ∧
      ∀ l r, s(l,r) ∈ chords → roughClose Dtree htree root₀ B g h0 (fun _ => z) η l r p ∧
        (chordCycleLen Dtree s(l,r) ≤ 300 →
        p ∈ roughCycleTest Dtree htree root₀ H B g h0 (fun _ => z) valid Qe C η l r)}
    MeasurableSet E ∧
    let n := Fintype.card X
    Measure.pi ν E ≤ (4 * ENNReal.ofReal M ^ 3)^n *
      ENNReal.ofReal (N ^ (-roughD0 * r))) := by
  intro B h0 Q
  filter_upwards [proposition_2_6_rough_field.{v} hm data hR hC hA hq,
    eventually_ge_atTop (1:ℝ)] with N bounds hN
  obtain ⟨single,many⟩ := bounds
  have hpos : 0 < N := by linarith
  constructor
  · intro δ η h D X _ _ Dt ht _ rt l r ne na free _ fixed closed H matchH F hi hf g z ν _ m' _ hν dom
      valid mv Qe mq support inv pin kick equiv htest E
    have hη : 0 ≤ η := (mul_pos hC (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hpos _) _)).le
    have hg := (roughIncident_inputs Dt ht rt H F hi hf).2.1
    obtain ⟨mg,mc⟩ := roughGlobal_measurable Dt ht rt B g h0 (fun _ => z) valid C η hg mv
    have me : MeasurableSet E := by
      unfold E
      rw [setOf_and]
      apply mg.inter
      rw [setOf_and]
      apply (mc l r).inter
      simp only [setOf_forall]
      refine MeasurableSet.iInter fun cnt => MeasurableSet.iInter fun len => ?_
      exact roughCycleTest_measurable Dt ht rt H B g h0 (fun _ => z) valid Qe C η l r hg mv mq
        h0.2 hη ((htest.resolve_left cnt).2 len)
    refine ⟨me,single Dt ht rt l r ne na free fixed closed H matchH F hi hf z ν m' hν dom
      valid mv Qe mq support inv pin kick equiv E me ?_ ?_ ?_⟩
    · intro p hp x
      obtain ⟨hv,hx,_⟩ := hp.1 x
      exact ⟨hv,(support x _ hv).1,(support x _ hv).2,hx⟩
    · intro p hp
      refine ⟨fun x t => (hp.1 x).2.2 t t.property,?_⟩
      obtain ⟨t,ht',hit⟩ := hp.2.1
      exact ⟨⟨t,ht'⟩,hit⟩
    · by_cases cnt : 8 ≤ (treePath Dt ht l r).edges.countP (roughExteriorEdge free)
      · exact Or.inl cnt
      obtain ⟨path,one⟩ := htest.resolve_left cnt
      exact Or.inr ⟨path,fun len => ⟨one len,fun p hp => (hp.2.2 cnt len).2.2.2⟩⟩
  · intro δ η h D X _ _ Dt ht _ rt P r m hr fan chords hc hk H matchH F hi hf g z ν _ m' _ hν dom
      valid mv Qe mq support inv pin kick equiv htest E
    have hη : 0 ≤ η := (mul_pos hC (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hpos _) _)).le
    have hg := (roughIncident_inputs Dt ht rt H F hi hf).2.1
    obtain ⟨mg,mc⟩ := roughGlobal_measurable Dt ht rt B g h0 (fun _ => z) valid C η hg mv
    have me : MeasurableSet E := by
      unfold E
      rw [setOf_and]
      apply mg.inter
      simp only [setOf_forall,setOf_and]
      refine MeasurableSet.iInter fun l => MeasurableSet.iInter fun r =>
        MeasurableSet.iInter fun mem => (mc l r).inter (MeasurableSet.iInter fun len => ?_)
      exact roughCycleTest_measurable Dt ht rt H B g h0 (fun _ => z) valid Qe C η l r hg mv mq
        h0.2 hη (htest l r mem len)
    refine ⟨me,many Dt ht rt P hr fan chords hc hk H matchH F hi hf z ν m' hν dom
      valid mv Qe mq support inv pin kick equiv E me ?_ ?_ ?_⟩
    · intro p hp x
      obtain ⟨hv,hx,_⟩ := hp.1 x
      exact ⟨hv,(support x _ hv).1,(support x _ hv).2,hx⟩
    · intro p hp
      refine ⟨fun x t => (hp.1 x).2.2 t t.property,?_⟩
      intro l r mem
      obtain ⟨t,ht',hit⟩ := (hp.2 l r mem).1
      exact ⟨⟨t,ht'⟩,hit⟩
    · exact fun l r mem len => ⟨htest l r mem len,fun p hp => ((hp.2 l r mem).2 len).2.2.2⟩
end CoulombR3.Section2
