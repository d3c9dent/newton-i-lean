import NewtonI.Rough.Field

open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal NNReal Interval Topology Sym2 RealInnerProductSpace Classical
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Rough
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

open Rotation
universe v
set_option maxHeartbeats 4800000 in
theorem field_estimate
    {M : ℝ} (hm : 1 ≤ M) {a T R C A₀ q : ℝ} (data : RoughFieldData a T)
    (hR : 0 < R) (hC : 0 < C) (hA : 1 ≤ A₀) (hq : 0 ≤ q) :
    let B := data.field
    let h0 : 0 ∈ Icc (-a) T := ⟨neg_nonpos.mpr data.ha.le,data.ha.le.trans data.haT⟩
    let Q := Metric.closedBall (0 : PhasePoint) C
    ∀ {N : ℝ}, Fits data N → R ≤ cap N → C ≤ cap N → A₀ * Real.log N ^ q ≤ cap N → M ≤ cap N →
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
      2 * ENNReal.ofReal (N ^ (-double)) * J * J * J * J) ∧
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
      ENNReal.ofReal (N ^ (-double * r))) := by
  intro B h0 Q N ok rΛ cΛ dΛ mΛ
  refine physical.{v} hm B data.short h0 h0.2 hR hC hA hq (symmetric data) ?_ ?_
    measurableSet_closedBall (isCompact_closedBall (0 : PhasePoint) C).measure_lt_top
    ok.1 rΛ cΛ dΛ (phase_box data ok hC cΛ) ok.2 mΛ
  · intro t ht x
    rw [interior_Icc] at ht
    apply (continuousAt_const (y := (0 : R3 →L[ℝ] R3))).congr
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds ht.2)] with p hp
    have hn : p.1 ∉ Icc 0 T := fun h => not_lt.mpr h.1 hp
    simp [uncurry,B,RoughFieldData.field,RoughFieldData.extend,hn]
  · intro t ht x
    have mem : Icc 0 T ×ˢ (univ : Set R3) ∈ nhds (t,x) :=
      prod_mem_nhds (mem_interior_iff_mem_nhds.mp ht) univ_mem
    apply (data.cj.continuousAt mem).congr
    filter_upwards [mem] with p hp
    have h : p.1 ∈ Icc 0 T := hp.1
    simp [uncurry,B,RoughFieldData.field,RoughFieldData.extend,h]
end
end NewtonI.Rough
