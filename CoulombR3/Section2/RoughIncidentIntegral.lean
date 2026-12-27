import CoulombR3.Section2.RoughIncident
open Set SimpleGraph Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Sym2
namespace CoulombR3.Section2
open CoulombR3.Section1
universe u

set_option maxHeartbeats 900000 in
theorem rough_incident_integral {As qs M : ℝ} (hs : 0 ≤ As) (hm : 1 ≤ M) {a b T R C A q : ℝ} (B : RoughSpatialField)
    (h0 : 0 ∈ Icc a b) (hTb : T ≤ b) (hT : 0 ≤ T) (hR : 0 < R)
    (hC : 0 < C) (hA : 1 ≤ A) (hq : 0 ≤ q)
    (hSym : ∀ t ∈ Icc a b, ∀ z x y, ⟪B.spatial t z x, y⟫ = ⟪x, B.spatial t z y⟫)
    (hNeg : ∀ t ∈ interior (Icc a 0), ∀ x, ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hPos : ∀ t ∈ interior (Icc 0 b), ∀ x, ContinuousAt (Function.uncurry B.spatial) (t,x))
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
      (hi : ∀ x p, IntegrableOn (F x p) (Icc a b)),
    (∀ x, Measurable (Function.uncurry (F x))) →
    let g := roughIncident Dtree htree root₀ H F hi
    ∀ (z : PhasePoint)
      (ν : X → Measure RoughPin) [∀ x, IsFiniteMeasure (ν x)]
      (m : X → Measure R3) [∀ x, IsProbabilityMeasure (m x)],
    (∀ x, ν x univ ≤ ENNReal.ofReal M) →
    (∀ x (hx : 0 < Dtree.dist root₀ x), ¬ H.Adj (treeParent Dtree htree root₀ x hx) x →
      ν x ≤ ENNReal.ofReal D •
        (((volume : Measure ℝ).restrict (Icc a b)).prod ((m x).prod (roughPinVelocityLaw R)))) →
    ∀ E : Set (X → RoughPin), MeasurableSet E →
    (∀ p ∈ E, ∀ x, (p x).1 ∈ Icc a b ∧ ‖(p x).2.2‖ ≤ R ∧
      (roughArrayForest Dtree htree root₀ (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x ∈ Q) →
    (∀ p ∈ E,
      let Y := fun x (t : Icc a b) => B.transport ((g p).integrable x) ⟨0,h0⟩
        ((roughArrayForest Dtree htree root₀ (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x) t
      (∀ x t, ‖(Y x t).2‖ ≤ C) ∧
      ∀ x y, s(x,y) ∈ chords → ∃ t : Icc 0 T,
        let t' : Icc a b := ⟨t,h0.1.trans t.property.1,t.property.2.trans hTb⟩
        ‖(Y x t').1 - (Y y t').1‖ ≤ η) →
    ∀ (l d i j : Sym2 X → X) (Qe : Sym2 X → RoughPin → ℝ),
    let test := fun e => roughPathEvent Dtree htree root₀ B g h0 (fun _ => z)
      e (l e) (d e) (i e) (j e) (Qe e) T C C η
    (∀ e ∈ chords, chordCycleLen Dtree e ≤ 300 →
      let S := chordCycleVerts Dtree htree e
      Measurable (Qe e) ∧ (l e ∈ S ∧ d e ∈ S ∧ i e ∈ S ∧ j e ∈ S) ∧ E ⊆ test e ∧
      ∃ F : Subtype (roughPathPin Dtree htree root₀ e) → Set (X → RoughPin),
        test e ⊆ ⋃ x, F x ∧ (∀ x, MeasurableSet (F x)) ∧
        ∀ x p, ν x.val {z | Function.update p x.val z ∈ F x} ≤
          ENNReal.ofReal (As * Real.log N ^ qs * δ)) →
    let n := Fintype.card X
    Measure.pi ν E ≤ (4 * ENNReal.ofReal M ^ 3)^n *
      ENNReal.ofReal (N ^ (-roughD0 * r)) := by
  filter_upwards [rough_packed_integral.{u} (qs := qs) hs hm B h0 hTb hT hR hC hA hq
    hSym hNeg hPos hQ hQfin] with N h
  intro δ η D X _ _ Dt ht _ rt P r m₀ hr fan chords hc hk H matchH F hi hf g z ν _ m _ hν hdom
  obtain ⟨hforce,hg,hloc⟩ := roughIncident_inputs Dt ht rt H F hi hf
  exact h Dt ht rt P hr fan chords hc hk H matchH g z ν m hν hdom hforce hg hloc
end CoulombR3.Section2
