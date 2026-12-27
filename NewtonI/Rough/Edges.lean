import NewtonI.Rough.Event
import CoulombR3.Section2.RoughEdges

open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal NNReal Interval Topology Sym2 RealInnerProductSpace Classical
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Rough
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

private theorem edgeCost {X : Type*} [Fintype X] (D : SimpleGraph X)
    (ht : D.IsTree) [DecidableRel D.Adj] {l r : X} (hne : l ≠ r)
    {M : ℝ} (hm : 1 ≤ M) (a : ℝ≥0∞) :
    let m := ENNReal.ofReal M
    let n := Fintype.card X
    let J := m^n
    2*a*J*J*J*J ≤ roughEdgeCost M ^ D.edgeFinset.card * a ∧
    (4*m^3)^n*a ≤ roughEdgeCost M ^ D.edgeFinset.card * a := by
  intro m n J
  have hn : 1 < n := Fintype.one_lt_card_iff.mpr ⟨l,r,hne⟩
  have hm' : 1 ≤ m := by simpa [m] using ENNReal.ofReal_le_ofReal hm
  have h4 : (1:ℝ≥0∞) ≤ 4 := by norm_num
  have key : (4*m^4)^n ≤ roughEdgeCost M ^ D.edgeFinset.card := by
    unfold roughEdgeCost
    rw [← pow_mul]
    have he : D.edgeFinset.card + 1 = n := ht.card_edgeFinset
    exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h4 (one_le_pow₀ hm')) (by omega)
  constructor
  · have h2 : (2:ℝ≥0∞) ≤ 4^n := by
      exact (by norm_num : (2:ℝ≥0∞) ≤ 4^1).trans (pow_le_pow_right₀ h4 hn.le)
    apply le_trans _ (mul_le_mul_left key a)
    rw [mul_pow,← pow_mul, Nat.mul_comm 4, pow_mul]
    calc
      _ = 2*J^4*a := by ring
      _ ≤ _ := by gcongr
  · exact mul_le_mul_left ((pow_le_pow_left' (mul_le_mul_right
        (pow_le_pow_right₀ hm' (by norm_num : 3 ≤ 4)) 4) n).trans key) a

open Rotation
universe v
set_option linter.unusedVariables false in
set_option maxHeartbeats 5000000 in
theorem edges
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
    (8 ≤ (treePath Dtree htree l r).edges.countP (roughExteriorEdge free) ∨
      ((∀ y, roughPathPin Dtree htree root₀ s(l,r) y → free y) ∧
      (chordCycleLen Dtree s(l,r) ≤ 300 → roughOneHard Dtree htree root₀ H s(l,r)))) →
    let E := {p | roughGlobal Dtree htree root₀ B g h0 (fun _ => z) valid C p ∧
      roughClose Dtree htree root₀ B g h0 (fun _ => z) η l r p ∧
      (¬ 8 ≤ (treePath Dtree htree l r).edges.countP (roughExteriorEdge free) →
        chordCycleLen Dtree s(l,r) ≤ 300 →
        p ∈ roughCycleTest Dtree htree root₀ H B g h0 (fun _ => z) valid Qe C η l r)}
    MeasurableSet E ∧
    Measure.pi (fun x : Subtype free => ν x) (roughPinSection free fixed E) ≤
      roughEdgeCost M ^ Dtree.edgeFinset.card * ENNReal.ofReal (N ^ (-double))) ∧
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
    Measure.pi ν E ≤ roughEdgeCost M ^ Dtree.edgeFinset.card *
      ENNReal.ofReal (N ^ (-double * r))) := by
  intro B h0 Q N ok rΛ cΛ dΛ mΛ
  have bounds := event.{v} hm data hR hC hA hq ok rΛ cΛ dΛ mΛ
  obtain ⟨single,many⟩ := bounds
  constructor
  · intro δ η h D X _ _ Dt ht _ rt l r ne na free _ fixed closed H matchH F hi hf g z ν _ m' _ hν dom
      valid mv Qe mq support inv pin kick equiv htest E
    obtain ⟨me,hb⟩ := single Dt ht rt l r ne na free fixed closed H matchH F hi hf z ν m' hν dom
      valid mv Qe mq support inv pin kick equiv htest
    exact ⟨me,hb.trans (edgeCost Dt ht ne hm _).1⟩
  · intro δ η h D X _ _ Dt ht _ rt P r m hr fan chords hc hk H matchH F hi hf g z ν _ m' _ hν dom
      valid mv Qe mq support inv pin kick equiv htest E
    obtain ⟨me,hb⟩ := many Dt ht rt P hr fan chords hc hk H matchH F hi hf z ν m' hν dom
      valid mv Qe mq support inv pin kick equiv htest
    obtain ⟨e,he⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by unfold packK; omega) hk)
    obtain ⟨l,w,_,ne,_⟩ := hc e he
    exact ⟨me,hb.trans (edgeCost Dt ht ne hm _).2⟩
end
end NewtonI.Rough
