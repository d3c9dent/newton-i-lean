import CoulombR3.Section2.RoughSO3
open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal RealInnerProductSpace Sym2
namespace CoulombR3.Section2
open CoulombR3.Section1

/-- The positive-time field in §2.6. Both negative-time extensions are zero. -/
structure RoughFieldData (a T : ℝ) where
  ha : 0 < a
  haT : a ≤ T
  hT : T ≤ 1
  E : ℝ → R3 → R3
  J : ℝ → R3 → R3 →L[ℝ] R3
  Hess : ℝ → R3 → R3 →L[ℝ] (R3 →L[ℝ] R3)
  C : ℝ
  D : ℝ → ℝ
  pos : 0 ≤ C
  nn : ∀ t, 0 ≤ D t
  neg : ∀ t < 0, D t = 0
  integrable : IntegrableOn D (Icc 0 T)
  budget : ∫ t in Icc 0 T, (t+a)*D t ≤ 1/16
  ce : ContinuousOn (uncurry E) (Icc 0 T ×ˢ univ)
  cj : ContinuousOn (uncurry J) (Icc 0 T ×ˢ univ)
  de : ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (E t) (J t x) x
  dj : ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (J t) (Hess t x) x
  be : ∀ t ∈ Icc 0 T, ∀ x, ‖E t x‖ ≤ C
  bj : ∀ t ∈ Icc 0 T, ∀ x, ‖J t x‖ ≤ C
  bd : ∀ t ∈ Icc 0 T, ∀ x, ‖J t x‖ ≤ D t
  bh : ∀ t ∈ Icc 0 T, ∀ x, ‖Hess t x‖ ≤ C
  sym : ∀ t ∈ Icc 0 T, ∀ x u v, ⟪J t x u,v⟫ = ⟪u,J t x v⟫

namespace RoughFieldData
noncomputable section
variable {a T : ℝ} (F : RoughFieldData a T)
open scoped Classical
def extend {Y : Type} [Zero Y] (T : ℝ) (f : ℝ → R3 → Y) (t : ℝ) (x : R3) :=
  if t ∈ Icc 0 T then f t x else 0

theorem measurable_extend {Y : Type} [Zero Y] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {f : ℝ → R3 → Y} (h : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) :
    Measurable (uncurry (extend T f)) := by
  have he : uncurry (extend T f) = (Icc 0 T ×ˢ (univ : Set R3)).piecewise (uncurry f) 0 := by
    ext p
    simp [piecewise,uncurry,extend]
  rw [he]
  exact h.measurable_piecewise continuous_zero.continuousOn (measurableSet_Icc.prod MeasurableSet.univ)

theorem lip_bound {t d : ℝ} (ht : t ∈ Icc 0 T) (h : ∀ x, ‖F.J t x‖ ≤ d) (x y : R3) :
    ‖F.E t x - F.E t y‖ ≤ d * ‖x-y‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (F.de t ht z).hasFDerivWithinAt) (fun z _ => h z) (convex_univ) (mem_univ y) (mem_univ x)

def field : RoughSpatialField where
  value := extend T F.E
  spatial := extend T F.J
  bound := F.C
  lip := F.C
  remainder := F.C
  bound_nonneg := F.pos
  lip_nonneg := F.pos
  remainder_nonneg := F.pos
  measurable_value := measurable_extend F.ce
  measurable_spatial := measurable_extend F.cj
  value_bound t x := by
    by_cases ht : t ∈ Icc 0 T
    · simpa [extend,ht] using F.be t ht x
    · simpa [extend,ht] using F.pos
  value_lipschitz t x y := by
    by_cases ht : t ∈ Icc 0 T
    · simpa [extend,ht] using F.lip_bound ht (F.bj t ht) x y
    · simpa [extend,ht] using mul_nonneg F.pos (norm_nonneg (x-y))
  spatial_bound t x := by
    by_cases ht : t ∈ Icc 0 T
    · simpa [extend,ht] using F.bj t ht x
    · simpa [extend,ht] using F.pos
  spatial_taylor t x y := by
    by_cases ht : t ∈ Icc 0 T
    · simp only [extend,if_pos ht,sq,← mul_assoc]
      apply Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun z _ => (F.de t ht z).hasFDerivWithinAt) _
        (convex_closedBall x ‖y-x‖) (Metric.mem_closedBall_self (norm_nonneg _))
        (by rw [Metric.mem_closedBall,dist_eq_norm])
      intro z hz
      have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun u _ => (F.dj t ht u).hasFDerivWithinAt) (fun u _ => F.bh t ht u)
        convex_univ (mem_univ x) (mem_univ z)
      rw [Metric.mem_closedBall,dist_eq_norm] at hz
      exact h.trans (mul_le_mul_of_nonneg_left hz F.pos)
    · simpa [extend,ht] using mul_nonneg F.pos (sq_nonneg ‖y-x‖)

def short : RoughShortField F.field a T where
  drift := F.D
  tbar_pos := F.ha
  tbar_le := F.haT
  T_le := F.hT
  nonneg := F.nn
  zero_neg := F.neg
  integrable := F.integrable
  budget := F.budget
  bound t ht x y := by
    by_cases h : t ∈ Icc 0 T
    · simpa [field,extend,h] using F.lip_bound h (F.bd t h) x y
    · simpa [field,extend,h] using mul_nonneg (F.nn t) (norm_nonneg (x-y))
end
end RoughFieldData

open Rotation
universe v
set_option maxHeartbeats 4800000 in
theorem proposition_2_6_rough_field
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
      ENNReal.ofReal (N ^ (-roughD0 * r))) := by
  intro B h0 Q
  refine proposition_2_6_rough_SO3.{v} hm B data.short h0 h0.2 hR hC hA hq ?_ ?_ ?_
    measurableSet_closedBall (isCompact_closedBall (0 : PhasePoint) C).measure_lt_top
  · intro t _ x u w
    by_cases ht : t ∈ Icc 0 T
    · simpa [B,RoughFieldData.field,RoughFieldData.extend,ht] using data.sym t ht x u w
    · simp [B,RoughFieldData.field,RoughFieldData.extend,ht]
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
end CoulombR3.Section2
