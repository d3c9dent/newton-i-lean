import CoulombR3.Section2.RoughProposition
open Set SimpleGraph MeasureTheory Function Filter
open scoped ENNReal Sym2 RealInnerProductSpace InnerProductSpace
namespace CoulombR3.Section2
open CoulombR3.Section1
noncomputable section
namespace Rotation
abbrev Op := R3 →L[ℝ] R3
abbrev O := unitary Op
local instance : ContinuousStar Op := ⟨(ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := R3) (F := R3)).continuous⟩
def SO : Subgroup O where
  carrier := {g | g.val.det = 1}
  one_mem' := LinearMap.det_id
  mul_mem' := by
    intro g h hg hh
    change g.val.det = 1 at hg
    change h.val.det = 1 at hh
    change LinearMap.det (g.val.toLinearMap ∘ₗ h.val.toLinearMap) = 1
    rw [LinearMap.det_comp]
    exact (congrArg₂ (· * ·) hg hh).trans (one_mul _)
  inv_mem' := by
    intro g hg
    change g.val.det = 1 at hg
    have he : (g⁻¹).val.det * g.val.det = 1 := by
      change LinearMap.det (g⁻¹).val.toLinearMap * LinearMap.det g.val.toLinearMap = _
      rw [← LinearMap.det_comp]
      change (g⁻¹*g).val.det = _
      rw [inv_mul_cancel]
      exact LinearMap.det_id
    rwa [hg,mul_one] at he

instance : IsTopologicalGroup SO := inferInstance
local instance : CompactSpace O := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Op) 1).of_isClosed_subset isClosed_unitary
  intro x hx
  simpa [Metric.mem_closedBall] using (CStarRing.norm_of_mem_unitary hx).le
instance : CompactSpace SO := by
  apply isCompact_iff_compactSpace.mp
  exact (isClosed_eq (ContinuousLinearMap.continuous_det.comp
    (continuous_subtypeVal : Continuous (fun g : O => g.val))) continuous_const).isCompact
instance : MeasurableSpace SO := borel SO
instance : BorelSpace SO := ⟨rfl⟩
def haar : Measure SO := Measure.haarMeasure ⟨⟨univ,isCompact_univ⟩,by simp⟩
instance : IsProbabilityMeasure haar := ⟨Measure.haarMeasure_self⟩
instance : Measure.IsMulLeftInvariant haar := by unfold haar; infer_instance
def matrix (g : SO) : Op := g.val.val
theorem cont : Continuous matrix := continuous_subtypeVal.comp continuous_subtypeVal
theorem iso (g : SO) : Isometry (matrix g) :=
  (Unitary.linearIsometryEquiv g.val).isometry
theorem transitive (x y : R3) (h : ‖x‖ = ‖y‖) : ∃ g : SO, matrix g x = y := by
  by_cases he : x = y
  · exact ⟨1,he⟩
  have hy : y ≠ 0 := by
    intro hz
    rw [hz,norm_zero,norm_eq_zero] at h
    exact he (h.trans hz.symm)
  have hn : (ℝ ∙ y)ᗮ ≠ ⊥ := by
    intro ht
    have eq := (ℝ ∙ y).finrank_add_finrank_orthogonal
    rw [ht,finrank_span_singleton hy] at eq
    norm_num [R3] at eq
  obtain ⟨z,hz,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hfix : y ∈ (ℝ ∙ z)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hz
  let f := (ℝ ∙ (x-y))ᗮ.reflection
  let k := (ℝ ∙ z)ᗮ.reflection
  let g : O := Unitary.linearIsometryEquiv.symm (f.trans k)
  have det : g.val.det = 1 := by
    change LinearMap.det (k.toLinearMap ∘ₗ f.toLinearMap) = 1
    rw [LinearMap.det_comp]
    unfold k f
    rw [Submodule.det_reflection,Submodule.det_reflection]
    rw [(ℝ ∙ z).orthogonal_orthogonal,(ℝ ∙ (x-y)).orthogonal_orthogonal,
      finrank_span_singleton hne,finrank_span_singleton (sub_ne_zero.mpr he)]
    norm_num
  refine ⟨⟨g,det⟩,?_⟩
  change k (f x) = y
  rw [show f x = y from Submodule.reflection_sub h]
  exact Submodule.reflection_mem_subspace_eq_self hfix

def act (p : SO × RoughPin) : RoughPin :=
  (p.2.1,matrix p.1 p.2.2.1,matrix p.1 p.2.2.2)

theorem act_cont : Continuous act := by
  unfold act
  have h := cont
  fun_prop

theorem orbit (x : R3) : Measurable fun r => matrix r x :=
  (cont.clm_apply continuous_const).measurable
end Rotation

open Rotation
universe v
set_option maxHeartbeats 4800000 in
theorem proposition_2_6_rough_SO3
    {M : ℝ} (hm : 1 ≤ M) {a T R C A₀ q : ℝ} (B : RoughSpatialField)
    (HB : RoughShortField B a T) (h0 : 0 ∈ Icc (-a) T) (hT : 0 ≤ T) (hR : 0 < R)
    (hC : 0 < C) (hA : 1 ≤ A₀) (hq : 0 ≤ q)
    (hSym : ∀ t ∈ Icc (-a) T, ∀ z x y, ⟪B.spatial t z x, y⟫ = ⟪x, B.spatial t z y⟫)
    (hNeg : ∀ t ∈ interior (Icc (-a) 0), ∀ x, ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hPos : ∀ t ∈ interior (Icc 0 T), ∀ x, ContinuousAt (Function.uncurry B.spatial) (t,x))
    {Q : Set PhasePoint} (hQ : MeasurableSet Q) (hQfin : (volume : Measure PhasePoint) Q < ⊤) :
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
  exact proposition_2_6_rough.{0,v} haar matrix act act_cont.measurable
    (fun _ _ => rfl) orbit (fun _ _ _ => rfl) iso (fun g => map_zero (matrix g))
    transitive hm B HB h0 hT hR hC hA hq hSym hNeg hPos hQ hQfin
end
end CoulombR3.Section2
