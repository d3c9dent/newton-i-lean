import NewtonI.Coarse.Full
import NewtonI.Coarse.Frozen

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq

variable {n : ℕ} {H : Full n} {q : Branch H} {x y z : H.verts}
  {o : Orientation q} {v : Times q} {use : Set (Ed q)}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
  {ask short : H.verts → H.verts → Prop}
  {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
  {M₀ r₀ : ℕ} {free : H.verts → Prop}
variable {B : Kit}

variable {τ : ℝ} {tag : Set (Ed q)} {I : Type} [Fintype I]
  {data : RoughFieldData B.Tbar B.T} {r : ℕ}
  {anchor : (Ed q → RoughPin) → ℝ} {a : Ed q → RoughPin}
  {E : Set (Config (Ed q))}
  {J : H.coe.Subgraph} {ξ : J.verts} {cut : Option (Sym2 J.verts)}
  {s₁ : ℝ} {fixed : {v // ¬outside J v} → RoughPin} {pins : Subtype (outside J) → RoughPin}
  {z₄ : PhasePoint}

abbrev Exterior (tree : q.tree.IsTree) (J : H.coe.Subgraph) (x : H.verts) :=
  {i : SingleList q // s(i.val.2.1,i.val.2.2) ∉ J.edgeSet ∧ Stable J x i.val.1 ∧
    (singleDesk tree x i.val.1 (outside J) i.val.2.1 i.val.2.2).sound}

def outsideDesk (l : Exterior tree J x) :=
  singleDesk tree x l.val.val.1 (outside J) l.val.val.2.1 l.val.val.2.2

def fixedDesk (B : Kit) (L : RoughSpatialField)
    (l : Exterior tree J x) (z : PhasePoint) (s : ℝ) (a : Ed q → RoughPin) :=
  let f := interiorPins tree x J a
  let j := outsideDesk l
  roughPinSection (outside J) f
    (j.event B L (image39 B L j (receive (outside J) f 0) s z))
theorem Certified.conditional (c : Certified B data n) (r : x ∈ J.verts)
    (sub : q.tree ≤ H.coe) (t : Held tree J) (law : Chargeable B τ tag ν)
    {F : Set (Subtype (outside J) → RoughPin)}
    (test : ∀ u ∈ F, ∃ σ l m, H.coe.Adj l m ∧ ¬ q.tree.Adj l m ∧ s(l,m) ∉ J.edgeSet ∧
      Stable J x σ ∧
      let j := singleDesk tree x σ (outside J) l m
      let p := receive (outside J) (interiorPins tree x J a) u
      j.sound ∧ p ∈ j.event B data.field (image39 B data.field j p s₁ z₄)) :
    Measure.pi (fun y : Subtype (outside J) => ν (freeEdge tree x r y)) F ≤
      price B.M τ n H.edgeSet.ncard 1 (taxes tag (freeEdge tree x r)) := by
  let I := Exterior tree J x
  have card : Fintype.card I ≤ 8^H.edgeSet.ncard :=
    (Fintype.card_subtype_le _).trans (single_count tree sub)
  let μ := assign tree x (reduced τ tag ν)
  have l : ProductLaw B x μ := assignment tree x law
  let P := Measure.pi fun y : Subtype (outside J) => μ y
  let R (i : I) := fixedDesk B data.field i z₄ s₁ a
  have cov : F ⊆ ⋃ i : I, R i := by
    intro u h
    obtain ⟨σ,v,w,d,e,f,g,h,k⟩ := test u h
    let j := singleDesk tree x σ (outside J) v w
    let i : I := ⟨⟨(σ,v,w),d,e⟩,f,g,h⟩
    let a₀ := interiorPins tree x J a
    refine mem_iUnion.mpr ⟨i,?_⟩
    change receive (outside J) a₀ u ∈ j.event B data.field
      (image39 B data.field j (receive (outside J) a₀ 0) s₁ z₄)
    rw [←fixed_image B data.field j g a₀ u]
    exact k
  have f : P F ≤ (Fintype.card I:ℝ≥0∞) * cost B q 1 := by
    have b (i : I) : P (R i) ≤ cost B q 1 :=
      c.valid.single tree x i.val.val.1 (outside J) _ _ (t.closed r)
        (t.usable_out r i.val.property.1 i.val.property.2 i.property.1)
        i.property.2.2 μ l _ _
    exact le_trans (measure_mono cov) <|
      (measure_iUnion_fintype_le P R).trans
        ((Finset.sum_le_sum fun i _ => b i).trans (by simp))
  rw [law.pay c.pos (freeEdge tree x r),smul_apply,smul_eq_mul,←free_law tree r]
  refine le_trans ?_ (total c.fit c.budget q τ _ 1 (Fintype.card I) le_rfl sub card)
  have u : cost B q 1 ≤ max 1 (ballCost B)*cost B q 1 :=
    le_mul_of_one_le_left bot_le (le_max_left ..)
  exact mul_le_mul' le_rfl (f.trans (mul_le_mul' le_rfl u))

end
end NewtonI.Coarse
