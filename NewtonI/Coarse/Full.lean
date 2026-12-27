import NewtonI.Coarse.Cost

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

structure Certified (B : Kit) (data : RoughFieldData B.Tbar B.T) (n : ℕ) : Prop where
  fit : Rough.Fits data n
  budget : Room B n

namespace Certified
variable (c : Certified B data n)
include c
lemma valid : Pass B data.field n := ticket data c.fit c.budget
lemma pos : 0 < (n:ℝ) := zero_lt_one.trans_le c.fit.1.toLarge.ge

theorem full (tree : q.tree.IsTree) (sub : q.tree ≤ H.coe) (away : Away o x)
    (menu : I → Desk q x) (count : Fintype.card I ≤ 8^H.edgeSet.ncard)
    (hr : 1 ≤ r) (law : Chargeable B τ tag ν) (me : MeasurableSet E)
    (test : ∀ a z, (a,z) ∈ E → ∃ i, (menu i).sound ∧
      plant tree away a ∈ (menu i).event B data.field
        (image39 B data.field (menu i) (plant tree away a) (anchor a) z))
    (bound : ∀ i, (menu i).sound → ∀ μ, ProductLaw B x μ → ∀ z,
      Measure.pi μ ((menu i).event B data.field z) ≤ cost B q r) :
    ((Measure.pi ν).prod volume) E ≤ price B.M τ n H.edgeSet.ncard r (taxes tag id) := by
  let J := {i : I // (menu i).sound}
  let := fun i => (law i).fin
  have b := assignment tree x law
  have s := blend (fun i : J => menu i.val) tree away data (reduced τ tag ν) anchor E me
    (r₀:=r) (by
      intro a z h
      obtain ⟨i,g,f⟩ := test a z h
      exact ⟨⟨i,g⟩,f⟩) b (fun i => bound i i.property _ b)
  have eq : Measure.pi ν = ENNReal.ofReal ((n:ℝ)^(13*τ*taxes tag id)) •
      Measure.pi (reduced τ tag ν) := law.pay c.pos id
  rw [eq,Measure.prod_smul_left,Measure.smul_apply,smul_eq_mul]
  have card := (Fintype.card_le_of_injective (fun i : J => i.val) Subtype.val_injective).trans count
  refine le_trans ?_ (total c.fit c.budget q τ _ r _ hr sub card)
  exact mul_le_mul' le_rfl (s.trans
    (mul_le_mul' le_rfl (mul_le_mul' (le_max_right ..) le_rfl)))

theorem one (tree : q.tree.IsTree) (sub : q.tree ≤ H.coe) (away : Away o x)
    (law : Chargeable B τ tag ν) (me : MeasurableSet E)
    (test : ∀ a z, (a,z) ∈ E → ∃ σ l r, H.coe.Adj l r ∧ ¬ q.tree.Adj l r ∧
      let j := singleDesk tree x σ (except x) l r
      j.sound ∧ plant tree away a ∈ j.event B data.field
        (image39 B data.field j (plant tree away a) (anchor a) z)) :
    ((Measure.pi ν).prod volume) E ≤ price B.M τ n H.edgeSet.ncard 1 (taxes tag id) := by
  let menu (i : SingleList q) := singleDesk tree x i.val.1 (except x) i.val.2.1 i.val.2.2
  refine c.full (anchor:=anchor) tree sub away menu (single_count tree sub) le_rfl law me ?_ ?_
  · intro a z h
    obtain ⟨σ,l,r,u,v,f⟩ := test a z h
    exact ⟨⟨(σ,l,r),u,v⟩,f⟩
  intro i s μ h
  exact c.valid.unfixed tree x _ _ i.property.1.ne i.property.2 s h

theorem many (tree : q.tree.IsTree) (sub : q.tree ≤ H.coe) (away : Away o x)
    (hr : 1 ≤ r) (law : Chargeable B τ tag ν) (me : MeasurableSet E)
    (test : ∀ a z, (a,z) ∈ E → ∃ σ J, J ⊆ CoulombR3.Section3.Coordinates.edges H.coe ∧
      Packed tree r M₀ J ∧
      let j := manyDesk tree x σ J
      j.sound ∧ plant tree away a ∈ j.event B data.field
        (image39 B data.field j (plant tree away a) (anchor a) z)) :
    ((Measure.pi ν).prod volume) E ≤ price B.M τ n H.edgeSet.ncard r (taxes tag id) := by
  let menu (i : ManyList tree r M₀) := manyDesk tree x i.val.1 i.val.2.val
  have cnt : Fintype.card (ManyList tree r M₀) ≤ 8^H.edgeSet.ncard :=
    (Fintype.card_subtype_le _).trans (choices q tree sub).2
  refine c.full (anchor:=anchor) tree sub away menu cnt hr law me ?_ ?_
  · intro a z h
    obtain ⟨σ,J,u,v,f⟩ := test a z h
    exact ⟨⟨(σ,⟨J,Finset.mem_powerset.mpr u⟩),v⟩,f⟩
  intro i s μ h
  exact c.valid.many tree x _ _ i.property s μ h
end Certified

end
end NewtonI.Coarse
