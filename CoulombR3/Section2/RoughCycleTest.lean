import CoulombR3.Section2.RoughOrderedIncident
open Set SimpleGraph MeasureTheory
open scoped ENNReal Sym2
namespace CoulombR3.Section2
open CoulombR3.Section1
variable {V : Type*} [Fintype V] [DecidableEq V]
    (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    (M : SimpleGraph V)

def roughOnHard (e : Sym2 V) (x y : V) :=
  roughChild U hU root M x y ∧ x ∈ chordCycleVerts U hU e ∧ y ∈ chordCycleVerts U hU e

def roughOneHard (e : Sym2 V) :=
  ∀ x y x' y', roughOnHard U hU root M e x y → roughOnHard U hU root M e x' y' → y = y'

variable {a T : ℝ} (B : RoughSpatialField) (g : (V → RoughPin) → RoughVertexForces V (-a) T)
    (h0 : 0 ∈ Icc (-a) T) (α : V → PhasePoint)
    (valid : V → Set RoughPin) (Q : V → RoughPin → ℝ) (C η : ℝ)

noncomputable def roughCycleTest (l r : V) : Set (V → RoughPin) :=
  let e := s(l,r)
  let S := chordCycleVerts U hU e
  let X := roughOrbit U hU root B g h0 α
  {p | (∀ y, roughPathPin U hU root e y → p y ∈ valid y) ∧
    (∀ x ∈ S, ∀ y, roughChild U hU root M x y → p y ∈ valid y) ∧
    (∀ x ∈ S, ∀ t ∈ Icc (-a) T, ‖(X p x t).2‖ ≤ C) ∧
    (∀ y, roughPathPin U hU root e y → ‖(p y).2.1‖ ≤ η) ∧
    ∃ t ∈ Icc 0 T, ‖(X p l t).1 - (X p r t).1‖ ≤ η ∧
      ∀ x y, roughOnHard U hU root M e x y →
      Q y (p y) * |t-(p y).1| ≤ C * ‖(X p x t).1 - (X p y t).1‖ + η}

theorem roughCycleTest_measurable (l r : V)
    (hg : ∀ x, Measurable fun z : (V → RoughPin) × ℝ => (g z.1).force x z.2)
    (hv : ∀ x, MeasurableSet (valid x)) (hq : ∀ x, Measurable (Q x))
    (hT : 0 ≤ T) (hη : 0 ≤ η) (one : roughOneHard U hU root M s(l,r)) :
    MeasurableSet (roughCycleTest U hU root M B g h0 α valid Q C η l r) := by
  classical
  let S := chordCycleVerts U hU s(l,r)
  let good := {p : V → RoughPin | (∀ y, roughPathPin U hU root s(l,r) y → p y ∈ valid y) ∧
    ∀ x ∈ S, ∀ y, roughChild U hU root M x y → p y ∈ valid y}
  have mg : MeasurableSet good := by
    unfold good
    simp only [setOf_and,setOf_forall]
    exact (MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ =>
      (measurable_pi_apply y) (hv y)).inter
      (MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ =>
          (measurable_pi_apply y) (hv y))
  by_cases h : ∃ x y, roughOnHard U hU root M s(l,r) x y
  · obtain ⟨x,y,hh⟩ := h
    have eq : roughCycleTest U hU root M B g h0 α valid Q C η l r =
        good ∩ roughPathEvent U hU root B g h0 α s(l,r) l r x y (Q y) T C C η := by
      ext p
      constructor
      · rintro ⟨v,o,sp,off,t,ht,gap,sep⟩
        exact ⟨⟨v,o⟩,sp,off,t,ht,gap,sep x y hh⟩
      · rintro ⟨⟨v,o⟩,sp,off,t,ht,gap,sep⟩
        refine ⟨v,o,sp,off,t,ht,gap,?_⟩
        intro x' y' hh'
        have eqy := one x y x' y' hh hh'
        subst y'
        have eqx := hh'.1.choose_spec.1.symm.trans hh.1.choose_spec.1
        subst x'
        exact sep
    rw [eq]
    exact mg.inter (roughPathEvent_measurable U hU root B g h0 α hg _ _ _ _ _ (hq y)
      hT le_rfl C C η)
  have eq : roughCycleTest U hU root M B g h0 α valid Q C η l r =
      good ∩ roughPathEvent U hU root B g h0 α s(l,r) l r l l (fun _ => 0) T C C η := by
    ext p
    constructor
    · rintro ⟨v,o,sp,off,t,ht,gap,_⟩
      exact ⟨⟨v,o⟩,sp,off,t,ht,gap,by simpa using hη⟩
    · rintro ⟨⟨v,o⟩,sp,off,t,ht,gap,_⟩
      exact ⟨v,o,sp,off,t,ht,gap,fun x y hh => (h ⟨x,y,hh⟩).elim⟩
  rw [eq]
  exact mg.inter (roughPathEvent_measurable U hU root B g h0 α hg _ _ _ _ _
    measurable_const hT le_rfl C C η)

theorem roughCycleTest_keep (l r : V) (p q : V → RoughPin)
    (he : ∀ x ∈ chordCycleVerts U hU s(l,r), p x = q x ∧ ∀ t,
      roughOrbit U hU root B g h0 α p x t = roughOrbit U hU root B g h0 α q x t)
    (hp : ∀ y (hy : 0 < U.dist root y), treeParent U hU root y hy ∈
      chordCycleVerts U hU s(l,r) → p y = q y)
    (h : p ∈ roughCycleTest U hU root M B g h0 α valid Q C η l r) :
    q ∈ roughCycleTest U hU root M B g h0 α valid Q C η l r := by
  obtain ⟨v,o,sp,off,t,ht,gap,sep⟩ := h
  refine ⟨?_,?_,?_,?_,t,ht,?_,?_⟩
  · intro y hy
    rw [← (he y hy.1).1]
    exact v y hy
  · intro x hx y hy
    rw [← hp y hy.choose (by rw [hy.choose_spec.1]; exact hx)]
    exact o x hx y hy
  · intro x hx u hu
    rw [← (he x hx).2]
    exact sp x hx u hu
  · intro y hy
    rw [← (he y hy.1).1]
    exact off y hy
  · have hl : l ∈ chordCycleVerts U hU s(l,r) :=
      List.mem_toFinset.mpr (treePath U hU l r).start_mem_support
    have hr : r ∈ chordCycleVerts U hU s(l,r) :=
      List.mem_toFinset.mpr (treePath U hU l r).end_mem_support
    rw [← (he l hl).2,← (he r hr).2]
    exact gap
  · intro x y hh
    rw [← (he y hh.2.2).1,← (he x hh.2.1).2,← (he y hh.2.2).2]
    exact sep x y hh
end CoulombR3.Section2
