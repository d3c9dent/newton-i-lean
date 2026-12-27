import NewtonI.Coarse.Search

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
  {J₁ : Board q x} {ask short : H.verts → H.verts → Prop}
  {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
  {M₀ r₀ : ℕ} {free : H.verts → Prop}
variable {B : Kit}

namespace Desk
variable (j : Desk q x) (B : Kit) (L : RoughSpatialField)

def required (p : Tape H) (a b : H.verts) :=
  (∃ t ∈ Icc 0 B.T, j.gap B L a b p t ≤ B.C*brush n) ∧
  (j.short a b →
    (∀ y, roughPathPin q.tree j.tree x s(a,b) y → ‖(p.1 y).2.1‖ ≤ B.C*brush n) ∧
    ∃ t ∈ Icc 0 B.T, j.gap B L a b p t ≤ B.C*brush n ∧
      j.door B L (B.C) (B.C*brush n) a b p t)

lemma required_m (a b : H.verts) :
    MeasurableSet {p : Tape H | j.required B L p a b} := by
  let R := B.C
  let η := R*brush n
  have gap₁ : MeasurableSet {p | ∃ t ∈ Icc 0 B.T, j.gap B L a b p t ≤ η} := by
    simpa only [and_true] using j.joint_m B L a b η (RoughWitness.static True)
  have gap₂ := j.joint_m B L a b η (j.door_witness B L R η a b)
  have m : MeasurableSet {p : Tape H | ∀ y, roughPathPin q.tree j.tree x s(a,b) y →
      ‖(p.1 y).2.1‖ ≤ η} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ => ?_
    have u : Measurable fun p : Tape H => p.1 y := (measurable_pi_apply y).comp measurable_fst
    exact measurableSet_le u.snd.fst.norm measurable_const
  by_cases h : j.short a b
  · simp only [required,h,true_implies]
    exact gap₁.inter (m.inter gap₂)
  simp only [required,h,false_implies,and_true]
  exact gap₁

lemma cut_eq {t : ℝ} (ht : t ∈ Icc 0 B.T) : cutTime B t = t :=
  congrArg Subtype.val (projIcc_of_mem ((B.zero).1.trans (B.zero).2)
    (show t ∈ B.interval from ⟨(B.zero).1.trans ht.1,ht.2⟩))

lemma together (p : Tape H) (g : j.globalAt B L p.2 p.1) (a b : H.verts) :
    j.contact B L p.2 p.1 a b ↔ j.required B L p a b := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,fun d => ?_⟩
    obtain ⟨_,_,_,u,t,ht,r,e⟩ := k d
    refine ⟨u,t,ht,r,?_⟩
    unfold door
    rw [cut_eq B ht]
    exact e
  rintro ⟨h,k⟩
  refine ⟨h,fun d => ?_⟩
  obtain ⟨u,t,ht,r,e⟩ := k d
  unfold door at e
  rw [cut_eq B ht] at e
  exact ⟨fun y _ => (g y).1,fun _ _ y _ => (g y).1,fun y _ => (g y).2.2,u,t,ht,r,e⟩

theorem joint : MeasurableSet {p : Tape H | p.1 ∈ j.event B L p.2} := by
  have e : {p : Tape H | p.1 ∈ j.event B L p.2} =
      {p : Tape H | j.globalAt B L p.2 p.1} ∩
      {p : Tape H | ∀ a b, j.ask a b → j.required B L p a b} := by
    ext p
    simp only [mem_inter_iff,event,mem_ofPred_eq]
    exact and_congr_right fun g => forall_congr' fun a => forall_congr' fun b =>
      imp_congr_right fun _ => j.together B L p g a b
  rw [e]
  refine (j.global_m B L).inter ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
    MeasurableSet.iInter fun _ => j.required_m B L a b

end Desk

end
end NewtonI.Coarse
