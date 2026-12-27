import NewtonI.Coarse.Joint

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

lemma joint_forall {I Ω : Type} [MeasurableSpace Ω] [Fintype I]
    (f : I → Ω → ℝ → Prop) (h : ∀ i, RoughWitness (f i)) :
    RoughWitness fun p t => ∀ i, f i p t := by
  suffices z : ∀ s : Finset I, RoughWitness fun p t => ∀ i ∈ s, f i p t by
    simpa using z Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (RoughWitness.static (Ω:=Ω) True)
  | @insert i s _ ih => simpa only [Finset.forall_mem_insert] using (h i).conj ih

def cutTime (B : Kit) (t : ℝ) :=
  (Set.projIcc _ _ ((B.zero).1.trans (B.zero).2) t).val

def door (R η : ℝ) (a b : H.verts) (p : Tape H) (t : ℝ) : Prop :=
  ∀ u v, roughOnHard q.tree j.tree x (flags j.marks) s(a,b) u v →
    B.U.speed (p.1 v) * |t-(p.1 v).1| ≤ R *
      ‖(j.path B L p u (cutTime B t)).1 - (j.path B L p v (cutTime B t)).1‖ + η

lemma door_witness (R η : ℝ) (a b : H.verts) : RoughWitness (j.door B L R η a b) := by
  have c (p : Tape H) (v : H.verts) :
      Continuous (fun t => (j.path B L p v (cutTime B t)).1) :=
    ((continuousOn_iff_continuous_domRestrict.mp
      (j.path_c B L p v)).comp continuous_projIcc).fst
  have m (t : ℝ) (v : H.verts) :
      Measurable (fun p => (j.path B L p v (cutTime B t)).1) :=
    (j.path_m B L v (Set.projIcc _ _ ((B.zero).1.trans (B.zero).2) t).property).fst
  unfold door
  apply joint_forall; intro u; apply joint_forall; intro v
  by_cases h : roughOnHard q.tree j.tree x (flags j.marks) s(a,b) u v
  · simp only [h,true_implies]
    refine RoughWitness.le (fun t => ?_) (fun p => ?_) (fun t => ?_) (fun p => ?_)
    · have g : Measurable fun p : Tape H => p.1 v := (measurable_pi_apply v).comp measurable_fst
      exact ((B.U.speed_meas).comp g).mul (measurable_const.sub g.fst).abs
    · exact continuous_const.mul (continuous_id.sub continuous_const).abs
    · exact (measurable_const.mul ((m t u).sub (m t v)).norm).add measurable_const
    · exact (continuous_const.mul ((c p u).sub (c p v)).norm).add continuous_const
  simp only [h,false_implies]
  exact RoughWitness.static True

def gap (a b : H.verts) (p : Tape H) (t : ℝ) :=
  ‖(j.path B L p a t).1-(j.path B L p b t).1‖

lemma joint_m (a b : H.verts) (η : ℝ) {P : Tape H → ℝ → Prop} (h : RoughWitness P) :
    MeasurableSet {p | ∃ t ∈ Icc 0 B.T, j.gap B L a b p t ≤ η ∧ P p t} := by
  have sub : Icc 0 B.T ⊆ B.interval := Icc_subset_Icc_left (B.zero).1
  have e := h.hit (gap:=j.gap B L a b) (η:=η) MeasurableSet.univ B.zero.2
    (fun t ht => ((j.path_m B L a (sub ht)).fst.sub (j.path_m B L b (sub ht)).fst).norm)
    (fun p => (((j.path_c B L p a).fst.sub (j.path_c B L p b).fst).norm.mono sub))
  simpa only [mem_univ,true_and] using e

end Desk

end
end NewtonI.Coarse
