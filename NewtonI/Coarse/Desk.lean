import NewtonI.Coarse.Kit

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

def pulses (B : Kit) (tree : q.tree.IsTree) (x : H.verts)
    (σ : Finset (Ed q)) :=
  roughIncident q.tree tree x (flags σ) (fun _ => B.U.force)
    (a:=-B.Tbar) (b:=B.T) (fun _ p => (B.U.force_int p).integrableOn)

def safe (B : Kit)
    (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q)) (y : H.verts) :=
  {a : RoughPin | a.1 ∈ B.interval ∧ ‖a.2.2‖ ≤ B.R ∧
    ((∃ z, roughChild q.tree tree x (flags σ) z y) → a ∈ admitted B n)}

lemma safe_m (B : Kit)
    (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q)) (y : H.verts) :
    MeasurableSet (safe B tree x σ y) := by
  have a : MeasurableSet {z : RoughPin | z.1 ∈ B.interval} :=
    measurableSet_Icc.preimage measurable_fst
  have b : MeasurableSet {z : RoughPin | ‖z.2.2‖ ≤ B.R} :=
    measurableSet_le measurable_snd.snd.norm measurable_const
  by_cases h : ∃ z, roughChild q.tree tree x (flags σ) z y
  · simp only [safe,h,true_implies]
    exact a.inter (b.inter (admitted_m ..))
  simp only [safe,h,false_implies,and_true]
  exact a.inter b

structure Desk (q : Branch H) (x : H.verts) where
  tree : q.tree.IsTree
  marks : Finset (Ed q)
  ask : H.verts → H.verts → Prop
  short : H.verts → H.verts → Prop

namespace Desk
variable (j : Desk q x)

def globalAt (B : Kit)
    (L : RoughSpatialField) (z : PhasePoint) (p : H.verts → RoughPin) :=
  roughGlobal q.tree j.tree x L (pulses B j.tree x j.marks) (B.zero) (fun _ => z)
    (safe B j.tree x j.marks) (B.C) p

def contact (B : Kit)
    (L : RoughSpatialField) (z : PhasePoint) (p : H.verts → RoughPin) (a b : H.verts) :=
  roughClose q.tree j.tree x L (pulses B j.tree x j.marks) (B.zero) (fun _ => z)
    (B.C * brush n) a b p ∧
    (j.short a b → p ∈ roughCycleTest q.tree j.tree x (flags j.marks) L
      (pulses B j.tree x j.marks) (B.zero) (fun _ => z) (safe B j.tree x j.marks)
      (fun _ => B.U.speed) (B.C) (B.C * brush n) a b)

def event (B : Kit)
    (L : RoughSpatialField) (z : PhasePoint) :=
  {p : H.verts → RoughPin | j.globalAt B L z p ∧
    ∀ a b, j.ask a b → j.contact B L z p a b}

def sound (j : Desk q x) :=
  Matches (flags j.marks) ∧ ∀ a b, j.ask a b → j.short a b →
    roughOneHard q.tree j.tree x (flags j.marks) s(a,b)
end Desk

end
end NewtonI.Coarse
