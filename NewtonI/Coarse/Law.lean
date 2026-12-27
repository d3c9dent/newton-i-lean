import NewtonI.Coarse.Desk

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

structure ProductLaw (B : Kit) (x : H.verts)
    (μ : H.verts → Measure RoughPin) : Prop where
  root : μ x = Measure.dirac 0
  pins : ∀ y, y ≠ x → Control B.Tbar B.T (B.R) (B.M) (B.D) (μ y)

namespace ProductLaw
variable (u : ProductLaw B x μ)
include u

lemma finite (y : H.verts) : IsFiniteMeasure (μ y) := by
  by_cases h : y=x
  · rw [h,u.root]; infer_instance
  exact (u.pins y h).fin

lemma mass (y : H.verts) : μ y univ ≤ ENNReal.ofReal (B.M) := by
  by_cases h : y=x
  · rw [h,u.root,measure_univ]
    exact ENNReal.one_le_ofReal.mpr B.mass
  exact (u.pins y h).mass

lemma density (_tree : q.tree.IsTree) :
    ∃ m : H.verts → Measure R3, (∀ y, IsProbabilityMeasure (m y)) ∧
      ∀ y, 0 < q.tree.dist x y → μ y ≤ ENNReal.ofReal (B.D) •
        FreePin.ref B.Tbar B.T (B.R) (m y) := by
  have h (y : H.verts) : ∃ m : Measure R3, IsProbabilityMeasure m ∧
      (0 < q.tree.dist x y → μ y ≤ ENNReal.ofReal (B.D) •
        FreePin.ref B.Tbar B.T (B.R) m) := by
    by_cases e : y=x
    · exact ⟨Measure.dirac 0,inferInstance,by simp [e]⟩
    obtain ⟨m,v,d⟩ := (u.pins y e).dom
    exact ⟨m,v,fun _ => d⟩
  choose m v d using h
  exact ⟨m,v,d⟩

lemma inv (tree : q.tree.IsTree) (σ : Finset (Ed q))
    (l y : H.verts) (e : roughChild q.tree tree x (flags σ) l y) :
    Invariant (roughInteriorLaw (roughDelta n) B.T (μ y)) := by
  obtain ⟨k,_⟩ := e
  exact (u.pins y (by intro z; rw [z,dist_self] at k; omega)).symm.interior _ _
end ProductLaw

lemma power_support (B : Kit)
    (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q))
    (y : H.verts) (z : RoughPin) (m : z ∈ safe B tree x σ y) :
    z.1 ∈ B.interval ∧ ‖z.2.2‖ ≤ B.R := ⟨m.1,m.2.1⟩
lemma power_pin (B : Kit)
    (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q))
    (l y : H.verts) (e : roughChild q.tree tree x (flags σ) l y)
    (z : RoughPin) (m : z ∈ safe B tree x σ y) :
    z.1 ∈ Icc (-roughDelta n) B.T ∧ B.U.speed z ≤ 1 ∧
      ‖z.2.1‖+‖z.2.2‖+mass B z ≤ B.C*B.U.speed z := by
  have f := m.2.2 ⟨l,e⟩
  exact ⟨f.1,B.U.speed_one _,f.2.1⟩

lemma power_kick (B : Kit)
    (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q))
    (l y : H.verts) (e : roughChild q.tree tree x (flags σ) l y)
    (z : RoughPin) (m : z ∈ safe B tree x σ y)
    (hz : z.1 ∈ Icc (roughDelta n) (B.T-roughDelta n)) (s : ℝ)
    (hs : s = Predict.width n ∨ s = -Predict.width n) :
    tail B (Predict.width n) z ≤ B.C * Predict.width n ∧
    B.U.speed z / B.C ≤ ‖roughKick B.U.force s z‖ := by
  have f := (m.2.2 ⟨l,e⟩).2.2 hz
  exact ⟨f.1,hs.elim (fun e => e.symm ▸ f.2.1) (fun e => e.symm ▸ f.2.2)⟩


end
end NewtonI.Coarse
