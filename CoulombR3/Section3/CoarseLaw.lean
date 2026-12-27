import CoulombR3.Section3.CoarseMeas
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

open Kick
variable {o : Orientation q} {v : Times q} {use : Set (Ed q)} (cp : 1 ≤ C)

variable {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
    {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}

variable {a₁ b₁ y₁ y₂ : H.verts}
open Section2.Reduction

variable {J₁ : Board q x} {ask short : H.verts → H.verts → Prop}
  {data : RoughFieldData B.Tbar B.T}

variable {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
    {M₀ r₀ : ℕ} {free : H.verts → Prop}
def fee (w : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (n : ℕ) :=
  constant w B A * Real.log n ^ 3

structure BranchLaw (w : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (x : H.verts)
    (μ : H.verts → Measure RoughPin) : Prop where
  root : μ x = Measure.dirac 0
  pins : ∀ y, y ≠ x → Control B.Tbar B.T (extent w B) (ceiling w B A) (fee w B A n) (μ y)

namespace BranchLaw
variable (u : BranchLaw w B A x μ)
include u

lemma finite (y : H.verts) : IsFiniteMeasure (μ y) := by
  by_cases h : y=x
  · rw [h,u.root]; infer_instance
  exact (u.pins y h).fin

lemma mass (y : H.verts) : μ y univ ≤ ENNReal.ofReal (ceiling w B A) := by
  by_cases h : y=x
  · rw [h,u.root,measure_univ]
    exact ENNReal.one_le_ofReal.mpr (le_max_left ..)
  exact (u.pins y h).mass

lemma density (_tree : q.tree.IsTree) :
    ∃ m : H.verts → Measure R3, (∀ y, IsProbabilityMeasure (m y)) ∧
      ∀ y, 0 < q.tree.dist x y → μ y ≤ ENNReal.ofReal (fee w B A n) •
        FreePin.ref B.Tbar B.T (extent w B) (m y) := by
  have h (y : H.verts) : ∃ m : Measure R3, IsProbabilityMeasure m ∧
      (0 < q.tree.dist x y → μ y ≤ ENNReal.ofReal (fee w B A n) •
        FreePin.ref B.Tbar B.T (extent w B) m) := by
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
end BranchLaw

lemma power_support (w : Coordinates.Range) (B : ExtendedBackground) (C : ℝ)
    (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q))
    (y : H.verts) (z : RoughPin) (m : z ∈ good w B C tree x σ y) :
    z.1 ∈ Kick.span B ∧ ‖z.2.2‖ ≤ extent w B := ⟨m.1,m.2.1⟩

lemma qs (N : ℝ) (z : RoughPin) : 0 ≤ Kick.speed N z := by
  unfold Kick.speed scale FreePin.q
  exact le_min zero_le_one (by positivity)

include cp in
lemma power_pin (w : Coordinates.Range) (B : ExtendedBackground)
    (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q))
    (l y : H.verts) (e : roughChild q.tree tree x (flags σ) l y)
    (z : RoughPin) (m : z ∈ good w B C tree x σ y) :
    z.1 ∈ Icc (-roughDelta n) B.T ∧ Kick.speed n z ≤ 1 ∧
      ‖z.2.1‖+‖z.2.2‖+mass n B.Tbar B.T z ≤ budget w B C*Kick.speed n z := by
  have f := m.2.2 ⟨l,e⟩
  exact ⟨f.2.1,speed_le ..,f.2.2.1.trans
    (mul_le_mul_of_nonneg_right (budget_le w B cp).2.2 (qs ..))⟩

include cp in
lemma power_kick (w : Coordinates.Range) (B : ExtendedBackground)
    (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q))
    (l y : H.verts) (e : roughChild q.tree tree x (flags σ) l y)
    (z : RoughPin) (m : z ∈ good w B C tree x σ y)
    (hz : z.1 ∈ Icc (roughDelta n) (B.T-roughDelta n)) (s : ℝ) (hs : s = step n ∨ s = -step n) :
    tail n B.Tbar B.T (step n) z ≤ budget w B C * step n ∧
    Kick.speed n z / budget w B C ≤ ‖roughKick (force n B.T) s z‖ := by
  have f := (m.2.2 ⟨l,e⟩).2.2.2 hz
  have b := (budget_le w B cp).2.2
  refine ⟨f.1.trans (mul_le_mul_of_nonneg_right b (Real.rpow_nonneg (by positivity) _)),
    (div_le_div_of_nonneg_left (qs ..) (zero_lt_one.trans_le cp) b).trans ?_⟩
  rcases hs with rfl|rfl
  · exact f.2.1
  exact f.2.2

end
end CoulombR3.Section3.TreeVolume
