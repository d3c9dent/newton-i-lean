import CoulombR3.Section3.ResidenceSpeed
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment

variable {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {i j z : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

namespace Residence

open Spread
variable {bM κ : ℝ} {f g : LocalEdge P}

variable {F : PulseProfile P e.left e.right}

open Anchor
variable (ok : Room r B U A μ n) (h : Facts r B U A P)

open VelocityTest Reduction
variable {b₀ η : ℝ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {I D : Full n}
    {S : Set (Fin n)} {o : Option (LocalEdge P)}

variable {D₀ : ℝ}

variable (buf : Buffer U K μ n) (light : ordinary B A μ e)
    (iso : Isolated U B e)

variable (hx : near B P i X E) (hy : near B P j Y E)
    (cx : Moves B X) (cy : Moves B Y) (ep : E ≤ P.N^(-(1/3:ℝ)))

def a₀ (B : ExtendedBackground) (r : Coordinates.Range) := factor (shellC B.toVlasovBackground r.β)
lemma a₀_pos (B : ExtendedBackground) (r : Coordinates.Range) : 0 < a₀ B r := by
  unfold a₀ factor; positivity [shellC_pos B.toVlasovBackground r.β]

structure Sized (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (K C : ℝ) : Prop where
  one : 1 ≤ K
  crude : rawC B r + 2 ≤ C
  direct : a₀ B r ≤ C
  sharp : a₀ B r * (Gain U K * U.Cq) ≤ C
  smooth : rawC B r * U.Cq * Gain U K + 2 * Gain U K ≤ C

def allowance (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration) (K : ℝ) :=
  max (max (rawC B r + 2) (a₀ B r))
    (max (a₀ B r * (Gain U K * U.Cq)) (rawC B r * U.Cq * Gain U K + 2*Gain U K))

lemma sized (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (k : 1 ≤ K) (c : allowance r B U K ≤ C) : Sized r B U K C := by
  simp only [allowance,max_le_iff] at c
  exact ⟨k,c.1.1,c.1.2,c.2.1,c.2.2⟩

lemma Sized.oneC (c : Sized r B U K C) : 1 ≤ C := by linarith [rawC_one B r,c.crude]

def Tight (B : ExtendedBackground) (X Y : ℝ → PhasePoint) (s E b D₀ : ℝ) :=
  ∀ δ, 0 < δ → E ≤ δ → peak (untilTime B s) b δ X Y ≤ ENNReal.ofReal (D₀/b)

def Speed (B : ExtendedBackground) (P : GroupSystem n) (X Y : ℝ → PhasePoint) (C q : ℝ) :=
  ∀ u ∈ Icc (-B.Tbar) P.t₁, ‖(X u).2-(Y u).2‖ ≤ C*q

lemma Speed.past (v : Speed B P X Y C q) (cx : Moves B X) (cy : Moves B Y)
    (s₁ : s ∈ Kick.span B) (s₀ : s ≤ P.t₁) : past B C q X Y s :=
  cx.past_of cy s₁ fun t ht => v _ ⟨ht.1.1,(mem_Iic.mp ht.2).trans s₀⟩

include hx hy h
lemma near_bound (d : i ≠ j) (ht : t ∈ Icc (-B.Tbar) P.t₁) :
    ‖(X t).2-(Y t).2‖ ≤ rawC B r*P.qScale i j (pin t) + 2*E := by
  have a : pin t ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le ht.2 h.start.2⟩
  refine (hx.pair hy ht).2.trans (add_le_add ?_ le_rfl)
  exact (le_add_of_nonneg_left (norm_nonneg (P.x i (pin t) - P.x j (pin t)))).trans
    (h.raw_le d a)

include cx cy in
lemma kernel_cost (d : i ≠ j) (eq : equivalent P i j)
    (pq : 0 < q) (minq : ∀ t ∈ Icc 0 P.t₁, q ≤ P.qScale i j t)
    (hb : 0 < b) (s₀ : s ≤ P.t₁) (pc : a₀ B r ≤ D₀*q) :
    Tight B X Y s E b D₀ := by
  intro δ hd ed
  refine (witness h.shell (shellC_pos ..) d pq minq eq h.start.2
    cx.cont cy.cont hx hy s₀ hb hd ed).trans (ENNReal.ofReal_le_ofReal ?_)
  change a₀ B r/(b*q) ≤ _
  rw [div_le_div_iff₀ (by positivity) hb,mul_comm b,←mul_assoc]
  exact mul_le_mul_of_nonneg_right pc hb.le

end Residence

end
end CoulombR3.Section3.TwoChords
