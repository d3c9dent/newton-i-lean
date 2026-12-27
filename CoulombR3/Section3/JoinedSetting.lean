import CoulombR3.Section3.JoinedLag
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
open Spread VelocityTest Anchor Reduction Coordinates

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}

variable {pair : a.J.verts × a.J.verts} (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (s₀ : Sample n (minR r B) (sizeR r B) B.T B.Tbar A) (bd : TreeVolume.Bounded r B A n)
    {τ u₁ J₂ F Y₁ : ℝ}


open Residence
namespace Paper

variable {α β γ : ℝ≥0∞} {μ Q : ℝ} {e : LocalEdge P}
  {T : Set (Pins.Times n)} {ρ : I → RoughPin → ℝ≥0∞}
  {w₂ : Fin 2 → a.J.verts × a.J.verts} {Z₀ : a.J.verts → PhasePoint}

open CoreGraph
variable {f : Fin 2 → V × V} {i₀ : Fin 2} {g : Frame D I}
    {Y₀ : V → ℝ → PhasePoint} {x₀ y₀ : V} {S : Finset V}
    {h₂ : Slots G (I ⊕ Fin 2)}


variable (rk : 2 ≤ graphNullity (a.J.map H.hom).coe)

variable {I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {a₁ b₁ : ℝ}
    {apex : Option (LocalEdge P)} {M₁ : ℝ}
    {L₁ : Level n (Paper.limit r B) μ C}
    {Y₂ : a.J.verts → ℝ → PhasePoint} {G₁ : SimpleGraph a.J.verts}
    {S₁ : Finset a.J.verts} {h : Mount a}
    {j₁ : Core a.q a.J}
    (occ : Occurrence r B A b₀ η a₁ b₁ k hn hc I₀ (a.J.map H.hom) S₀)
    (l₀ : (Seat.zero a).Lives B U bM d Z A k b hn hc t₀)
    (rel : (Seat.zero a).RelationAt P (project a.q t₀) z₂)

structure Setting (a : Route r H) (B : ExtendedBackground) (U : Pins.Calibration)
    (A ε D₀ Z b₀ μ C : ℝ) (k : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (apex : Option (LocalEdge P)) : Prop where
  compat : a.Compatible B U A ε D₀ Z b₀ k hn hc
  sample : Sample n (minR r B) (sizeR r B) B.T B.Tbar A
  dist : TreeVolume.Bounded r B A n
  control : Residence.Control r B U A (Paper.limit r B) μ C n
  field : Residence.Field r B U P A μ (a.J.map H.hom).verts apex
  floor : ∀ e ∈ (a.J.map H.hom).edgeSet,
    (n:ℝ)^(-(4*r.α)) ≤ Section3.total B A (labels hn hc) e

include vc s₀ bd occ in
theorem setting (c : Residence.Control r B U A (Paper.limit r B) μ C n)
    (et : 0 < η) (em : η ≤ μ)
    (w : ∀ j ∈ (a.J.map H.hom).edgeSet, some (labels hn hc j) ≠ apex →
      Section3.total B A (labels hn hc) j ≤ (n:ℝ)^μ)
    (big : ∀ g, apex = some g → μ = mu₁ ∧ Hinge B U g) :
    Setting a B U A ε D₀ Z b₀ μ C k hn hc apex :=
  ⟨vc,s₀,bd,c,c.field vc.1.phys
    (Residence.boundary occ.grown em w (physical vc.1.phys.first).size) big,chord_weight occ et⟩

abbrev Allowed (a : Route r H) (B : ExtendedBackground) (P : GroupSystem n) (μ : ℝ)
    (Y₂ : a.J.verts → ℝ → PhasePoint) :=
  ∀ x, Admit B P μ (code a x) (Y₂ x)

abbrev RightGraph (a : Route r H) (L₁ : Level n (Paper.limit r B) μ C)
    (U : Pins.Calibration) (A : ℝ) (P : GroupSystem n)
    (G₁ : SimpleGraph a.J.verts) (S₁ : Finset a.J.verts)
    (apex : Option (LocalEdge P)) (Y₂ : a.J.verts → ℝ → PhasePoint) :=
  Evidence L₁ G₁ S₁ r B U A P (a.J.map H.hom).verts apex (code a) Y₂

namespace Setting
variable (env : Setting a B U A ε D₀ Z b₀ μ C k hn hc apex)
include env

lemma endpoint : P.t₁ ≤ B.T := (prefix_info env.compat.1.phys.first).2.2.2

lemma receipt (v : loose a pair) {t : ℝ} {e : LocalEdge P}
    (nz : timeCharge a B A hn hc pair t ≠ 0) (nm : name e = side a pair)
    (not_h : some e ≠ apex) (m : Allowed a B P μ Y₂) :
    t ∈ Icc (-B.Tbar) P.t₁ ∧ MarkedAt P (code a) (Paper.limit r B) Y₂ t
      (timeCharge a B A hn hc pair t) (cost r B A μ n) s(pair.1,pair.2) := by
  have j : side a pair ∈ (a.J.map H.hom).edgeSet :=
    show (a.J.map H.hom).Adj (code a pair.1) (code a pair.2) from ⟨_,_,v.1,rfl,rfl⟩
  have l := env.floor _ j
  rw [←nm,name_cost] at l
  have z := env.field.edge e (.inl (touch nm (code_mem a _) (code_mem a _)).1) not_h
  obtain ⟨s,u⟩ := chord env.compat env.sample env.dist env.control v nz nm l z (m _) (m _)
  exact ⟨s,_,_,rfl,u⟩

end Setting
end Paper

end
end CoulombR3.Section3.TwoChords
