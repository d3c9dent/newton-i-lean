import CoulombR3.Section3.CoordinatesOptions
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
attribute [local irreducible] wide levels fine size

namespace Range
variable {w : Range} {ε : ℝ}

open Replay CoulombR3.Section3.Coordinates.Tree Reduction.Blocks
variable {π : Plan H.verts} {M₀ : SimpleGraph H.verts} {z : H.verts → H.verts}
    {r₀ : H.verts → ℝ} {S : Set (Sym2 (Fin n))} {F₀ : SimpleGraph H.verts}

variable {b₀ : ℝ} {I : Full n} {J : H.coe.Subgraph} {η : ℝ}

variable {c : Order H} {X : List (Sym2 H.verts)}

variable {m : Mode H} {q : Branch H}
  {Y : Set (Sym2 H.verts)} {U₀ : Set (Sym2 (Fin n))}

structure Request (w : Range) (B : ExtendedBackground) (A ε D Z b₀ : ℝ)
    (k i : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (m : Mode H) : Prop where
  phys : w.Prefixes B A P
  clean : w.Clean B A (labels hn hc)
  chosen : w.Selected B A ε D Z H (labels hn hc)
  slot : i ≤ w.g
  gap : Pins.Gap H (fun j => (labels hn hc j).initialScale) P.N w.ν i
  permit : Permit w B A b₀ k hn hc m

def Compiler (w : Range) (B : ExtendedBackground) (A ε D Z b₀ : ℝ)
    (k n : ℕ) :=
  ∀ {P : GroupSystem n} {H : Full n} {i : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {m : Mode H},
  Request w B A ε D Z b₀ k i hn hc m → {q : Branch H // Result w B A k i hn hc m q}

theorem compiler (ts : w.Tests b₀ k) (hm : w.Clocks B U M) (s : Pins.Slots w.g w.ν d) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ A : ℝ, 0 < A →
    ∀ᶠ n : ℕ in atTop, Nonempty (Compiler w B A ε D Z b₀ k n) := by
  filter_upwards [asset_proof ts B] with Z a
  intro D dp A ap
  filter_upwards [a D dp,window hm ap s k] with n all u
  suffices (∀ {P : GroupSystem n} {H : Full n} {i : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {m : Mode H}, Request w B A ε D Z b₀ k i hn hc m → ∃ q, Result w B A k i hn hc m q) from
    ⟨fun {P H i hn hc m} r => Classical.indefiniteDescription _ (this r)⟩
  intro P H i hn hc m r
  obtain ⟨l⟩ := u.lane P r.phys i r.slot
  exact (all hn hc H i r.slot r.phys r.chosen r.clean l).result m r.permit

structure Measurements (w : Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (A M d Z : ℝ) (k b i : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (q : Branch H)
    (t : Pins.Times n) (r₀ : H.verts → ℝ) (U₀ : Set (Sym2 (Fin n)))
    (Y : Set (Sym2 H.verts)) : Prop where
  dist : ∀ j ∈ H.edgeSet, j ∈ Pins.actualF (labels hn hc) w.ν ↔ j ∈ U₀
  main : ∀ e ∈ q.order.forest.edgeSet, e ∉ q.order.R.edgeSet →
    (matched B U (w.q i) (edge H hn hc e) ↔ e ∈ Y)
  valid : Admissible w B U M d A k i t q.order.paths H (labels hn hc)
  tracks : Pins.Tracks H B.T t (w.variation Z k b)
  roots : ∀ j, q.order.z j = j → r₀ j ∈ Icc 0 P.t₁
  extra : Chosen B (w.q i) H q.order.π hn hc

theorem check (g : Result w B A k i hn hc m q) (r : Request w B A ε D Z b₀ k i hn hc m)
    (f : Measurements w B U A M d Z k b i hn hc q t r₀ U₀ Y) :
    let c := q.order.scene i t r₀ U₀ Y
    c.Legal w ∧ Data w B U M ε d Z D A k b c hn hc ∧ w.Account B A k c hn hc := by
  intro c
  obtain ⟨s,a⟩ := g.gen.record.legal g.gen.sound i t r₀ U₀ Y
  exact ⟨s,⟨r.phys,r.clean,r.chosen,f.dist,g.gen.pairs,f.main,r.slot,f.valid.extends_all,
    (fun _ h => f.valid.lower _ (embedded (edges_iff.mpr (edgeSet_mono g.sub.2 (edgeSet_mono g.sub.1 h))))),f.tracks,
    g.gen.record.range g.gen.sound (physical r.phys.first).nn (fun j h => (f.valid.time j h).1.2)
      f.roots,f.extra⟩,a⟩

end Range

end
end CoulombR3.Section3.Coordinates
