import CoulombR3.Section3.MarkedChord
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

variable {μ τ₀ : ℝ} {X Y₁' : ℝ → PhasePoint} {I₀ D₁ : Full n} {S₀ : Finset (Sym2 (Fin n))}
    {a₁ a₂ : ℝ} {e : LocalEdge P}
    (occ : Occurrence r B A b₀ η a₁ a₂ k hn hc I₀ D₁ S₀)

variable (c : Residence.Control r B U A (Paper.limit r B) μ C n)
    (live : (Seat.zero a).Lives B U bM d Z A k b hn hc t₀)
    (link : (Seat.zero a).RelationAt P (project a.q t₀) z₂)
    {j₁ : Core a.q a.J}

def tax (a : Route r H) (B : ExtendedBackground) (U : Pins.Calibration)
    (A : ℝ) (j : Core a.q a.J) :=
  TreeVolume.tariff r B U A a.q a.mode a.F ∅ j.val

lemma tax_m (j : Core a.q a.J) : Measurable (tax a B U A j) :=
  tariff_meas .. 
lemma tax_fin (j : Core a.q a.J) (x : RoughPin) : tax a B U A j x ≠ ⊤ :=
  tariff_fin r B U A a.q a.mode a.F ∅ j.val x 

include vc s₀ live link c in
theorem installed (j : Core a.q a.J) (u : ¬tagged a.F a.q j.val)
    (m : tax a B U A j ((record a (project a.q t₀) z₂).1 j) ≠ 0) :
    Permit P (a.turn.child j.val).val (a.turn.father j.val).val
      (Paper.limit r B) (z₂.1 j.val)
      (tax a B U A j ((record a (project a.q t₀) z₂).1 j)) (trunk r B A n) := by
  let t := project a.q t₀ j.val
  let z := z₂.1 j.val
  have l := live.realizes vc
  have f := c.room.basic P vc.1.phys
  have n₁ := (physical f.pr.first).size
  have ht : t ∈ Icc (-B.Tbar) P.t₁ := l.clock j.val
  change tax a B U A j (t,z) ≠ 0 at m
  change Permit _ _ _ _ z (tax a B U A j (t,z)) _
  unfold tax TreeVolume.tariff at m ⊢
  by_cases d₁ : lost a.q j.val
  · rw [ite_eq_left d₁] at m ⊢
    have d := radius_small s₀.one r H a.mode
    have prox := cell_near (boxScaleP0_pos s₀.pn) (link.free j.val d₁)
    obtain ⟨p,q,y⟩ := tree_bridge f (a.turn.ne j.val) ht s₀ n₁ d.1 d.2 prox m
    exact Stamp.receipt y s₀
  rw [ite_eq_right d₁,ite_eq_right (fun h => u h.1)] at m ⊢
  have e : j.val.val ∉ a.q.order.R.edgeSet := fun b => u (l.pair_tag _ b)
  have eq := link.kept j.val (not_not.mp d₁)
  rw [datum,ite_eq_right (fun g => e g.1)] at eq
  obtain ⟨p,q,y⟩ := tree_point f (a.turn.ne j.val) ht s₀ n₁ eq m
  exact Stamp.receipt y s₀

end Paper

end
end CoulombR3.Section3.TwoChords
