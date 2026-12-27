import NewtonI.Spread.ClockMatch
import NewtonI.Spread.Sliding
import NewtonI.Spread.Payout
import NewtonI.Speed.Diameter

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}


open NewtonI.Seed NewtonI.Coordinates
open NewtonI.Speed (pins height prev)
open NewtonI.Coarse (vector errAt phaseAt)
variable {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₀ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {u₀ v₀ : t₁.J.verts}

/-- The smooth integrator is started at the recorded root time. Only
restored edges permit a discrepancy at the pin. -/
structure Aligned (P : Trial A) (tm : Timer t₁) (B : Coarse.Kit)
    (L : RoughSpatialField) (z₀ : TreeVolume.Config (Ed t₁.q)) : Prop where
  field : Coarse.Field A B L
  matchA : Physical.Matches bg A A.n
  bounded : (subgraph t₁).edgeSet.ncard ≤ seedLimit bg
  born : dial tm z₀.1 ∈ P.P.J
  start : z₀.2 = P.P.z (dial tm z₀.1) (code t₁ t₁.entry)
  clocks : ∀ j, (z₀.1 j).1 ∈ Icc (-B.Tbar) P.P.s
  edge : ∀ j : Core t₁.q t₁.J,
    ‖(z₀.1 j.val).2 - Tree.actual t₁.turn (observedTimes z₀.1) P j.val‖ ≤
      if lost t₁.q j.val then 2*Tree.rad H (Seed.rate bg t₁.cut) else 0

lemma align (field : Coarse.Field A B L) (m : Physical.Matches bg A A.n)
    (back : a₀ = B.Tbar)
    (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ r₁ tm z₀)
    (clear : Speed.Clear t₁) : Aligned P tm B L z₀ := by
  have a := pic.seen.ready
  have o := Speed.observed pic clear le_rfl
  refine ⟨field,m,?_,?_,pic.seen.eq.root,?_,?_⟩
  · exact pic.guard.2.2.2
  · rw [←Speed.epoch_eq tm z₀]
    exact o.born
  · intro j
    exact (edge_time P (pic.seen.back.trans back) field.time.symm _ _
      (Tree.edge_horizon (frame t₁) a j)).1
  intro j
  change ‖(observedData z₀.1 z₀.2).1 j.val - _‖ ≤ _
  split
  next l => exact cell_near (Real.rpow_pos_of_pos P.nn _) (pic.seen.eq.free j.val l)
  next l =>
    have no : j.val.val ∉ t₁.q.order.R.edgeSet :=
      fun h => clear j (pair_tagged pic.reg.script pic.us.toPrefixOK pic.reg.dist h)
    rw [pic.seen.eq.kept _ (not_not.mp l),Tree.pinData,ite_eq_right (fun s => no s.1),sub_self,norm_zero]

namespace Aligned
variable (b : Aligned P tm B L z₀)
include b

lemma end_time : P.P.s ≤ B.T := P.P.duration.trans_eq b.field.time.symm

lemma clock (j : Ed t₁.q) : (z₀.1 j).1 ∈ B.interval :=
  Icc_subset_Icc_right b.end_time (b.clocks _)

lemma first : vector (leg tm B L z₀ t₁.entry) (dial tm z₀.1) = P.P.z (dial tm z₀.1) (code t₁ t₁.entry) := by
  rw [step_leg,root_eq (b.field.incl P b.born)]
  exact b.start

lemma adjacent (y : t₁.J.verts) (h : 0 < height t₁ y) {j : Core t₁.q t₁.J}
    (e : t₁.turn.child j.val = y.val) :
    vector (leg tm B L z₀ y) (z₀.1 j.val).1 -
      vector (leg tm B L z₀ (prev t₁ y h)) (z₀.1 j.val).1 = (z₀.1 j.val).2 := by
  rw [step_leg,step_leg]
  have k := child (B:=B) (L:=L) (s:=dial tm z₀.1) (z:=z₀.2) (p:=pins t₁ z₀)
    (tree:=t₁.twigs) (o:=t₁.entry) (y:=y) h (by rw [Speed.pins_at t₁ z₀ _ e]; exact b.clock _)
  rw [Speed.pins_at t₁ z₀ _ e] at k
  exact sub_eq_iff_eq_add'.mpr k

end Aligned

end
end NewtonI.Spread

