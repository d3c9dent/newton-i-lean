import CoulombR3.Section3.SpreadDelivery
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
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

def actualLayout (p₁ : Seat a) : Layout (twig a.q a.J) (Core a.q a.J) where
  tree := a.twigs
  root := a.entry
  index := place a
  pins := replant a.held a.away
  mpins := (replant_mp a.held a.away (fun _ => Measure.dirac 0)).measurable
  eq p j := by
    let e := place a
    let f := MeasurableEquiv.piCongrLeft (fun _ : Under a.entry => RoughPin) e
    exact ((relay_at (fun y => y ≠ a.entry) (fun _ => 0) (f p)).1 (e j)).trans
      (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Under a.entry => RoughPin) e p j)
  fixed p := (relay_at (fun y => y ≠ a.entry) (fun _ => 0) _).2
    ⟨a.entry,not_not.mpr rfl⟩
  epoch := p₁.clock
  timed := by
    refine ⟨p₁.clock_meas,?_⟩
    intro p p' m
    unfold Seat.clock anchorAt
    have e : observedTimes (extendIn p) = observedTimes (extendIn p') := by
      funext i
      by_cases b : localEdge a.q a.J i
      · simp only [observedTimes,extendIn,dite_eq_left b,m]
      simp only [observedTimes,extendIn,dite_eq_right b]
    rw [e]

def record (a : Route r H) (v : TreeVolume.Times a.q) (z : Phases (Ed a.q) × PhasePoint) :=
  focus a.J (TreeVolume.pack v z)

lemma actual_initial (p₁ : Seat a) (Y : a.J.verts) (g : t ∈ Kick.span B) :
    Lag.move B L t ((actualLayout p₁).initial B L (record a time₀ z₂) Y) =
      trajectory p₁ B L time₀ z₂ Y t := by
  rw [Lag.move_at g]
  have k : p₁.clock (inner a.J (TreeVolume.pack time₀ z₂).1) = rootAt p₁ time₀ := p₁.clock_eq _
  change (L.flow _ _).atPhase (smooth B L a.twigs a.entry (localPins a time₀ z₂)
    (p₁.clock (inner a.J (TreeVolume.pack time₀ z₂).1)) z₂.2 Y) t = _
  rw [k]
  rfl

end
end CoulombR3.Section3.Spread
