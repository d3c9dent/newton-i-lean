import CoulombR3.Section3.SpeedUnion
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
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
  {R M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

def place (a : Route r H) := coreIndex (root:=a.entry) a.held a.away
def frame (a : Route r H) : Config (Core a.q a.J) → Config a.J.verts :=
  Prod.map (replant (root:=a.entry) a.held a.away) id

lemma frame_meas (a : Route r H) : Measurable (frame a) := by
  exact (replant_mp (root:=a.entry) a.held a.away
    (fun _ => Measure.dirac 0)).measurable.prodMap measurable_id

lemma frame_mp (p₁ : Seat a) (B : ExtendedBackground) (A : ℝ)
    (law : UniformFees r B U A n) :
    MeasurePreserving (frame a) (p₁.reduced B U A)
      ((Measure.pi (fun y : a.J.verts => assign a.tree a.origin
        (net r B U A a.q a.mode a.F p₁.use) y.val)).prod volume) := by
  let := net_fin law a.q a.mode a.F p₁.use
  exact (replant_mp (root:=a.entry) a.held a.away
    (net r B U A a.q a.mode a.F p₁.use)).prod (MeasurePreserving.id volume)

def age (p₁ : Seat a) (p : a.J.verts → RoughPin) :=
  p₁.clock (fun j => p (place a j).val)

lemma age_timed (p₁ : Seat a) : Timed (age p₁) := by
  refine ⟨p₁.clock_meas.comp (Measurable.of_eval fun j => measurable_pi_apply (place a j).val),?_⟩
  intro p p' equ
  unfold age Seat.clock anchorAt
  have h : observedTimes (extendIn (q:=a.q) (J:=a.J) fun j => p (place a j).val) =
      observedTimes (extendIn (q:=a.q) (J:=a.J) fun j => p' (place a j).val) := by
    funext j
    by_cases x : localEdge a.q a.J j
    · simp only [observedTimes,extendIn,dite_eq_left x,equ]
    simp only [observedTimes,extendIn,dite_eq_right x]
  rw [h]

lemma age_eq (p₁ : Seat a) (v : Ed a.q → RoughPin) :
    age p₁ (replant (root:=a.entry) a.held a.away (inner a.J v)) =
      anchorAt a.q a.origin a.i p₁.u a.F a.S v := by
  rw [← p₁.clock_eq v,age]
  congr 1
  funext j
  exact (replant_at (root:=a.entry) a.held a.away v (place a j).val).trans
    (plant_at a.tree a.away v j.val)

def event (p₁ : Seat a) (B : ExtendedBackground) (L : RoughSpatialField) (W R : ℝ) :=
  frame a ⁻¹' close B L a.twigs a.entry (age p₁) W R

lemma event_meas (p₁ : Seat a) (B : ExtendedBackground) (L : RoughSpatialField) (W R : ℝ) :
    MeasurableSet (event p₁ B L W R) := (close_meas (age_timed p₁)).preimage (frame_meas a)

end
end CoulombR3.Section3.VelocityTest
