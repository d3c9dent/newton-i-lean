import CoulombR3.Section3.ChordRecord
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.OneChord
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ}

variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ i₁ : Fin n} {x y u v w : V} {j₁ j₂ : I} {p p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} {mode : Bool}
  {ν₁ : I → Measure RoughPin} {ξ : I}

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

variable {Y : Pair} {μ : Others h.slot → Measure RoughPin} {E F : Set (Input h.slot)}
  {K₁ K₂ : ℝ≥0∞} {i₁ i₂ : Others h.slot}

lemma zone_meas : MeasurableSet (zone h r B U L n mode W) := by
  refine MeasurableSet.union (MeasurableSet.iUnion fun i => MeasurableSet.union ?_
    (MeasurableSet.iUnion fun k => ?_)) (MeasurableSet.iUnion fun v =>
      MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y =>
        MeasurableSet.union (watch_m h ..) (watch_m h ..))
  · have mi : Measurable (fun o : Input h.slot => o.2.2 i) :=
      (measurable_pi_apply i).comp measurable_snd.snd
    exact mi (Model.smallVelocity_m _)
  · have mi : Measurable (fun o : Input h.slot => o.2.2 i) :=
      (measurable_pi_apply i).comp measurable_snd.snd
    exact (Known.const _).both (Known.le (mi.fst.sub (center_m h k)).abs measurable_const)

def lookup (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (L : RoughSpatialField) (n : ℕ) (mode : Bool) :=
  (zone h r B U L n mode (Frame.reach B r U)).indicator (fun _ => (1:ℝ≥0∞))

lemma lookup_m : Measurable (lookup h r B U L n mode) :=
  measurable_const.indicator (zone_meas h)

def price (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (A : ℝ) (l n : ℕ) :=
  estimate r B A (Frame.reach B r U) l n * power n (-(1/1000))

lemma lookup_paid (law : Laws h r B A n l μ) (card : Fintype.card V ≤ l)
    (tg : Tight B data.field n) (j : RoughPin) (Y : Pair) :
    (∫⁻ p, lookup h r B U data.field n mode (j,Y,p) ∂Measure.pi μ) ≤ price r B U A l n := by
  have z := zone_paid (U:=U) (mode:=mode) h law card data.short tg
    (zero_le_one.trans (Frame.reach_one B r U))
  let s := zone h r B U data.field n mode (Frame.reach B r U)
  have eq : (fun p => lookup h r B U data.field n mode (j,Y,p)) =
      {p | (j,Y,p) ∈ s}.indicator (fun _ => (1:ℝ≥0∞)) := rfl
  have me : MeasurableSet {p | (j,Y,p) ∈ s} :=
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)) z.1
  rw [eq]
  refine le_trans (lintegral_indicator (μ:=Measure.pi μ) (f:=fun _ => (1:ℝ≥0∞)) me).le ?_
  rw [setLIntegral_const,one_mul]
  exact z.2 j Y
end Pivot

end
end CoulombR3.Section3.OneChord
