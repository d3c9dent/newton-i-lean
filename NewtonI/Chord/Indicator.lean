import NewtonI.Chord.Zone

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Chord
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Anchor NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {n : ℕ} {N M ζ : ℝ} {w : V}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : V} {fixed mode : Bool}


open TreeVolume.Kick (cast_sub)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m)
variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ : Fin A.n} {p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} 
  {ν₁ : I → Measure RoughPin} {ξ : I} {c₀ t₁ t₂ : ℝ}
variable {π₀ : Pilot B n} [Short B]

open CoulombR3.Section3.Anchor (pay)
variable {k₀ : ℝ}
open NewtonI.Seed (mu₁)

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

variable {π₁ : Tariff} {l : ℕ} {Y : Pair} {μ : Others h.slot → Measure RoughPin} {E F : Set (Input h.slot)}
  {K₁ K₂ : ℝ≥0∞} {i₁ i₂ : Others h.slot}

lemma zone_meas : MeasurableSet (zone h B π₀ L mode W) := by
  refine MeasurableSet.union (MeasurableSet.iUnion fun i => MeasurableSet.union ?_
    (MeasurableSet.iUnion fun k => ?_)) (MeasurableSet.iUnion fun v =>
      MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y =>
        MeasurableSet.union (watch_m h ..) (watch_m h ..))
  · have mi : Measurable (fun o : Input h.slot => o.2.2 i) :=
      (measurable_pi_apply i).comp measurable_snd.snd
    exact mi (CoulombR3.Section3.Anchor.Model.smallVelocity_m _)
  · have mi : Measurable (fun o : Input h.slot => o.2.2 i) :=
      (measurable_pi_apply i).comp measurable_snd.snd
    exact (Known.const _).both (Known.le (mi.fst.sub (center_m h k)).abs measurable_const)

def lookup (B : Coarse.Kit) (π₀ : Pilot B n) (L : RoughSpatialField) (mode : Bool) :=
  (zone h B π₀ L mode (reach π₀.space L π₀.fixed)).indicator (fun _ => (1:ℝ≥0∞))

lemma lookup_m : Measurable (lookup h B π₀ L mode) :=
  measurable_const.indicator (zone_meas h)

lemma lookup_paid (law : Laws h π₁ B l μ) (card : Fintype.card V ≤ l)
    (tg : Tight B L n) (fld : RoughShortField L B.Tbar B.T) (j : RoughPin) (Y : Pair) :
    (∫⁻ p, lookup h B π₀ L mode (j,Y,p) ∂Measure.pi μ) ≤ estimate π₁ B (reach π₀.space L π₀.fixed) l * power n (-(1/1000)) := by
  have z := zone_paid (π₀:=π₀) (mode:=mode) h law card fld tg
    (zero_le_one.trans (reach_one π₀.space L π₀.fixed))
  let s := zone h B π₀ L mode (reach π₀.space L π₀.fixed)
  have eq : (fun p => lookup h B π₀ L mode (j,Y,p)) =
      {p | (j,Y,p) ∈ s}.indicator (fun _ => (1:ℝ≥0∞)) := rfl
  have me : MeasurableSet {p | (j,Y,p) ∈ s} :=
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)) z.1
  rw [eq]
  refine le_trans (lintegral_indicator (μ:=Measure.pi μ) (f:=fun _ => (1:ℝ≥0∞)) me).le ?_
  rw [setLIntegral_const,one_mul]
  exact z.2 j Y
end Pivot

end
end NewtonI.Chord

