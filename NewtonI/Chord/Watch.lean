import NewtonI.Chord.Borel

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
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ : ℝ} {w : V}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : V} {fixed mode : Bool}


open TreeVolume.Kick (cast_sub)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m)
variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ i₁ : Fin A.n} {p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} 
  {ν₁ : I → Measure RoughPin} {ξ : I} {c₀ t₁ t₂ : ℝ}
variable {π₀ : Pilot B n} [Short B]

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

def Select (v x y : V) := CanUse h v y ∧ h.free x ∧ (x = v ∨ h.pred x = v)

def allowance (δ : ℝ) (v x : V) := if x = v then (2:ℝ) else δ^2
def Open (B : Coarse.Kit) (δ : ℝ) (p : I → RoughPin) (v x : V) :=
  tick h p v ∈ B.interval ∧ tick h p x ∈ B.interval ∧
    (x = v ∨ δ < |tick h p x - tick h p v|)

def watch (B : Coarse.Kit) (π₀ : Pilot B n) (L : RoughSpatialField) (mode : Bool) (W δ d₁ d₂ : ℝ) (v x y : V) :
    Set (Input h.slot) :=
  {o | Select h v x y ∧ Open h B δ (h.bundle o) v x ∧
    Limited B W (curve h B π₀ L mode o x) ∧ Limited B W (curve h B π₀ L mode o y) ∧
    ∃ t ∈ Icc 0 B.T,
      ‖(curve h B π₀ L mode o x t).1 - (curve h B π₀ L mode o y t).1‖ ≤ d₂ ∧
      d₁ ≤ |t-tick h (h.bundle o) v| ∧ |t-tick h (h.bundle o) x| ≤ allowance δ v x}

lemma tick_m (x : V) : Measurable (fun o => tick h (h.bundle o) x) :=
  ((measurable_pi_apply _).comp h.bundle_m).fst

lemma open_m (v x : V) : Known fun o => Open h B δ (h.bundle o) v x :=
  Known.both ((tick_m h v) measurableSet_Icc)
    (Known.both ((tick_m h x) measurableSet_Icc) ((Known.const _).either
      (Known.lt measurable_const ((tick_m h x).sub (tick_m h v)).abs)))

lemma watch_m (v x y : V) : MeasurableSet (watch h B π₀ L mode W δ d₁ d₂ v x y) := by
  have m₁ : RoughWitness fun (o : Input h.slot) t => d₁ ≤ |t-tick h (h.bundle o) v| :=
    RoughWitness.le (fun _ => measurable_const) (fun _ => continuous_const)
      (fun t => (measurable_const.sub (tick_m h v)).abs)
      (fun _ => (continuous_id.sub continuous_const).abs)
  have m₂ : RoughWitness fun (o : Input h.slot) t => |t-tick h (h.bundle o) x| ≤ allowance δ v x :=
    RoughWitness.le (fun t => (measurable_const.sub (tick_m h x)).abs)
      (fun _ => (continuous_id.sub continuous_const).abs)
      (fun _ => measurable_const) (fun _ => continuous_const)
  let gap := fun (o : Input h.slot) t =>
    ‖(curve h B π₀ L mode o x t).1 - (curve h B π₀ L mode o y t).1‖
  have hq := (m₁.conj m₂).hit (η:=d₂) (gap:=gap) MeasurableSet.univ (B.early.trans_le B.span).le
    (fun t _ => ((curve_m h x t).fst.sub (curve_m h y t).fst).norm)
    (fun o => (((curve_c h x o).mono (fun _ m => wide m)).fst.sub
      ((curve_c h y o).mono (fun _ m => wide m)).fst).norm)
  simp only [mem_univ,true_and] at hq
  unfold watch
  exact Known.both (Known.const _) ((open_m h v x).both
    ((limited_m h x).both ((limited_m h y).both hq)))
end Pivot

end
end NewtonI.Chord
