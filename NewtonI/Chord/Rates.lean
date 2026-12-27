import NewtonI.Chord.Zone
import NewtonI.Chord.Momentum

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

variable {Y : Pair} {μ : Others h.slot → Measure RoughPin} {E F : Set (Input h.slot)}
  {K₁ K₂ : ℝ≥0∞} {i₁ i₂ : Others h.slot}

def sizeFactor (W : ℝ) := 6+2*W

structure Rates (k₀ : ℝ) (W C H : ℝ) (N : ℝ) : Prop where
  kp : 0 ≤ k₀
  pn : 1 ≤ N
  w : 0 ≤ W
  c : 0 ≤ C
  h : 0 ≤ H
  primary : 4*NewtonI.Anchor.primary N ≤ thin N
  sec : 8*secondary N ≤ thin N
  fast : (k₀+H*(C*sizeFactor W)+2)*gap N ≤ floorV N/2
  long : C*sizeFactor W*delay N < N^(-(1/3:ℝ))*gap N
  chord : 8*fanInner N ≤ thin N*floorV N
  point : 8*N^(-1/2+1/100+alpha0/2) ≤ thin N*floorV N

variable {H₁ : ℝ}

lemma small_scale (p : 1 ≤ N) :
    0 < thin N ∧ thin N ≤ delay N ∧ delay N ≤ broad N ∧ broad N ≤ gap N ^ 2 ∧
    gap N ^ 2 ≤ gap N ∧ gap N ≤ floorV N ∧ floorV N ≤ 1 := by
  have q := zero_lt_one.trans_le p
  rw [gap_sq q]
  unfold gap thin delay broad floorV
  refine ⟨by positivity,?_,?_,?_,?_,?_,Real.rpow_le_one_of_one_le_of_nonpos p (by norm_num)⟩ <;>
    exact Real.rpow_le_rpow_of_exponent_le p (by norm_num)

lemma Rates.sec_le (f : Rates k₀ W C H₁ N) : secondary N ≤ thin N := by
  linarith [f.sec,(small_scale f.pn).1]

lemma Rates.fast_enough (f : Rates k₀ W C H₁ N) : 4*gap N ≤ floorV N := by
  obtain ⟨a,b,c,d,e,_⟩ := small_scale f.pn
  have p := a.trans_le (b.trans (c.trans (d.trans e)))
  have u : 0 ≤ k₀+H₁*(C*sizeFactor W) := by
    unfold sizeFactor;positivity [f.kp,f.h,f.c,f.w]
  nlinarith only [f.fast,mul_nonneg u p.le]

lemma Rates.high (f : Rates k₀ W C H₁ N) :
    0 < floorV N ∧ 0 < gap N ∧ thin N ≤ gap N := by
  obtain ⟨a,b,c,d,e,g,_⟩ := small_scale f.pn
  have h := b.trans (c.trans (d.trans e))
  exact ⟨a.trans_le (h.trans g),a.trans_le h,h⟩
end Pivot

end
end NewtonI.Chord
