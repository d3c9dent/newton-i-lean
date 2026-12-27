import NewtonI.Chord.Record
import NewtonI.Anchor.Offer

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

open NewtonI.Seed
open FirstEquality (power)
open NewtonI.Speed (Maximal)
variable {X : Tree.Sample A.n → Trial A} {σ : Passage.Arc.Parameters} {a₁ b₁ M₁ : ℝ}
  {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₀ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {y₀ : Tree.Sample A.n}
  {b₀ : Stop.Known X (qChoice bg err h₀) σ}

open NewtonI.Coordinates
variable {I₀ J₀ : Full A.n} {S₀ : Finset (PairId A.n)} {e₀ f₀ : PairId A.n}

variable {e f : Physical.Edge A.n}
open scoped Sym2

open NewtonI.Coarse (phaseAt)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m
  area_pos area_scale rangeBox)
open NewtonI.Predict (depth)

open NewtonI.Tree (priceData PriceData ceilingR roughCost capD roughLimit massLimit LawBounds)
open TreeVolume.Kick
open NewtonI.Speed (law Sheet)
open NewtonI.Coarse (radius₀ fixedMass)
open NewtonI.Tree.PriceData
open Pivot NewtonI.Anchor.Mount
variable {Q : Trial A} {h : Mount t₁} {b : ℝ} [Short B]

structure Stock (ch : FixedChoice bg err h₀) (a : ℝ) (n : ℕ) (b : ℝ)
    (L : RoughSpatialField) : Prop extends Pool ch a n b where
  mass : |fixedMass ch a| ≤ b
  lost : |FreePin.Z 1 (radius₀ bg h₀ + 4)| ≤ b
  light : |L.bound| ≤ b
  count : (seedLimit bg : ℝ)+3 ≤ b

lemma stock (ch : FixedChoice bg err h₀) (a : ℝ) (L : RoughSpatialField) :
    ∀ᶠ n : ℕ in atTop, Stock ch a n ((n:ℝ)^kappa bg err) L := by
  have t := (tendsto_rpow_atTop (kappa_pos bg h₀)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Mount.pool ch a,t.eventually_ge_atTop |fixedMass ch a|,
    t.eventually_ge_atTop |FreePin.Z 1 (radius₀ bg h₀ + 4)|,
    t.eventually_ge_atTop |L.bound|,t.eventually_ge_atTop ((seedLimit bg:ℝ)+3)]
    with n p m z l c
  exact ⟨p,m,z,l,c⟩

lemma Stock.at_trial (gp : Stock ch a₀ A.n ((A.n:ℝ)^kappa bg err) L) (q : P.q = qChoice bg err h₀) :
    Stock ch a₀ A.n A.b L := by rw [P.scale,q];exact gp

namespace Stock
variable (gp : Stock ch a₀ A.n A.b L) (m : Physical.Matches bg A A.n)
include gp
lemma large : 2 ≤ wallet bg A.b := by linarith only [gp.ready]
lemma normal : Bound (wallet bg A.b) L.bound 1 :=
  Bound.fixed gp.large (gp.light.trans (wallet_mono bg A.b1))

include m
lemma fieldCost : Bound (wallet bg A.b) A.D.B.Emax 1 := by
  rw [m.2.2.2.2.1]
  exact Bound.fixed gp.large (gp.field.trans (wallet_mono bg A.b1))

lemma reachCost (fixed : Bool) : Bound (wallet bg A.b) (reach A L fixed) 12 := by
  have u := Mount.size_bound gp.toPool m fixed
  have e := gp.fieldCost m
  have d := Bound.small gp.large (u₁:=2) (by norm_num)
  have p := d.mul (u.add (d.mul ((d.mul u).add (d.mul e))))
  exact ((Bound.small gp.large (u₁:=1) (by norm_num)).maximum
    (p.maximum ((d.mul u).add gp.normal))).weak (by decide)

lemma fastCost (fixed : Bool) :
    Bound (wallet bg A.b) (sizeFactor (reach A L fixed)) 15 := by
  have t := Bound.small gp.large (u₁:=2) (by norm_num)
  have u := Bound.fixed gp.large (u₁:=6) (by rw [abs_of_pos (by norm_num)];linarith only [gp.ready])
  exact (u.add (t.mul (gp.reachCost m fixed))).weak (by decide)
end Stock

end
end NewtonI.Chord
