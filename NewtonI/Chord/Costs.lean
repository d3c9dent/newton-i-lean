import NewtonI.Chord.Laws
import NewtonI.Chord.Margin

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

open CoulombR3.Section3.Anchor.Model (smallVelocity)
variable (sheet : Sheet Q ch Mp C₀ a₀ t₁) (gp : Stock ch a₀ A.n A.b L)
  (back : a₀ = B.Tbar) (fld : Coarse.Field A B L)

include gp sheet fld back in
lemma estimate_charge (fixed : Bool) : Charge (wallet bg A.b)
    (estimate (tariff sheet) B (reach A L fixed) (seedLimit bg+1))
    (400+seedLimit bg+1) := by
  have l := wallet_mono bg A.b1
  have lb := gp.large
  have b := Bound.fixed lb ((abs_of_pos A.bp).le.trans l)
  have a := (Bound.fixed lb (gp.time.trans l)).pay
  rw [←sheet.m.2.1,←fld.time,back] at a
  have t := Bound.small lb (u₁:=2) (by norm_num)
  have w := Bound.fixed lb (u₁:=257) (by rw [abs_of_pos (by norm_num)];linarith only [gp.ready])
  have r := Bound.fixed lb ((abs_of_nonneg unitBallVolumeR3_nonneg).le.trans (gp.vol.trans l))
  have z := Bound.fixed lb (u₁:=(1/3)⁻¹) (by norm_num;linarith only [gp.ready])
  have eight := Bound.fixed lb (u₁:=8) (by norm_num;linarith only [gp.ready])
  have c := ((eight.mul (w.mul r)).mul (((t.add (t.mul (gp.reachCost sheet.m fixed))).div z).pow 2)).pay
  have d : Bound (wallet bg A.b) (tariff sheet).fee 300 :=
    (Bound.fixed lb (gp.lost.trans l)).maximum (Mount.density sheet gp.toPool)
  have k : Charge (wallet bg A.b) (bulk (tariff sheet) B (seedLimit bg+1)) (seedLimit bg+1) := by
    simpa only [one_mul,Pivot.bulk,tariff] using ((Bound.fixed lb (gp.mass.trans l)).pay.pow (seedLimit bg+1))
  have h : 0 ≤ radius₀ bg h₀ := zero_le_one.trans sheet.sound.radius
  have u : Bound (wallet bg A.b) (tariff sheet).extent 3 :=
    (Bound.fixed lb ((abs_of_nonneg h).le.trans (gp.rad.trans l))).add (b.pow 2)
  have len := Charge.number (k:=seedLimit bg+1) lb (by push_cast;linarith only [gp.count,l])
  have len₂ := Charge.number (k:=seedLimit bg+1+2) lb (by push_cast;linarith only [gp.count,l])
  have v := Charge.number (k:=3) lb (by push_cast;linarith only [gp.ready])
  norm_num at v
  have slide₃ := ((((d.pay.mul a).mul c).mul k).mul v)
  have f := ((d.pay.mul a).mul (w.mul r).pay).mul k
  have j := len₂.mul (((d.pay.mul t.pay).mul ((w.mul r).mul (u.pow 2)).pay).mul k)
  apply Mount.plus_charge
  · have i := Mount.plus_charge (f.weak (j:=350+seedLimit bg) (by omega)) (j.weak (by omega))
    exact (len.mul i).weak (by omega)
  exact (len.mul (len.mul (len.mul (Mount.plus_charge slide₃ slide₃)))).weak (by omega)

include gp sheet fld back in
lemma estimate_le (fixed : Bool) :
    estimate (tariff sheet) B (reach A L fixed) (seedLimit bg+1) ≤ power A.n (seedTau bg/100) :=
  Mount.paid (estimate_charge sheet gp back fld fixed) sheet.pre.choice
    (by push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) (seedLimit bg)])


end
end NewtonI.Chord

