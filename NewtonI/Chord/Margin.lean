import NewtonI.Chord.Stock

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

namespace Stock
variable (gp : Stock ch a₀ A.n A.b L) (m : Physical.Matches bg A A.n) (g : Ready bg P)
include g in
lemma absorb {x e u : ℝ} {j : ℕ} (z : Bound (wallet bg A.b) x j)
    (d : (nu bg)*j+e < u) : x*P.N^e < P.N^u := by
  have p := (le_abs_self _).trans (z.le.trans
    (pow_le_pow_left₀ (zero_le_one.trans g.wallet_one) g.pay _))
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right p (Real.rpow_nonneg P.nn.le e)) ?_
  rw [←Real.rpow_mul_natCast P.nn.le,←Real.rpow_add P.nn]
  exact Real.rpow_lt_rpow_of_exponent_lt g.one d

include gp m g in
lemma rates (fixed : Bool) :
    Rates (L.bound+A.D.B.Emax) (reach A L fixed) (breadth bg A.b) (breadth bg A.b) P.N := by
  have p := zero_le_one.trans g.wallet_one
  have l : 0 ≤ breadth bg A.b := pow_nonneg p _
  have d := Anchor.nu_gap bg
  norm_num [mu₁] at d
  have b : Bound (wallet bg A.b) (breadth bg A.b) 3 := (Bound.base gp.large).pow 3
  have c := b.mul (gp.fastCost m fixed)
  have t := Bound.small gp.large (u₁:=2) (by norm_num)
  have z := t.mul (((gp.normal.add (gp.fieldCost m)).add (b.mul c)).add t)
  have four : Bound (wallet bg A.b) 4 1 := Bound.fixed gp.large
    (by rw [abs_of_pos (by norm_num)]; linarith only [g.large])
  have eight : Bound (wallet bg A.b) 8 1 := Bound.fixed gp.large
    (by rw [abs_of_pos (by norm_num)]; linarith only [g.large])
  refine ⟨add_nonneg L.bound_nonneg A.D.B.hEmax,P.one,zero_le_one.trans (reach_one ..),l,l,
    (absorb g four ?_).le,(absorb g eight ?_).le,?_,?_,?_,?_⟩
  · norm_num [mu₁];linarith
  · norm_num [mu₁];linarith
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm _ (2:ℝ),←mul_assoc]
    exact (absorb g z (by norm_num;linarith)).le
  · rw [Pivot.gap,←Real.rpow_add P.nn]
    exact absorb g c (by norm_num;linarith)
  · rw [Pivot.thin,floorV,←Real.rpow_add P.nn]
    exact (absorb g eight (by norm_num [gamma0];linarith)).le
  · rw [Pivot.thin,floorV,←Real.rpow_add P.nn]
    exact (absorb g eight (by norm_num [alpha0,beta0,gamma0];linarith)).le
end Stock

end
end NewtonI.Chord

