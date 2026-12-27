import NewtonI.Chord.Costs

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

open Actual
variable (tg : Tight B L A.n) (fixed : Bool)

def indicator (h : Mount t₁) (fld : Coarse.Field A B L) (tg : Tight B L A.n)
    (fixed : Bool) := lookup h.toFrame B (fly fld tg bg err fixed) L h.mark

lemma indicator_m : Measurable (indicator h fld tg fixed) := lookup_m _

def oneFee (bg : Physical.Background) (n : ℕ) := power n (seedTau bg/100) * power n (-(1/1000))

include sheet gp back in
theorem l_onechord (short : RoughShortField L B.Tbar B.T)
    (size : (subgraph t₁).edgeSet.ncard ≤ seedLimit bg)
    (tags₀ : ∀ i : Core t₁.q t₁.J, i ≠ h.slot → ¬tagged t₁.F t₁.q i.val) :
    h.costed Q ch a₀ (oneFee bg A.n) (indicator h fld tg fixed) := by
  intro j x
  have u := laws sheet back fld size tags₀
  have v := lookup_paid (mode:=h.mark) (π₀:=fly fld tg bg err fixed) h.toFrame u
    (Route.inside_size size) tg short j x
  exact v.trans (mul_le_mul' (estimate_le sheet gp back fld fixed) le_rfl)

include sheet gp back in
theorem afford_one (short : RoughShortField L B.Tbar B.T)
    (size : (subgraph t₁).edgeSet.ncard ≤ seedLimit bg)
    (tags₀ : ∀ i : Core t₁.q t₁.J, i ≠ h.slot → ¬tagged t₁.F t₁.q i.val)
    (low : (A.n:ℝ)^(-(1/3:ℝ)) ≤ M) (firm : ¬lost t₁.q h.slot.val)
    {tm : Timer t₁} {fee : ℝ≥0∞} {S : Set (Inside t₁)} :
    localCost Q ch a₀ t₁ (S.indicator (fun y => fee * h.bill tm B fixed L M (indicator h fld tg fixed)
        (indicator_m fld tg fixed) y)) ≤
      fee * Mount.allowance bg A.n h.mark M (oneFee bg A.n) :=
  Mount.afford sheet low gp.toPool firm
    (l_onechord sheet gp back fld tg fixed short size tags₀) (indicator_m ..)


end
end NewtonI.Chord
