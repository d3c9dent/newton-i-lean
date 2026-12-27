import NewtonI.Duo.Integral

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Duo
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (count count_le)
open CoulombR3.Section3.TwoChords.Paper (choices grids)
open CoulombR3.Section3.TwoChords.Residence (thin thick base)
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration
open NewtonI.Physical NewtonI.Physical.Trial
open NewtonI.Seed (mu₁ Pass subgraph)
open NewtonI.Anchor (wallet mu₀ iota Mount)
open NewtonI.Tree (PriceData priceData capD)
open NewtonI.TwoChords NewtonI.TwoChords.Paper
open NewtonI.Spread (Bound Charge LagFixed heightCap roomR Short)
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {A : Cover.Family} {P P' : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ b d Z D₀ ε η θ x Q M μ W R : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp k n i j : ℕ} {K K' : ℝ≥0∞}
  {t : Pass bg h₀ H} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {F : PriceData} {mode fixed : Bool}
  {low : Level A.n (zoom F) mu₀ C} {high : Level A.n (zoom F) mu₁ C}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g


open NewtonI.Tree (ceilingR)
open NewtonI.Spread (Spending)
open CoulombR3.Section3.TwoChords.Paper (scaleFee tall_two)

variable (f : Funds ch a₀ B L A)
open NewtonI.Spread (trials)

open NewtonI.Seed (target negativeAllowance)
variable {a₁ b₁ : ℝ}

lemma structural (A : Cover.Family) (bg : Physical.Background) (F : PriceData) (μ : ℝ) (k : ℕ) :
    factor A F bg μ k =
      trunk A F^(k+2) * power A.n (exponent bg μ * 2) := by
  have t := power_times A.n (exponent bg μ) 2
  push_cast at t
  rw [NewtonI.TwoChords.Paper.factor,NewtonI.TwoChords.Paper.cost,t,pow_add,mul_pow]
  ring

def rawLow (bg : Physical.Background) (a₁ : ℝ) :=
  exponent bg mu₀ * 2 + (1/3+(1/2+5*mu₀)+(mu₀+2*a₁))
def rawHigh (bg : Physical.Background) (direct : Bool) :=
  exponent bg mu₁ * 2 + (premium direct+(1/2+5*mu₁)*2)

lemma low_id (fl : low.fixed = C*(A.n:ℝ)^(1/3:ℝ)) :
    billLow (A:=A) bg low B L k (lagCut (Tree.scaleRange bg h₀) a₁ A.n) =
      fixedLow A bg h₀ F C B L k * grids A.n k * power A.n (rawLow bg a₁) := by
  rw [billLow,structural,l_intlow fl,rawLow,power_plus (zero_lt_one.trans_le low.pn) (exponent bg mu₀ * 2)]
  unfold fixedLow tollLow
  ac_rfl

lemma high_id (fh : high.fixed = C/Q) (qp : 0 < Q) :
    ENNReal.ofReal Q ^ 2 * billHigh (A:=A) bg high B k =
      fixedHigh A F C B k * grids A.n k * power A.n (rawHigh bg high.direct) := by
  rw [billHigh,structural,rawHigh,power_plus (zero_lt_one.trans_le high.pn)]
  rw [show ENNReal.ofReal Q ^ 2 * (trunk A F^(k+2) * power A.n (exponent bg mu₁ * 2) *
      (grids A.n k * high.highCap B k)) =
    (trunk A F^(k+2) * power A.n (exponent bg mu₁ * 2) * grids A.n k) *
      (ENNReal.ofReal Q ^ 2 * high.highCap B k) by ac_rfl,l_inthigh fh qp]
  unfold fixedHigh tollHigh
  ac_rfl

include f in
lemma low_bill (a₁ : ℝ) :
    billLow (A:=A) bg f.lowLevel B L (heightCap bg) (lagCut (Tree.scaleRange bg h₀) a₁ A.n) ≤
      power A.n (seedTau bg/100+seedTau bg+rawLow bg a₁) := by
  rw [low_id (low:=f.lowLevel) rfl,power_plus f.pos,power_plus f.pos (seedTau bg/100)]
  exact mul_le_mul' (mul_le_mul' (low_paid f) (grid_paid f)) le_rfl

include f in
lemma high_bill (direct : Bool) (p : 0 < Q) (u : Q ≤ 2) :
    ENNReal.ofReal Q ^ 2 * billHigh (A:=A) bg (f.highLevel direct Q) B (heightCap bg) ≤
      power A.n (seedTau bg/100+seedTau bg+rawHigh bg direct) := by
  rw [high_id (f.fixedQ direct p u) p,power_plus f.pos,power_plus f.pos (seedTau bg/100)]
  exact mul_le_mul' (mul_le_mul' (high_paid f) (grid_paid f)) le_rfl


end
end NewtonI.Duo


