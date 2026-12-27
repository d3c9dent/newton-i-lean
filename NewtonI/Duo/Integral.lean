import NewtonI.Duo.Levels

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

def tollLow (r : CoulombR3.Section3.Coordinates.Range) (B : Coarse.Kit)
    (L : RoughSpatialField) (C R : ℝ) (l : ℕ) :=
  16 * Model.lowConst B L C R l *
    ENNReal.ofReal C * ENNReal.ofReal (trials r)

def tollHigh (B : Coarse.Kit) (C : ℝ) (l : ℕ) :=
  4 * ENNReal.ofReal (Model.price B C)^l * ENNReal.ofReal C * ENNReal.ofReal C ^ 2

variable {l₀ : Level n x mu₀ C} {l₁ : Level n x mu₁ C}
    (fl : l₀.fixed = C*(n:ℝ)^(1/3:ℝ)) (fh : l₁.fixed = C/Q) (qp : 0 < Q)
include fl in
theorem l_intlow (r : CoulombR3.Section3.Coordinates.Range) (R : ℝ) (L : RoughSpatialField) (a₁ : ℝ) (l : ℕ) :
    l₀.lowCap B L R (lagCut r a₁ n) l =
    tollLow r B L C R l * power n (1/3+(1/2+5*mu₀)+(mu₀+2*a₁)) := by
  have c : 0 ≤ C := by linarith [l₀.large]
  have p := zero_lt_one.trans_le l₀.pn
  rw [Level.lowCap,Level.fixedFee,fl,fee_exact l₀.pn (mul_nonneg c (by positivity)),
    ENNReal.ofReal_mul c,reverse_gap r a₁ l₀.pn,power_plus p _ (mu₀+2*a₁),
    power_plus p (1/3) (1/2+5*mu₀)]
  unfold tollLow FirstEquality.power
  ac_rfl

include fh qp in
theorem l_inthigh (l : ℕ) :
    ENNReal.ofReal Q ^ 2 * l₁.highCap B l =
    tollHigh B C l * power n (premium l₁.direct + (1/2+5*mu₁)*2) := by
  have c : 0 ≤ C := by linarith [l₁.large]
  have p := zero_lt_one.trans_le l₁.pn
  have loss : ENNReal.ofReal l₁.loss = ENNReal.ofReal C * power n (premium l₁.direct) := by
    unfold Level.loss premium
    split
    · simp [FirstEquality.power]
    · exact ENNReal.ofReal_mul c
  have cancel : ENNReal.ofReal Q * ENNReal.ofReal (C / Q) = ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_mul qp.le,mul_div_cancel₀ _ qp.ne']
  have two := power_times n (1/2+5*mu₁) 2
  push_cast at two
  rw [Level.highCap,loss,Level.fixedFee,fh,fee_exact l₁.pn (div_nonneg c qp.le),
    power_plus p (premium l₁.direct),two]
  unfold tollHigh
  rw [show ENNReal.ofReal C ^ 2 = (ENNReal.ofReal Q * ENNReal.ofReal (C/Q))^2 by rw [cancel] ]
  ring


end
end NewtonI.Duo
