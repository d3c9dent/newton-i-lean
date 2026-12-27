import NewtonI.Duo.Bills
import NewtonI.Spread.Saving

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

def credit (bg : Physical.Background) (direct : Bool) :=
  negativeAllowance bg - (mu₀ + premium direct)

lemma small_alpha (bg : Physical.Background) : alpha bg ≤ nu bg := by
  refine le_trans ?_ (Speed.neg_le bg)
  unfold negativeAllowance
  have h := one_le_pow₀ (show 1 ≤ (Gcut bg:ℝ)+1 by simp) (n:=3)
  exact le_mul_of_one_le_left (alpha_pos bg).le (by linarith only [h])

lemma low_saving (t : Pass bg h₀ H) (u : a₁ ≤ lam bg) :
    negativeAllowance bg + (seedTau bg/100+seedTau bg+rawLow bg a₁) ≤ NewtonI.Seed.target t := by
  have r := (NewtonI.Spread.multiple_saving t u).2
  have n := Anchor.nu_gap bg
  unfold NewtonI.Seed.target rawLow NewtonI.TwoChords.Paper.exponent
  norm_num [mu₀,mu₁] at n r ⊢
  linarith only [r,n,small_alpha bg,seedTau_pos bg]

lemma high_saving (t : Pass bg h₀ H) (direct mode : Bool) :
    credit bg direct + (seedTau bg/100 + Anchor.Mount.loss bg mode +
      (seedTau bg/100+seedTau bg+rawHigh bg direct)) ≤ NewtonI.Seed.target t := by
  have r := (NewtonI.Spread.multiple_saving t (lam_pos bg).le).2
  have n := Anchor.nu_gap bg
  unfold NewtonI.Seed.target rawHigh NewtonI.TwoChords.Paper.exponent credit
  norm_num [mu₀,mu₁] at n r ⊢
  linarith only [r,n,small_alpha bg,Mount.loss_le bg mode,seedTau_pos bg]

include f in
theorem low_cost (t : Pass bg h₀ H) (u : a₁ ≤ lam bg) :
    power A.n (negativeAllowance bg) *
      billLow (A:=A) bg f.lowLevel B L (heightCap bg) (lagCut (Tree.scaleRange bg h₀) a₁ A.n) ≤
        power A.n (NewtonI.Seed.target t) := by
  refine (mul_le_mul' le_rfl (low_bill f a₁)).trans ?_
  rw [←power_plus f.pos]
  exact power_le f.one (low_saving t u)

include f in
theorem high_cost (t : Pass bg h₀ H) (direct mode : Bool) (p : 0 < Q) (u : Q ≤ 2) :
    power A.n (credit bg direct) * Mount.allowance bg A.n mode Q
      (billHigh (A:=A) bg (f.highLevel direct Q) B (heightCap bg)) ≤
        power A.n (NewtonI.Seed.target t) := by
  rw [Mount.allowance,←mul_assoc (power A.n (seedTau bg / 100)),
    mul_assoc (power A.n (seedTau bg / 100) * power A.n (Mount.loss bg mode))]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (high_bill f direct p u))).trans ?_
  simp only [←power_plus f.pos]
  exact power_le f.one (high_saving t direct mode)


end
end NewtonI.Duo

