import NewtonI.Duo.Funds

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

lemma degree_grid (bg : Physical.Background) :
    2*((heightCap bg:ℝ)^2) ≤ seedPower bg := by
  have j : 1 ≤ ((Gcut bg:ℝ)+1)^2 :=
    one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have m : 2 ≤ ledgerPower bg := by
    unfold ledgerPower
    linarith only [Nat.cast_nonneg (α:=ℝ) (Settings.power bg.p),Nat.cast_nonneg (α:=ℝ) bg.pTube]
  unfold seedPower heightCap
  push_cast
  exact mul_le_mul m (le_mul_of_one_le_right (sq_nonneg _) j) (sq_nonneg _) (by linarith only [m])

include f in
lemma grid_paid : grids A.n (heightCap bg) ≤ power A.n (seedTau bg) := by
  have z := Charge.number f.fixL.base.large (f.spend.bins.trans_eq f.scale.symm)
  have p := (z.pow 2).pow ((heightCap bg)^2)
  refine p.le.trans ?_
  rw [←ENNReal.ofReal_pow (zero_le_two.trans p.large),f.scale,←Real.rpow_mul_natCast f.pos.le]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_exponent_le f.one
  push_cast
  have e := eps_seed bg h₀
  unfold seedEta at e
  linarith only [mul_le_mul_of_nonneg_left (degree_grid bg) (kappa_pos bg h₀).le,
    NewtonI.Seed.seed_budget bg h₀,e,seedTau_pos bg]

def fixedLow (A : Cover.Family) (bg : Physical.Background) (h₀ : 0 < err)
    (F : PriceData) (C : ℝ) (B : Coarse.Kit) (L : RoughSpatialField) (k : ℕ) :=
  choices k * (trunk A F^(k+2)) * (16 * Model.lowConst B L C (roomR bg A.b) k) *
    ENNReal.ofReal C * ENNReal.ofReal (trials (Tree.scaleRange bg h₀))

def fixedHigh (A : Cover.Family) (F : PriceData) (C : ℝ) (B : Coarse.Kit) (k : ℕ) :=
  trunk A F^(k+2) * (4 * ENNReal.ofReal (Model.price B C)^k) *
    ENNReal.ofReal C * ENNReal.ofReal C ^ 2

include f in
lemma low_paid : fixedLow A bg h₀ (priceData A bg ch a₀) (coeff bg A.b) B L (heightCap bg) ≤
    power A.n (seedTau bg/100) := by
  have v := Charge.number f.two (show (heightCap bg:ℝ) ≤ wallet bg A.b by linarith only [f.lag.size])
  have b : Charge (wallet bg A.b) 16 1 := by
    simpa using Charge.number f.two (k:=16) (by push_cast;linarith only [f.large])
  have z := f.fixL.tests
  have k := NewtonI.Spread.tests_one bg h₀
  have e : Bound (wallet bg A.b) (trials (Tree.scaleRange bg h₀)) 1 :=
    Bound.fixed f.two (by
      rw [abs_of_nonneg (zero_le_one.trans k)]
      refine le_trans ?_ (Anchor.wallet_mono bg A.b1)
      have g := (le_abs_self _).trans z.le
      rw [pow_one] at g
      linarith only [k,g])
  have a := low_const_bound f.lag f.c_bound f.radius
  exact f.paid ((((((v.mul v).pow 2).mul (f.vol.pow (heightCap bg+2))).mul (b.mul a)).mul
    f.c_bound.pay).mul e.pay) (by omega)

include f in
lemma high_paid : fixedHigh A (priceData A bg ch a₀) (coeff bg A.b) B (heightCap bg) ≤
    power A.n (seedTau bg/100) := by
  have v : Charge (wallet bg A.b) 4 1 := by
    simpa using Charge.number f.two (k:=4) (by push_cast;linarith only [f.large])
  have r := (price_bound f.lag f.c_bound).pay.pow (heightCap bg)
  exact f.paid ((((f.vol.pow (heightCap bg+2)).mul (v.mul r)).mul f.c_bound.pay).mul
    (f.c_bound.pay.pow 2)) (by omega)


end
end NewtonI.Duo
