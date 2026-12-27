import NewtonI.Duo.Price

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

def coeff (bg : Physical.Background) (b : ℝ) := wallet bg b ^ 16

structure Funds (ch : FixedChoice bg err h₀) (a₀ : ℝ) (B : Coarse.Kit)
    (L : RoughSpatialField) (A : Cover.Family) : Prop where
  spend : Spending ch a₀ B L A.n
  mtch : Physical.Matches bg A A.n
  scale : A.b = (A.n:ℝ)^(kappa bg err)
  supply : NewtonI.Spread.Supply (priceData A bg ch a₀)

namespace Funds
variable (f : Funds ch a₀ B L A)
include f

lemma one : 1 ≤ (A.n:ℝ) := by linarith only [f.spend.big]
lemma pos : 0 < (A.n:ℝ) := zero_lt_one.trans_le f.one
lemma fixL : NewtonI.Spread.Fixed ch a₀ A.b B L := f.scale.symm ▸ f.spend.fixed
lemma large : 32 ≤ wallet bg A.b := f.fixL.lag.scale.trans (Anchor.wallet_mono bg A.b1)
lemma two : 2 ≤ wallet bg A.b := by linarith only [f.large]
lemma lag : LagFixed B L (heightCap bg) (wallet bg A.b) := by
  have h := f.fixL.lag
  have m := Anchor.wallet_mono bg A.b1
  exact ⟨f.large,h.size.trans m,raise_bound h.speed m,fun i v => raise_bound (h.step i v) m,
    raise_bound h.duration m,raise_bound h.ball m⟩
lemma c_bound : Bound (wallet bg A.b) (coeff bg A.b) 16 :=
  (Bound.base f.two).pow 16
lemma c_four : 4 ≤ coeff bg A.b :=
  (show (4:ℝ) ≤ 2^16 by norm_num).trans (pow_le_pow_left₀ (by norm_num) f.two 16)
lemma vol : Charge (wallet bg A.b) (trunk A (priceData A bg ch a₀)) 1 :=
  volume_small f.fixL f.mtch (.fixed f.fixL.base.large
    (by rw [abs_of_nonneg (Real.log_nonneg f.one),f.scale];exact f.spend.logs))
lemma mass : Bound A.b (ceilingR (priceData A bg ch a₀)) 3 :=
  f.fixL.base.add ((Bound.base f.fixL.base.large).pow 2)
lemma radius : Bound (wallet bg A.b) (roomR bg A.b) 8 :=
  raise_bound (f.fixL.rooms f.mass).2 (Anchor.wallet_mono bg A.b1)
lemma band : zoom (priceData A bg ch a₀) ≤ wallet bg A.b^6 := by
  have p := NewtonI.Spread.tall_bound f.fixL.lag.scale f.mass
  have k := NewtonI.Spread.literal f.fixL.lag.scale (x:=20) (by norm_num)
  have v := NewtonI.Spread.literal f.fixL.lag.scale (x:=4) (by norm_num)
  have z := p.mul (k.mul (f.mass.add v))
  refine (le_abs_self _).trans (z.le.trans ?_)
  rw [wallet,←pow_mul]
  exact pow_le_pow_right₀ A.b1 (by unfold Anchor.amount;omega)
lemma c_zoom : zoom (priceData A bg ch a₀) ≤ coeff bg A.b :=
  f.band.trans (pow_le_pow_right₀ (one_le_two.trans f.two) (by decide : 6 ≤ 16))
lemma z_one : 1 ≤ zoom (priceData A bg ch a₀) :=
  one_le_mul_of_one_le_of_one_le (one_le_two.trans (tall_two f.supply.big.rad))
    (opened f.supply).1

lemma paid (x : Charge (wallet bg A.b) K i) (h : i ≤ 2000*(heightCap bg+1)) :
    K ≤ power A.n (seedTau bg/100) := by
  refine x.le.trans ?_
  have j : (i:ℝ)*100 ≤ 1000000*((seedLimit bg:ℝ)+1) := by
    have z : (i:ℝ) ≤ 2000*((seedLimit bg:ℝ)+1+1) := by unfold heightCap at h; exact_mod_cast h
    linarith only [z,Nat.cast_nonneg (α:=ℝ) (seedLimit bg)]
  have m := mul_le_mul_of_nonneg_left j (mul_nonneg (kappa_pos bg h₀).le
    (Nat.cast_nonneg (Anchor.amount bg)))
  rw [←ENNReal.ofReal_pow (zero_le_two.trans x.large),wallet,f.scale,
    ←Real.rpow_mul_natCast f.pos.le,←Real.rpow_mul_natCast f.pos.le]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le f.one
    (show kappa bg err * Anchor.amount bg * (i:ℝ) ≤ seedTau bg/100 by
      linarith only [m,Anchor.scaled_price bg h₀]))
end Funds


end
end NewtonI.Duo
