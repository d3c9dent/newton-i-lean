import NewtonI.Joined.Span
import NewtonI.Anchor.Offer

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


lemma price_bound (g : LagFixed B L k b) (c : Bound b C 16) :
    Bound b (Model.price B C) 200 := by
  have h := g.scale
  have a := NewtonI.Spread.literal h (x:=1) (by norm_num)
  have u := NewtonI.Spread.literal h (x:=2) (by norm_num)
  have v := NewtonI.Spread.literal h (x:=3) (by norm_num)
  have y := u.mul c
  have w := ((y.pow 3).mul ((v.mul y).pow 3)).mul (g.ball.pow 2)
  have z := w.mul ((u.mul (a.add y)).pow 3)
  have small := (g.ball.pow 2).mul (c.pow 6)
  have m := NewtonI.Spread.literal h (x:=17) (by norm_num)
  have r := NewtonI.Spread.literal h (x:=15/14) (by norm_num)
  have s := NewtonI.Spread.literal h (x:=6) (by norm_num)
  have t := ((m.mul (r.pow 3)).mul (g.ball.pow 2)).mul (c.pow 3)
  have sq : Bound b 36 2 := by rw [show (36:ℝ) = 6*6 by norm_num]; exact s.mul s
  have p := sq.mul (small.maximum t)
  exact (a.maximum (z.maximum ((small.maximum p).mul g.duration))).weak (by decide)

lemma low_const_bound (g : LagFixed B L k b) (c : Bound b C 16) (r : Bound b R 8) :
    Charge b (Model.lowConst B L C R k) (510*(k+1)) := by
  have z : ((Finset.range (k+1)).card:ℝ) ≤ b := by simpa using g.size
  have a (i) (h : i ∈ Finset.range (k+1)) :=
    (NewtonI.Spread.lag_bound g c r (Nat.le_of_lt_succ (Finset.mem_range.mp h))).pay
  have u := Charge.sum c.large z a
  have v : Charge b 2 1 := by simpa using Charge.number c.large (k:=2) (by simpa using c.large)
  exact (u.mul (v.mul ((price_bound g c).pay.pow k))).weak (by omega)

lemma raise_bound (h : Bound b x i) (w : b ≤ W) : Bound W x i :=
  ⟨h.large.trans w,h.le.trans (pow_le_pow_left₀ (zero_le_two.trans h.large) w i)⟩

lemma volume_small (h : NewtonI.Spread.Fixed ch a₀ A.b B L) (m : Physical.Matches bg A A.n)
    (lg : Bound A.b (Real.log A.n) 1) :
    Charge (wallet bg A.b) (trunk A (priceData A bg ch a₀)) 1 := by
  have v := h.volume m lg
  exact (Bound.fixed (v.large.trans (Anchor.wallet_mono bg A.b1))
    (v.le.trans (pow_le_pow_right₀ A.b1 (by unfold Anchor.amount centrePow Settings.power;omega :
      2*bg.p+50 ≤ Anchor.amount bg)))).pay


end
end NewtonI.Duo

