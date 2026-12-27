import NewtonI.Duo.Grid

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

lemma cutoffs (o : 1 ≤ (n:ℝ)) (m : 0 ≤ μ) :
    Cutoffs (thin μ n) (base μ n) (thick μ n) := by
  have p := zero_lt_one.trans_le o
  unfold CoulombR3.Section3.TwoChords.Residence.thin CoulombR3.Section3.TwoChords.Residence.base thick
  refine ⟨by positivity,by positivity,Real.rpow_le_rpow_of_exponent_le o (by linarith),?_⟩
  rw [←Real.rpow_add p,←Real.rpow_mul_natCast p.le]
  exact le_of_eq (by congr 1;push_cast;ring)

abbrev Tag (ch : FixedChoice bg err h₀) (a₀ : ℝ) (A : Cover.Family) (μ : ℝ) :=
  Level A.n (zoom (priceData A bg ch a₀)) μ (coeff bg A.b)

def Funds.lowLevel (f : Funds ch a₀ B L A) : Tag ch a₀ A mu₀ :=
  ⟨f.one,f.z_one,f.c_zoom,f.c_four,cutoffs f.one (by norm_num [mu₀]),false,
    coeff bg A.b * (A.n:ℝ)^(1/3:ℝ),
    one_le_mul_of_one_le_of_one_le (by linarith only [f.c_four])
      (Real.one_le_rpow f.one (by norm_num))⟩

def Funds.highLevel (f : Funds ch a₀ B L A) (mode : Bool) (Q : ℝ) : Tag ch a₀ A mu₁ :=
  ⟨f.one,f.z_one,f.c_zoom,f.c_four,cutoffs f.one Anchor.mu_gap.1.le,mode,
    max 1 (coeff bg A.b/Q),le_max_left ..⟩

lemma Funds.fixedQ (f : Funds ch a₀ B L A) (mode : Bool) (p : 0 < Q) (u : Q ≤ 2) :
    (f.highLevel mode Q).fixed = coeff bg A.b / Q :=
  max_eq_right ((one_le_div p).mpr (by linarith only [f.c_four,u]))

def premium (direct : Bool) : ℝ := if direct then 0 else 1/3

lemma fee_exact (p : 1 ≤ (n:ℝ)) (w : 0 ≤ W) :
    ENNReal.ofReal (W / thin μ n) = ENNReal.ofReal W * power n (1/2+5*μ) := by
  have t := zero_lt_one.trans_le p
  rw [CoulombR3.Section3.TwoChords.Residence.thin,div_eq_mul_inv,ENNReal.ofReal_mul w,←Real.rpow_neg t.le]
  rw [show -(-(1/2:ℝ)-5*μ) = 1/2+5*μ by ring]
  rfl

lemma reverse_gap (r : CoulombR3.Section3.Coordinates.Range) (a₁ : ℝ) (p : 1 ≤ (n:ℝ)) :
    ENNReal.ofReal (lagCut r a₁ n)⁻¹ =
      ENNReal.ofReal (trials r) * power n (mu₀+2*a₁) := by
  have t := zero_lt_one.trans_le p
  have u : 0 ≤ trials r := by unfold trials;positivity
  rw [lagCut,inv_div,div_eq_mul_inv,ENNReal.ofReal_mul u,←Real.rpow_neg t.le]
  rw [show -(-mu₀-2*a₁) = mu₀+2*a₁ by ring]
  rfl

lemma low_gap_pos (bg : Physical.Background) (h : 0 < err) (d : ℝ) (p : 1 ≤ (n:ℝ)) :
    0 < lagCut (Tree.scaleRange bg h) d n :=
  div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le p) _)
    (zero_lt_one.trans_le (NewtonI.Spread.tests_one bg h))


end
end NewtonI.Duo


