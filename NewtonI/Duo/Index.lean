import NewtonI.Duo.Fixed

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

open NewtonI.Timing
open NewtonI.Coordinates
open NewtonI.Seed (Badge Bid Inside Sourced SourceMajor Picture Guard Menu Agrees)
open NewtonI.Spread (Unmarked Qualifies)
open NewtonI.Anchor (Only Mild)
open CoulombR3.Section3.TwoChords.Paper (Channels Choices choose_two)
variable {X : Tree.Sample A.n → Trial A} {E : Set (Tree.Sample A.n)}
    {σ : Passage.Arc.Parameters} {b₀ : Stop.Known X (qChoice bg err h₀) σ}
    {I₀ J₀ : Full A.n} {S₀ : Finset (PairId A.n)} {e : Physical.Edge A.n}
    {m₀ : Badge A t} {r₁ : Bid A t.q} {h : Mount t} {w : Choices t}
    {z : TreeVolume.Config (Ed t.q)} {y : Tree.Sample A.n} {direct : Bool}
    (pic : Picture P ch Mp C₀ C a₀ t m₀ r₁ (NewtonI.Seed.start t) z)

variable [Short B] (st : Stage X E ch Mp C₀ C a₀ B L)
open NewtonI.Seed (Covers coreInv)
open NewtonI.Spread (omittedIntegralB matching)

attribute [local instance high] NewtonI.TwoChords.Paper.leftType
variable (sd : Stage X E ch Mp C₀ C a₀ B data.field) (cx : Channels t w)

open CoulombR3.Section3.Spread (Bin bin Limited locate)
open NewtonI.Seed (part_live part_le timesOf decode Explained Numbers)

abbrev Keys (bg : Physical.Background) (n : ℕ) :=
  Option (Near.Couple bg × Bin n × Bool)

def entries (bg : Physical.Background) (n : ℕ) := Fintype.card (Keys bg n)

def row (b : Stop.Known X (qChoice bg err h₀) σ) (a₁ : ℝ) (t : Pass bg h₀ H) :
    Keys bg A.n → Bid A t.q
  | none => lowBid b t a₁
  | some (p,i,u) => match Near.pick t p with
    | none => Near.dead X t
    | some h => if 2 ≤ graphNullity (subgraph t).coe then highBid b h (2*bin A.n i) u
      else Near.dead X t

def board (b : Stop.Known X (qChoice bg err h₀) σ) (a₁ : ℝ) : Menu A bg h₀ (entries bg A.n) :=
  fun _ t j => row b a₁ t ((Fintype.equivFin _).symm j)

lemma board_has (b : Stop.Known X (qChoice bg err h₀) σ) (t : Pass bg h₀ H)
    (i : Keys bg A.n) : board b a₁ H t (Fintype.equivFin _ i) = row b a₁ t i := by
  simp only [board,Equiv.symm_apply_apply]

include sd in
theorem board_ok (b : Stop.Known X (qChoice bg err h₀) σ) (u : a₁ ≤ lam bg)
    (t : Pass bg h₀ H) (j : Fin (entries bg A.n)) (d : Badge A t) :
    Sourced X ch Mp C₀ C a₀ t d (board b a₁ H t j) := by
  unfold board
  generalize (Fintype.equivFin (Keys bg A.n)).symm j = v
  rcases v with _|⟨x,i,direct⟩
  · exact low_ok (b₀:=b) sd u _ _
  rw [row]
  cases k : Near.pick t x with
  | none => exact Near.dead_priced sd.venue sd.equip.fine
  | some h =>
    by_cases rk : 2 ≤ graphNullity (subgraph t).coe
    · obtain ⟨w,cx⟩ := choose_two (a:=t) rk
      simp only [ite_eq_left rk]
      exact high_ok (b₀:=b) sd cx _ _ _ _
    simp only [ite_eq_right rk]
    exact Near.dead_priced sd.venue sd.equip.fine

lemma entries_small (bg : Physical.Background) :
    ∀ᶠ n : ℕ in atTop, (entries bg n : ℝ) ≤ (n:ℝ)^(seedTau bg/2) := by
  let c := (Fintype.card (Near.Couple bg):ℝ)
  have p : 0 ≤ (2*c+1)*(6/Real.log 2+1) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold c;positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (3:ℝ),
    eventually_const_mul_log_mul_rpow_le p (half_pos (seedTau_pos bg))] with n h m
  simp only [Real.rpow_zero,mul_one,mul_assoc] at m
  have one : 1 ≤ (count (n:ℝ):ℝ) := by
    exact_mod_cast (show 1 ≤ count n by unfold count;omega)
  have eq : (entries bg n:ℝ) = c * ((count n:ℝ)*2)+1 := by
    unfold entries Keys Bin c
    simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    push_cast;rfl
  rw [eq]
  refine le_trans ?_ m
  have nn : 0 ≤ 2*c+1 := by unfold c;positivity
  linarith only [mul_le_mul_of_nonneg_left (count_le h) nn,one]


end
end NewtonI.Duo

