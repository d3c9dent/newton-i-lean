import NewtonI.Duo.Choice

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

def lagBill (f : Funds ch a₀ B L A) (t : Pass bg h₀ H) (a₁ : ℝ) :=
  fun v => power A.n (negativeAllowance bg) *
    sumLow t f.lowLevel B L (lagCut (Tree.scaleRange bg h₀) a₁ A.n) v

lemma low_gate (p : X P.P.x = P)
    (pic : Picture P ch Mp C₀ C a₀ t m₀ (lowBid b₀ t a₁) (NewtonI.Seed.start t) z) :
    (Speed.Clear t ∧ 2 ≤ graphNullity (subgraph t).coe) ∧
      Enough P bg (subgraph t) ∧ Speed.Maximal P (subgraph t) mu₀ := by
  have k := pic.gate
  change _ ∧ Enough (X P.P.x) _ _ ∧ Speed.Maximal (X P.P.x) _ _ at k
  rwa [p] at k

include st in
lemma low_source :
    SourceMajor X ch Mp C₀ C a₀ t m₀ (lowBid b₀ t a₁) (NewtonI.Seed.start t)
      (lagBill st.funds t a₁) := by
  intro P z eq u
  obtain ⟨⟨clear,rk⟩,floor,small⟩ := low_gate eq u
  have set := Stage.low_setup u st floor small
  change power A.n (negativeAllowance bg) * omittedIntegral t.q (X P.P.x).eventμ
    (matching (X P.P.x) t a₁) (observedTimes z.1) ≤ _
  rw [eq]
  exact mul_le_mul' le_rfl (capture_low (low:=st.funds.lowLevel) set le_rfl u
    clear small st.field st.venue.matched st.back st.funds.fixL rk a₁)

include sd in
lemma low_local (u : a₁ ≤ lam bg) (cl : Speed.Clear t)
    (size : (subgraph t).edgeSet.ncard ≤ seedLimit bg) (P' : Trial A) :
    NewtonI.Seed.localCost P' ch a₀ t (lagBill sd.funds t a₁) ≤ power A.n (NewtonI.Seed.target t) := by
  have p := low_gap_pos bg h₀ a₁ sd.funds.one
  have x := lower_total (low₁:=sd.funds.lowLevel) cl (Route.inside_size size) sd.funds.supply p data P'
  unfold NewtonI.Seed.localCost integrate lagBill
  rw [lintegral_const_mul _ sumLow_m]
  exact (mul_le_mul' le_rfl x).trans (low_cost sd.funds t u)

include sd in
theorem low_ok (u : a₁ ≤ lam bg) (t : Pass bg h₀ H) (m₀ : Badge A t) :
    Sourced X ch Mp C₀ C a₀ t m₀ (lowBid b₀ t a₁) := by
  refine ⟨NewtonI.Seed.start t,lagBill sd.funds t a₁,
    measurable_const.mul sumLow_m,low_source sd,?_⟩
  intro P' v _ _ _ S _ live
  rcases S.eq_empty_or_nonempty with empty|⟨y,m⟩
  · simp [empty,NewtonI.Seed.localCost,integrate]
  obtain ⟨P,z,eq,pic,_⟩ := live _ m
  exact (lintegral_mono (Set.indicator_le_self _ _)).trans
    (low_local sd u (low_gate eq pic).1.1 pic.guard.2.2.2 P')


end
end NewtonI.Duo
