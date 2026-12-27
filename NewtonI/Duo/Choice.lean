import NewtonI.Duo.Stage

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

namespace Stage
include pic st

lemma low_setup (floor : Enough P bg (subgraph t)) (m : Speed.Maximal P (subgraph t) mu₀) :
    Setting t P ch C₀ (priceData A bg ch a₀) B mu₀ (coeff bg A.b) none := by
  refine establish pic st floor
    (Residence.boundary (st.capacity pic.us.toPrefixOK Anchor.mu_gap.2.1.le le_rfl)
      pic.guard.2.1 ?_ (fun _ h => by cases h))
  intro f u _
  rw [←Near.price_key];exact m _ u

lemma high_setup (floor : Enough P bg (subgraph t)) (att : h.Attached e)
    (o : Only P (subgraph t) e) (m : Mild P e true) (no : ¬h.slow) :
    Setting t P ch C₀ (priceData A bg ch a₀) B mu₁ (coeff bg A.b) (some e) := by
  refine establish pic st floor
    (Residence.boundary (st.capacity pic.us.toPrefixOK le_rfl Anchor.mu_gap.2.1.le)
      pic.guard.2.1 ?_ ?_)
  · intro f u v
    rw [←Near.price_key]
    exact o.other _ u (fun eq => v (congrArg some (key_injective eq)))
  intro g u
  obtain rfl := Option.some.inj u
  refine ⟨rfl,⟨o.iso pic.us.stop,?_⟩,m rfl⟩
  exact fun k => no ((Mount.slow_iff pic att).mpr (P.binary_fuse k))
end Stage

def fastEnough (P : Trial A) (e : Physical.Edge A.n) (Q : ℝ) (direct : Bool) :=
  Q ≤ 2*P.G.Q e ∧ (direct = true → Residence.FirstRange P e)

lemma enoughB (b : Stop.Known X (qChoice bg err h₀) σ) (J : Full A.n) :
    Known fun x => Enough (X x) bg J :=
  Known.each fun j _ => Known.le (measurable_const (a:=(A.n:ℝ)^(-(4*alpha bg)))) (b.labelW j)

def lowBid (b : Stop.Known X (qChoice bg err h₀) σ) (t : Pass bg h₀ H) (a₁ : ℝ) :
    Bid A t.q where
  gate := {p | (Speed.Clear t ∧ 2 ≤ graphNullity (subgraph t).coe) ∧
    Enough (X p.1) bg (subgraph t) ∧ Speed.Maximal (X p.1) (subgraph t) mu₀}
  value p := power A.n (negativeAllowance bg) *
    omittedIntegral t.q (X p.1).eventμ (matching (X p.1) t a₁) p.2
  gateB := (Known.const _).both (((enoughB b _).both (Speed.maxB b _ _)).comp measurable_fst)
  valueB := measurable_const.mul (omittedIntegralB b t.q (fun x => matching (X x) t a₁)
    (NewtonI.Spread.foundB b t a₁))

def highBid (b : Stop.Known X (qChoice bg err h₀) σ) (h : Mount t) (Q : ℝ)
    (direct : Bool) : Bid A t.q where
  gate := {p | ¬h.slow ∧ Enough (X p.1) bg (subgraph t) ∧ Near.ReadyAt (X p.1) h true Q p.2 ∧
    ∀ e, h.Attached e → fastEnough (X p.1) e Q direct}
  value p := power A.n (credit bg direct) *
    omittedIntegral t.q (X p.1).eventμ univ p.2
  gateB := by
    refine (Known.const _).both (((enoughB b _).comp measurable_fst).both
      ((Near.readyB b _ _ _).both ?_))
    refine Known.all fun e => (Known.const _).imp ?_
    have k : Known fun x => fastEnough (X x) e Q direct :=
      (Known.le measurable_const (measurable_const.mul (b.scale e))).both ((Known.const _).imp
        (Known.le (b.weight e) (measurable_const (a:=(A.n:ℝ)^(1/2-iota)))))
    exact k.comp measurable_fst
  valueB := measurable_const.mul (omittedIntegralB b t.q (fun _ => univ) MeasurableSet.univ)


end
end NewtonI.Duo
