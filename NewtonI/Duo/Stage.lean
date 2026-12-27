import NewtonI.Duo.Saving
import NewtonI.Near.Paper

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

def Generous (bg : Physical.Background) (h₀ : 0 < err) (n : ℕ) :=
  let b := (n:ℝ)^(kappa bg err)
  2/bg.T ≤ b ∧ (6+2*bg.H)*(2*bg.M) ≤ b ∧
    Physical.Trial.distCost (qChoice bg err h₀).K bg.H bg.M ≤ b

lemma generous (bg : Physical.Background) (h₀ : 0 < err) :
    ∀ᶠ n : ℕ in atTop, Generous bg h₀ n := by
  have v := (tendsto_rpow_atTop (kappa_pos bg h₀)).comp tendsto_natCast_atTop_atTop
  exact (v.eventually_ge_atTop _).and
    ((v.eventually_ge_atTop _).and (v.eventually_ge_atTop _))

structure Stage (X : Tree.Sample A.n → Trial A) (E : Set (Tree.Sample A.n))
    (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ C a₀ : ℝ) (B : Coarse.Kit)
    (L : RoughSpatialField) extends Near.Context X E ch Mp C₀ C a₀ B L where
  funds : Funds ch a₀ B L A
  room : Generous bg h₀ A.n

def stage (ctx : Near.Context X E ch Mp C₀ C a₀ B L) (ne : E.Nonempty)
    (sp : Spending ch a₀ B L A.n) (u : Generous bg h₀ A.n) :
    Stage X E ch Mp C₀ C a₀ B L := by
  refine ⟨ctx,⟨sp,ctx.venue.matched,ctx.venue.scale,?_⟩,u⟩
  obtain ⟨x,m⟩ := ne
  exact sp.supply ctx.venue.matched ctx.venue.scale (ctx.venue.prior x m).toPrefixOK (ctx.venue.back _ m)

namespace Stage
variable [Short B]
variable (st : Stage X E ch Mp C₀ C a₀ B L)
include st

lemma capacity (r : PrefixOK P ch C₀) (p : mu₁ ≤ μ) (q : μ ≤ mu₀) :
    Residence.Room bg P μ := by
  have h := st.venue.matched
  have l := Anchor.wallet_mono bg A.b1
  have eq := st.funds.scale
  obtain ⟨c,k,d⟩ := st.room
  refine ⟨st.stable r,st.trace r,st.light r,⟨p,q⟩,?_,?_,?_⟩
  · rw [h.2.1];exact (c.trans_eq eq.symm).trans l
  · rw [Residence.const,h.2.2.1,h.2.2.2.1];exact (k.trans_eq eq.symm).trans l
  rw [Trial.Cdist,r.choice,h.2.2.1,h.2.2.2.1]
  exact (d.trans_eq eq.symm).trans l

include pic in
lemma establish {o : Option (Physical.Edge A.n)} (floor : Enough P bg (subgraph t))
    (r : Residence.Field bg P μ (subgraph t).verts o) :
    Setting t P ch C₀ (priceData A bg ch a₀) B μ (coeff bg A.b) o := by
  have pre := pic.us.toPrefixOK
  exact ⟨⟨pre,st.venue.matched,st.trace pre,st.light pre,pic.seen.back,rfl,st.funds.supply⟩,
    pic.seen.back.trans st.back,st.field.time.symm,r,floor,le_rfl,st.funds.band⟩
end Stage


end
end NewtonI.Duo

