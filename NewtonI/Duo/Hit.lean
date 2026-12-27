import NewtonI.Duo.Index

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

variable {U : Set (Pins.Times A.n)}
open NewtonI.Seed (none_soft)

lemma inverse_small (price : Reduction.loss P.N P.eventW (subgraph t) ≤ negativeAllowance bg) :
    coreInv P t ≤ P.N^negativeAllowance bg := by
  simpa only [coreInv,sub_zero] using Speed.earned (t:=t) (x:=0) (F:=∅)
    (Finset.empty_subset _) (by simp) price

lemma cover_low (b : Stop.Known X (qChoice bg err h₀) σ) (vc : Agrees (X y) t)
    (sc : NewtonI.Spread.Scene (X y) bg I₀ (subgraph t) S₀ k a₁ b₁)
    (cl : Unmarked (X y) bg (subgraph t))
    (rk : 2 ≤ graphNullity (subgraph t).coe)
    (small : Speed.Maximal (X y) (subgraph t) mu₀)
    (sub : U ⊆ matching (X y) t a₁) : Covers (X y) t (lowBid b t a₁) y U 1 := by
  intro v _
  refine ⟨⟨⟨NewtonI.Spread.unmarked_clear vc cl,rk⟩,enough sc,small⟩,
    mul_le_mul' ?_ (measure_mono (fun _ e => sub e))⟩
  rw [min_self,mul_one]
  exact ENNReal.ofReal_le_ofReal (inverse_small (t:=t) (sc.gr.loss_small sc.cy.loss_le))

lemma select_low (b : Stop.Known X (qChoice bg err h₀) σ) (s : Stop.Usable (X y) ch C₀ C)
    (v : Plain.Venue X E ch Mp C₀ C a₀) (num : seedLimit bg ≤ Mp)
    (sc : NewtonI.Spread.Scene (X y) bg I₀ J₀ S₀ k a₁ b₁)
    (cl : Unmarked (X y) bg J₀) (rk : 2 ≤ graphNullity J₀.coe)
    (small : Speed.Maximal (X y) J₀ mu₀) :
    Explained (board b a₁) (X y) ch Mp y := by
  obtain ⟨w⟩ := NewtonI.Spread.windows _ sc.cy.cycle
  obtain ⟨x,hx⟩ := sc.gr.connected.nonempty
  refine ⟨Unit,inferInstance,fun _ _ _ => some (),fun _ => 1,by simp,?_⟩
  intro _ _
  refine ⟨I₀,J₀,sc.gr,?_⟩
  intro H m
  obtain ⟨t,pr,a,r,_,_,soft,compat,found⟩ :=
    NewtonI.Spread.cycle_clocks sc.gr s v.tuned m ⟨x,hx⟩ sc.cy w num
  subst J₀
  refine ⟨t,pr,Fintype.equivFin (Keys bg A.n) none,a,rfl,soft,compat,rfl,?_⟩
  rw [board_has]
  exact cover_low b a sc cl rk small (fun _ h => found _ h)

lemma locate_Q (P : Trial A) (e : Physical.Edge A.n) :
    ∃ i : Bin A.n, P.G.Q e ≤ 2*bin A.n i ∧ 2*bin A.n i ≤ 2*P.G.Q e := by
  have h : Limited P.N (P.G.Q e) := ⟨(Real.rpow_le_rpow_of_exponent_le P.one
    (show (-3:ℝ) ≤ -(1/3:ℝ) by norm_num)).trans (P.G.Q_lower e),
    ((P.G.path e).scale_upper _ (P.G.path e).zero).trans (Real.one_le_rpow P.one (by norm_num))⟩
  obtain ⟨i,l,u⟩ := locate P.one h
  exact ⟨i,u,mul_le_mul_of_nonneg_left l (by norm_num)⟩


end
end NewtonI.Duo

