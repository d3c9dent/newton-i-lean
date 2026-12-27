import NewtonI.Duo.Hit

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

lemma select_range (P : Trial A) (e : Physical.Edge A.n) (high : P.N^mu₀ ≤ P.G.w e) :
    ∃ direct, (direct = true → Residence.FirstRange P e) ∧
      P.N^(mu₀ + premium direct) ≤ P.G.w e := by
  by_cases s : Residence.FirstRange P e
  · exact ⟨true,fun _ => s,by simpa [premium] using high⟩
  exact ⟨false,(fun q => by cases q),(Real.rpow_le_rpow_of_exponent_le P.one
    (show mu₀ + premium false ≤ 1/2-iota by norm_num [mu₀,premium,iota])).trans (le_of_not_ge s)⟩

lemma not_slow (a : Agrees P t) (cl : Unmarked P bg (subgraph t)) (h : Mount t) : ¬h.slow := by
  intro m
  have v : label t.q h.slot.val ∈ t.F := m
  rw [a.2.2] at v
  refine cl _ ?_ v.2
  rw [subgraph,Subgraph.edgeSet_map]
  exact ⟨_,h.slot.2,rfl⟩

lemma inverse_high (vc : Agrees P t) (s : PrefixOK P ch C₀) (cut : t.cut = none)
    (o : Only P (subgraph t) e)
    (price : Reduction.loss P.N P.eventW (subgraph t) ≤ negativeAllowance bg)
    (w : P.N^(mu₀ + premium direct) ≤ P.G.w e) :
    coreInv P t ≤ P.N^credit bg direct := by
  have z : 0 ≤ premium direct := by unfold premium;split <;> norm_num
  refine Speed.one_edge vc s ?_ o.inside (by rw [Near.price_key];exact w) price
  rw [cut]
  change Restore.bPlus bg < mu₀ + premium direct
  linarith only [z,(Near.ordinary_rate bg).2.2,seedTau_pos bg]

lemma high_covers (b : Stop.Known X (qChoice bg err h₀) σ) (s : Stop.Usable (X y) ch C₀ C)
    (vc : Agrees (X y) t) (cut : t.cut = none)
    (sc : NewtonI.Spread.Scene (X y) bg I₀ (subgraph t) S₀ k a₁ b₁)
    (cl : Unmarked (X y) bg (subgraph t))
    (att : h.Attached e) (o : Only (X y) (subgraph t) e)
    (mild : Mild (X y) e true)
    (l : (X y).G.Q e ≤ Q) (g : fastEnough (X y) e Q direct)
    (w : (X y).N^(mu₀ + premium direct) ≤ (X y).G.w e)
    (size : (subgraph t).edgeSet.ncard ≤ Mp) :
    Covers (X y) t (highBid b h Q direct) y
      (timesOf (X y) bg ch.B (decode t) (Near.reserve (X y) _ size)) 1 := by
  intro v nv
  have cost := inverse_high vc s.toPrefixOK cut o (sc.gr.loss_small sc.cy.loss_le) w
  refine ⟨⟨not_slow vc cl h,enough sc,⟨⟨_,vc⟩,e,att,o,mild,l,?_⟩,?_⟩,
    mul_le_mul' ?_ (measure_mono (fun _ _ => Set.mem_univ _))⟩
  · obtain ⟨u,m,rfl⟩ := part_live nv
    exact fun _ => Near.reserve_stamp s.stop att o m
  · intro f w
    have eq := key_injective ((h.label_at w).symm.trans (h.label_at att))
    exact eq.symm ▸ g
  rw [min_self,mul_one]
  exact ENNReal.ofReal_le_ofReal cost


end
end NewtonI.Duo

