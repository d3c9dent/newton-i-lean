import NewtonI.Duo.Select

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

/-- A cycle may occur simultaneously with any of the other stopping tests. -/
theorem p_cycles (s : VP.NewtonSolution a₀ bg.T) (ch : FixedChoice bg err h₀)
    (Mp : ℕ) (C₀ : ℝ) (m : seedLimit bg ≤ Mp) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → A.D.B = s.base →
       ∀ (X : Tree.Sample A.n → Trial A) E C, Plain.Venue X E ch Mp C₀ C a₀ →
        ∀ k a₁ b₁, Numbers bg k a₁ b₁ →
          Plain.priorLaw A (E ∩ {y | Stop.CycleHit (X y) k a₁ b₁}) ≤
            ENNReal.ofReal (L*(n:ℝ)^(-7*seedTau bg)) := by
  obtain ⟨L₁,l₁,p₁⟩ := NewtonI.Seed.p_seedprob_source s.base ch Mp C₀ a₀
  obtain ⟨L₂,l₂,p₂⟩ := Near.p_nearanglecycle s ch Mp C₀ m
  obtain ⟨L₃,l₃,p₃⟩ := NewtonI.Spread.p_twolarge s ch Mp C₀ m
  obtain ⟨_,⟨i⟩⟩ := (Coarse.install ch C₀ s).exists
  let : Short i.kit := ⟨s.hT⟩
  refine ⟨L₁+(L₂+L₃),by positivity,?_⟩
  filter_upwards [p₁,p₂,p₃,entries_small bg,Near.tools ch a₀ C₀ s.ha i.kit s.field,
    NewtonI.Spread.spending ch a₀ i.kit s.field,generous bg h₀] with n x y z small g sp ge
  intro A hn eq X E C w k a₁ b₁ u
  subst n
  rcases E.eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨σ,b⟩ := w.read
  let ctx : Near.Context X E ch Mp C₀ C a₀ i.kit s.field :=
    ⟨w,g,Coarse.solution_field s eq rfl,rfl,s.short⟩
  let sd := stage ctx ne sp ge
  have h₁ := x rfl eq X E C w small (board b a₁)
    (fun _ => board_ok (B:=i.kit) (data:=s.toRoughFieldData) sd b (NewtonI.Spread.saving u).1)
  have h₂ := y rfl eq X E C w k a₁ b₁ u
  have h₃ := z rfl eq X E C w k a₁ b₁ u
  rw [add_mul,add_mul,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add h₁ ((measure_union_le _ _).trans (add_le_add h₂ h₃))))
  rintro v ⟨hv,hit⟩
  have us := w.prior v hv
  obtain ⟨I,S,start,cy⟩ := NewtonI.Seed.cycle_start u hit
  obtain ⟨J,gr⟩ := NewtonI.Seed.grow us w.tuned start
  rcases split_scene b us w m (show NewtonI.Spread.Scene (X v) bg I J S k a₁ b₁ from
    ⟨start,gr,cy⟩) with l|l|l
  · exact Or.inl ⟨hv,l⟩
  · exact Or.inr (.inl ⟨hv,l⟩)
  · exact Or.inr (.inr ⟨hv,l⟩)


end
end NewtonI.Duo

