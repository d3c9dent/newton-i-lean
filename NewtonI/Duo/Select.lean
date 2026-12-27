import NewtonI.Duo.Unique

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

lemma select_high (b : Stop.Known X (qChoice bg err h₀) σ) (s : Stop.Usable (X y) ch C₀ C)
    (v : Plain.Venue X E ch Mp C₀ C a₀) (num : seedLimit bg ≤ Mp)
    (sc : NewtonI.Spread.Scene (X y) bg I₀ J₀ S₀ k a₁ b₁)
    (cl : Unmarked (X y) bg J₀) (rk : 2 ≤ graphNullity J₀.coe)
    (o : Only (X y) J₀ e) (mild : Mild (X y) e true) :
    Explained (board b a₁) (X y) ch Mp y := by
  obtain ⟨i,l,u⟩ := locate_Q (X y) e
  obtain ⟨direct,d,g⟩ := select_range _ e o.heavy
  obtain ⟨x,hx⟩ := sc.gr.connected.nonempty
  refine ⟨Unit,inferInstance,fun _ _ _ => some (),fun _ => 1,by simp,?_⟩
  intro _ _
  refine ⟨I₀,J₀,sc.gr,?_⟩
  intro H m
  obtain ⟨t,r,eq,cut,_⟩ := Speed.normal_pass sc.gr s v.tuned v.matched ⟨x,hx⟩ m
  subst J₀
  obtain ⟨h,a⟩ := Mount.exists_attached o r s.toPrefixOK
  obtain ⟨p,h',hp,att⟩ := Near.pick_pair a sc.gr.size
  let j : Keys bg A.n := some (p,i,direct)
  refine ⟨t,Near.reserve _ _ (sc.gr.size.trans num),Fintype.equivFin _ j,r,rfl,
    none_soft cut,Near.reserve_ok _,rfl,?_⟩
  rw [board_has]
  simp only [j,row,hp,ite_eq_left rk]
  exact high_covers b s r cut sc cl att o mild l ⟨u,d⟩ g _

lemma split_scene (b : Stop.Known X (qChoice bg err h₀) σ) (s : Stop.Usable (X y) ch C₀ C)
    (v : Plain.Venue X E ch Mp C₀ C a₀) (num : seedLimit bg ≤ Mp)
    (sc : NewtonI.Spread.Scene (X y) bg I₀ J₀ S₀ k a₁ b₁) :
    Explained (board b a₁) (X y) ch Mp y ∨ y ∈ Near.nearAngle X bg k a₁ b₁ ∨
      y ∈ NewtonI.Spread.twoLarge X bg k a₁ b₁ := by
  by_cases ex : Near.Trigger (X y) bg J₀
  · exact .inr (.inl ⟨I₀,J₀,S₀,sc,ex⟩)
  have cl : Unmarked (X y) bg J₀ := of_not_not (fun p => ex (.inl p))
  by_cases big : Qualifies (X y) J₀
  · exact .inr (.inr ⟨I₀,J₀,S₀,sc,cl,big⟩)
  have rk : 2 ≤ graphNullity J₀.coe := Nat.lt_of_not_ge fun h => big (.inl h)
  left
  by_cases low : Speed.Maximal (X y) J₀ mu₀
  · exact select_low b s v num sc cl rk low
  unfold Speed.Maximal at low
  push Not at low
  obtain ⟨j,m,u⟩ := low
  let e := (X y).label j
  have inside : key e ∈ J₀.edgeSet := by
    rw [show key e = j from key_label_eq (X y) (J₀.edgeSet_subset m)];exact m
  have h : (X y).N^mu₀ ≤ (X y).G.w e := u.le
  have o := Near.alone inside h (fun p => big (.inr p))
  have mild : Mild (X y) e true :=
    fun _ => le_of_not_ge (fun a => ex (.inr ⟨e,inside,h,a⟩))
  exact select_high b s v num sc cl rk o mild


end
end NewtonI.Duo
