import NewtonI.Duo.Free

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

def anchorBill (f : Funds ch a₀ B L A) (h : Mount t) (cx : Channels t w) (Q : ℝ)
    (direct : Bool) :=
  fun v => power A.n (credit bg direct) * h.bill (NewtonI.Seed.start t) B true L Q
    (chargeHigh cx h (f.highLevel direct Q) B true L h.mark) (m_high cx) v

lemma high_gate (p : X P.P.x = P)
    (pic : Picture P ch Mp C₀ C a₀ t m₀ (highBid b₀ h Q direct) (NewtonI.Seed.start t) z) :
    ¬h.slow ∧ Enough P bg (subgraph t) ∧ Near.ReadyAt P h true Q (observedTimes z.1) ∧
      ∀ e, h.Attached e → fastEnough P e Q direct := by
  have k := pic.gate
  change ¬h.slow ∧ Enough (X P.P.x) _ _ ∧ Near.ReadyAt (X P.P.x) _ _ _ _ ∧
    ∀ e, h.Attached e → fastEnough (X P.P.x) e _ _ at k
  rwa [p] at k

include st cx in
lemma high_source :
    SourceMajor X ch Mp C₀ C a₀ t m₀ (highBid b₀ h Q direct) (NewtonI.Seed.start t)
      (anchorBill st.funds h cx Q direct) := by
  intro P z eq u
  obtain ⟨no,floor,⟨nest,e,att,o,mild,level,band⟩,extra⟩ := high_gate eq u
  have set := Stage.high_setup u st floor att o mild no
  have r := u.us.toPrefixOK
  have k := extra e att
  have qp := (Real.rpow_pos_of_pos P.nn _).trans_le ((P.G.Q_lower e).trans level)
  change power A.n (credit bg direct) * omittedIntegral t.q (X P.P.x).eventμ
    univ (observedTimes z.1) ≤ _
  rw [eq]
  refine mul_le_mul' le_rfl ?_
  refine Mount.major u att o (st.stable r) mild st.venue.matched.2.2.1 st.field st.back
    nest (Anchor.local_zero _) st.venue.matched (st.trace r) (st.light r) (m_high cx)
    level band ?_
  intro y a
  exact high_receipt (high:=st.funds.highLevel direct Q) u cx a att o set (le_max_right ..)
    qp level k.1 k.2

include sd cx in
theorem high_ok (h : Mount t) (Q : ℝ) (direct : Bool) (d₁ : Badge A t) :
    Sourced X ch Mp C₀ C a₀ t d₁ (highBid b₀ h Q direct) := by
  refine ⟨NewtonI.Seed.start t,anchorBill sd.funds h cx Q direct,
    measurable_const.mul (Mount.bill_m _),high_source sd cx,?_⟩
  intro P' v _ _ r S _ live
  rcases S.eq_empty_or_nonempty with empty|⟨y,m⟩
  · simp [empty,NewtonI.Seed.localCost,integrate]
  obtain ⟨P,z,eq,u,_⟩ := live _ m
  obtain ⟨_,_,⟨_,e,att,o,_,level,_⟩,extra⟩ := high_gate eq u
  have qp := (Real.rpow_pos_of_pos P.nn _).trans_le ((P.G.Q_lower e).trans level)
  have top : Q ≤ 2 := (extra e att).1.trans (by
    linarith only [show P.G.Q e ≤ 1 from (P.G.path e).scale_upper _ (P.G.path e).zero])
  have pay := upper_total (high₁:=sd.funds.highLevel direct Q) (mode:=h.mark) (fixed:=true)
    cx (Route.inside_size u.guard.2.2.2) sd.funds.supply (outside_free u att o) data P'
  exact (Mount.afford (tm:=NewtonI.Seed.start t) (fee:=power A.n (credit bg direct))
    (S:=S) (B:=B) (fixed:=true) (L:=data.field) (sd.sheet r)
    ((P.G.Q_lower e).trans level) sd.supply.toPool (not_not.mpr (Mount.forest u att o))
    pay (m_high cx)).trans (high_cost sd.funds t direct h.mark qp top)


end
end NewtonI.Duo
