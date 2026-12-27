import NewtonI.Interval.Pass
import NewtonI.Interval.Buy

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Interval
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Anchor NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {n : ℕ} {N M ζ : ℝ} {w : V}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : V} {fixed mode : Bool}

open NewtonI.Seed
open FirstEquality (power)
open NewtonI.Speed (Maximal)
variable {X : Tree.Sample A.n → Trial A} {σ : Passage.Arc.Parameters} {a₁ b₁ M₁ : ℝ}
  {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₀ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {y₀ : Tree.Sample A.n}
  {b₀ : Stop.Known X (qChoice bg err h₀) σ}

open NewtonI.Coordinates
variable {I₀ J₀ : Full A.n} {S₀ : Finset (PairId A.n)} {e₀ f₀ : PairId A.n}

variable {e f : Physical.Edge A.n}
open scoped Sym2

open NewtonI.Coarse (phaseAt)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m
  area_pos area_scale rangeBox)
open NewtonI.Predict (depth)

open NewtonI.Speed (Sheet Clear)
open NewtonI.Chord (Stock)
variable {Q : Trial A} {k : ℕ} {E : Set (Tree.Sample A.n)}
 {h : Mount t₁} {j : Core t₁.q t₁.J} {ℓ : ℝ}

open NewtonI.Physical.PinLedger
variable {p : LocalTestParams} {s₁ s₂ : ℝ} {i : ℕ}
open NewtonI.Weights NewtonI.Physical.Prefix
variable (hit : Hit P bg p e s₁ s₂) (adj : e.Adj f)
  {E₀ : Set ℝ}

open CoulombR3.Section3.WindowTest (never_cross unlocked)
open CoulombR3.Section3.Coordinates.Tree
variable (rk : graphNullity (subgraph t₁).coe = 0)
  {j₀ k₀ : Core t₁.q t₁.J}
  {v₃ : TreeVolume.Times t₁.q}
  {t₃ : Pins.Times A.n}

open NewtonI.Physical.SyncPin NewtonI.Tree NewtonI.Plain
open CoulombR3.Section3.Pins (Accurate admissible variationCap Tracks restamp)
variable {pr : P.Prescribed Mp}

variable (root : t₁.turn.father j₀.val = t₁.ξ.val)
variable [Short B] (ctx : Near.Context X E ch Mp C₀ C a₀ B L)

open NewtonI.Anchor.Mount (breadth breadth_pos relative_bound size ordinaryCost)
open TreeVolume.Kick
open CoulombR3.Section3.WindowTest (mask joint joint_m mask_m)
open CoulombR3.Section3.Anchor.Model (smallVelocity)

open NewtonI.Coarse (fixedMass)
open NewtonI.Speed (bundle card_core)
open NewtonI.Tree.PriceData
variable (sheet : Sheet Q ch Mp C₀ a₀ t₁) (gp : Stock ch a₀ A.n A.b L)
    (sz : (subgraph t₁).edgeSet.ncard ≤ seedLimit bg)
    (un : k₀.val ∉ tags t₁) (ne : j₀ ≠ k₀)

open FirstEquality (power_plus)
variable {x₁ : ℝ}

variable (pay : Funds bg h₀ C₀ A.n A.b)
open NewtonI.Speed (exponent)

variable (el : TreeVolume.label t₁.q j₀.val = key e)
    (fl : TreeVolume.label t₁.q k₀.val = key f)
    (b : Stop.Known X (qChoice bg err h₀) σ)

variable (duo : Duo P bg e f I₀ J₀) (pair₀ : Duo P bg e f I₀ (subgraph t₁))

open NewtonI.Speed (Marker)
variable {menu : Menu A bg h₀ k} {own : Owners A.n bg h₀ k (Physical.Edge A.n)}

variable (vc : Agrees P t₁) (ap : PrefixOK P ch C₀)
    (high : P.N^(x₁ - seedTau bg) ≤ P.G.w e)
    (floor₁ : 3/10 ≤ x₁) (lp : Listed bg p)

variable {S₁ : Set (Inside t₁)}
open NewtonI.Speed (localLaw)

open CoulombR3.Section3.WindowTest (Ring)
open NewtonI.Chord.Pivot (Tight Triangle)
open NewtonI.Chord.Actual (ClearPin Visible)
variable {w₁ : t₁.J.verts × t₁.J.verts}
    (bridge : Ring t₁.J (key f) → P.N^(-alpha0) ≤ P.G.w f)
    (dark : ¬Two (subgraph t₁) P.eventW (P.N^mu₁))

open NewtonI.Near (ReadyAt readyB reserve reserve_ok reserve_stamp pick pick_pair Couple)
open NewtonI.Chord (indicator indicator_m)


abbrev Kind (bg : Background) := TreeCode bg ⊕ FastKey bg ⊕ SingleKey bg
abbrev Keys (bg : Background) := Kind bg × Marker bg
def count (bg : Background) := Fintype.card (Keys bg)

def named (P : Trial A) (t : Pass bg h₀ H) (v : Marker bg) : Option (Physical.Edge A.n) :=
  if u : v.val < Fintype.card ↥(Reduction.edges (subgraph t)) then
    some (P.label (((Fintype.equivFin _).symm ⟨v.val,u⟩ :
      ↥(Reduction.edges (subgraph t))).val))
  else none

include sz in
lemma named_edge (P : Trial A) (m : key f ∈ (subgraph t₁).edgeSet) :
    ∃ v, named P t₁ v = some f := by
  have c : Fintype.card ↥(Reduction.edges (subgraph t₁)) ≤ seedLimit bg := by
    rw [Fintype.card_coe,card_edges];exact sz
  let e : ↥(Reduction.edges (subgraph t₁)) := ⟨key f,by simpa [Reduction.edges] using m⟩
  let j := Fintype.equivFin _ e
  refine ⟨⟨j.val,j.isLt.trans_le (c.trans (Nat.le_succ _))⟩,?_⟩
  rw [named,dite_eq_left j.isLt]
  change some (P.label ((Fintype.equivFin _).symm (Fintype.equivFin _ e)).val) = _
  rw [Equiv.symm_apply_apply]
  exact congrArg some (from_key P f)

def row (b : Stop.Known X (qChoice bg err h₀) σ) (p : LocalTestParams)
    (t : Pass bg h₀ H) : Kind bg → Bid A t.q
  | .inl i => treeRow b p t i
  | .inr (.inl i) => quickRow b p t i
  | .inr (.inr i) => singleRow b p t i

def board (b : Stop.Known X (qChoice bg err h₀) σ) (p : LocalTestParams) :
    Menu A bg h₀ (count bg) :=
  fun _ t j => row b p t ((Fintype.equivFin (Keys bg)).symm j).1

def owner (P : Trial A) (bg : Background) {err : ℝ} (h₀ : 0 < err) :
    Owners A.n bg h₀ (count bg) (Physical.Edge A.n) :=
  fun _ t j => named P t ((Fintype.equivFin (Keys bg)).symm j).2

include sz in
lemma select (P : Trial A) (m : key f ∈ (subgraph t₁).edgeSet) (p : LocalTestParams) (i : Kind bg) :
    ∃ j, owner P bg h₀ H t₁ j = some f ∧ board b p H t₁ j = row b p t₁ i := by
  obtain ⟨v,z⟩ := named_edge sz P m
  exact ⟨Fintype.equivFin (Keys bg) (i,v),by simp only [owner,Equiv.symm_apply_apply,z],
    by simp only [board,Equiv.symm_apply_apply]⟩

lemma menu_rows (P : Trial A) (p : LocalTestParams) :
    HasTree b p (board b p) (owner P bg h₀) ∧
    HasQuick b p (board b p) (owner P bg h₀) ∧
    HasSingle b p (board b p) (owner P bg h₀) :=
  ⟨fun _ _ sz _ m i => select sz b P m p (.inl i),
   fun _ _ sz _ m i => select sz b P m p (.inr (.inl i)),
   fun _ _ sz _ m i => select sz b P m p (.inr (.inr i))⟩

include ctx pay lp in
lemma board_ok (t : Pass bg h₀ H) (j : Fin (count bg)) (d : Badge A t) :
    Budgeted X ch Mp C₀ C a₀ t d (board b p H t j) := by
  unfold board
  generalize ((Fintype.equivFin (Keys bg)).symm j).1 = v
  rcases v with i|i|i
  · exact treeRow_ok ctx pay b lp _ _ _
  · exact quickRow_ok ctx pay b lp _ _ _
  · exact singleRow_ok ctx b lp _ _ _


end
end NewtonI.Interval

