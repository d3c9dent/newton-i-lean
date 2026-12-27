import NewtonI.Joined.Volume
import CoulombR3.Section3.JoinedChoose
import NewtonI.Spread.Offer

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.TwoChords.Paper
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread hiding mu₀ mu₁
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 410000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial
variable {A : Cover.Family} {P : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}
open CoulombR3.Section3.TwoChords.CoreGraph
open CoulombR3.Section3.TwoChords.Paper (Choices Channels ticks Slots marginal projection deposit excess deposit_ne two_prod)
open NewtonI.Spread (timeCharge timeCharge_m conditional Short)
variable {α β γ : ℝ≥0∞} {μ Q : ℝ} {e : Physical.Edge A.n}
  {T : Set (Pins.Times A.n)} {ρ : I → RoughPin → ℝ≥0∞}
  {w₂ : Fin 2 → a.J.verts × a.J.verts} {Z₀ : a.J.verts → PhasePoint}


open NewtonI.Anchor (Frame)
open NewtonI.Spread (Layout)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m)
open CoulombR3.Section3.TwoChords.Paper (Extra ends raised sub_raised clocks clocks_m)
variable {f : Fin 2 → V × V} {i₀ : Fin 2} {g : Frame D I}
    {Y₀ : V → ℝ → PhasePoint} {x₀ y₀ : V} {S₂ : Finset V}
    {h₂ : Slots G (I ⊕ Fin 2)}

open NewtonI.Timing
open NewtonI.Seed (Pass Guard subgraph Picture Badge Bid Timer)
open NewtonI.Anchor (Mount wallet mu₀ iota)
open NewtonI.Spread (Exposure edge_time Support_of_hit)
open NewtonI.Tree (PriceData priceData)
open scoped Sym2
variable {p₂ : I → RoughPin} {Y₂ : a.J.verts → ℝ → PhasePoint}
  {G₁ : SimpleGraph a.J.verts} {S₁ : Finset a.J.verts} {h : Mount a}
  {s₂ : Slots G₁ (I ⊕ Fin 2)} {F : PriceData}
  {L₁ : Level A.n (zoom F) μ C} {apex : Option (Physical.Edge A.n)}
  {I₀ J₀ : Full A.n} {S₀ : Finset (PairId A.n)} {a' b' : ℝ} [Short B]

variable (env : Setting a P ch C₀ F B μ C apex)
    (chan : Channels a w₂)

open NewtonI.Tree (capD)
open NewtonI.Seed (fees tags)
open CoulombR3.Section3.TwoChords.Paper (excess_le excess_mul)
variable {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₃ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {P' : Trial A} {C₁ : ℝ}
  {j₁ : Core t₁.q t₁.J} {h₁ : Mount t₁} {y₁ : Input h₁.slot} {mode fixed : Bool}
  (pic : Picture P ch Mp C₀ C₁ a₀ t₁ m₀ r₁ tm z₃)

open NewtonI.Coordinates
open NewtonI.Seed (rate_band pair_tagged)
variable {w₃ : Choices t₁} (cx : Channels t₁ w₃)
    (env₁ : Setting t₁ P ch C₀ F B μ C apex)

variable (wt : h₁.Witness B fixed L P mode (focus t₁.J z₃).1 y₁)
    (att : h₁.Attached e) (only : Anchor.Only P (subgraph t₁) e)

attribute [local instance high] leftType
open NewtonI.Spread (roomR standby padFee price_one)
open NewtonI.Seed (mu₁)
open CoulombR3.Section3.TwoChords.Residence (thick)
variable (base₀ : Setting t₁ P ch C₀ F B mu₀ C none)
    (base₁ : Setting t₁ P ch C₀ F B mu₁ C (some e))
    {low : Level A.n (zoom F) mu₀ C} {high : Level A.n (zoom F) mu₁ C}
    (lf : C*(A.n:ℝ)^(1/3:ℝ) ≤ low.fixed)
    (hf : C/Q ≤ high.fixed) (qp : 0 < Q) (up : P.G.Q e ≤ Q) (dw : Q ≤ 2*P.G.Q e)
    (rule : high.direct = true → Residence.FirstRange P e)
    {gap : ℝ}
    (pic₀ : Picture P ch Mp C₀ C₁ a₀ t₁ m₀ r₁ (NewtonI.Seed.start t₁) z₃)
    (cl : Speed.Clear t₁) (small : Speed.Maximal P (subgraph t₁) mu₀)
    (fld : Coarse.Field A B L) (mtch : Physical.Matches bg A A.n) (bk : a₀ = B.Tbar)
    (g₀ : NewtonI.Spread.Fixed ch a₀ A.b B L)

open CoulombR3.Section3.TwoChords.Paper (LegalPair grids choices card_pairs card_grid)
variable (cap : Fintype.card t₁.J.verts ≤ k)
    (sp : NewtonI.Spread.Supply (priceData A bg ch a₀))
    (safe : ∀ j : Others h₁.slot, j.val.val ∉ tags t₁)

variable {low₁ : Level A.n (zoom (priceData A bg ch a₀)) mu₀ C}
  {high₁ : Level A.n (zoom (priceData A bg ch a₀)) mu₁ C}
  (pd : 0 < gap)
open NewtonI.Seed (Inside localCost)

open CoulombR3.Section3.TwoChords.Paper (choose_second choose_two split_omitted)
variable (rk : 2 ≤ graphNullity (subgraph t₁).coe)

def lagCut (r : CoulombR3.Section3.Coordinates.Range) (a₁ : ℝ) (n : ℕ) :=
  (n:ℝ)^(-mu₀-2*a₁) / NewtonI.Spread.trials r

include rk small in
lemma span_choice
    (hit : t₀ ∈ NewtonI.Spread.matching P t₁ a') :
    ∃ w : LegalPair t₁, lagCut (Tree.scaleRange bg h₀) a' A.n ≤
      NewtonI.Spread.spread t₁ t₀ (w.val 0) := by
  have u := NewtonI.Spread.tests_one bg h₀
  obtain ⟨p,m,d⟩ := hit
  obtain ⟨w,c,h⟩ := choose_second rk m
  refine ⟨⟨w,c⟩,?_⟩
  change _ ≤ NewtonI.Spread.spread t₁ t₀ (w 0)
  rw [h,lagCut,div_le_iff₀ (by linarith only [u])]
  have mp := small (side t₁ p) (show (subgraph t₁).Adj (code t₁ p.1) (code t₁ p.2)
    from ⟨_,_,m.1,rfl,rfl⟩)
  have hd : 0 ≤ NewtonI.Spread.spread t₁ t₀ p := width_nn ..
  have r₁ : 0 < (A.n:ℝ) := P.nn
  have wp := Real.rpow_pos_of_pos r₁ mu₀
  apply le_of_mul_le_mul_right _ wp
  rw [←Real.rpow_add r₁,show -mu₀-2*a'+mu₀ = -(2*a') by ring,Real.rpow_neg r₁.le,
    mul_comm _ (NewtonI.Spread.trials _)]
  exact d.trans (mul_le_mul_of_nonneg_left mp (mul_nonneg (by linarith only [u]) hd))

include base₀ pic₀ cl small fld mtch bk g₀ lf rk in
theorem capture_low (a₁ : ℝ) :
    omittedIntegral t₁.q P.eventμ (NewtonI.Spread.matching P t₁ a₁) (observedTimes z₃.1) ≤
      sumLow t₁ low B L (lagCut (Tree.scaleRange bg h₀) a₁ A.n) (focus t₁.J z₃) := by
  let d := lagCut (Tree.scaleRange bg h₀) a₁ A.n
  let Y (w : LegalPair t₁) := {q | q ∈ NewtonI.Spread.matching P t₁ a₁ ∧
    d ≤ NewtonI.Spread.spread t₁ q (w.val 0)}
  refine (split_omitted (a:=t₁) (Y:=Y) ?_).trans (Finset.sum_le_sum ?_)
  · intro t' b _
    obtain ⟨w,h⟩ := span_choice small rk b
    exact ⟨w,b,h⟩
  intro w _
  exact low_receipt w.property base₀ lf pic₀ cl small fld mtch bk g₀ (fun _ m _ => m.2)


end
end NewtonI.TwoChords.Paper
