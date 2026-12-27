import NewtonI.Joined.Read
import NewtonI.Anchor.Forest

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.TwoChords.Paper
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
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

abbrev leftType {I : Type} [Fintype I] (i : I) : Fintype (Others i) := inferInstance
attribute [local instance high] leftType

def taxes (h : Mount t₁) (F : PriceData)
    (j : Others h.slot) := tax t₁ F j.val

def debits (h : Mount t₁) (ch : FixedChoice bg err h₀) (a₀ : ℝ) (P' : Trial A)
    (j : Others h.slot) := paidTax t₁ ch a₀ P' j.val

include wt in
lemma witness_at (j : Others h₁.slot) :
    h₁.compare B fixed L mode y₁ (h₁.old j.val) (y₁.2.2 j).1 -
      h₁.compare B fixed L mode y₁ (h₁.before (h₁.old j.val)) (y₁.2.2 j).1 = (y₁.2.2 j).2 := by
  let x := Anchor.followAt A (Anchor.cutDepth A bg err) fixed (h₁.launch mode y₁) y₁.2.1
  have d := h₁.reads j.property B L x (h₁.bundle y₁)
  rw [Frame.bundle,merge_other h₁.slot _ _ j] at d
  exact d

include pic att only in
lemma outside_free (j : Others h₁.slot) : j.val.val ∉ tags t₁ :=
  fun m => h₁.untagged pic att only _ j.property m.2.1

include env₁ pic cx wt att only in
lemma high_tree (nz : deposit (taxes h₁ F) y₁.2.2 ≠ 0) :
    TreeReport (leftSlots cx.extra h₁.toFrame) P F B (h₁.compare B fixed L mode y₁)
      (taxes h₁ F) y₁.2.2 := by
  intro j
  have eq := wt.others j
  have m : (y₁.2.2 j).1 ∈ Icc (-B.Tbar) P.P.s := by
    rw [eq]
    exact (clocks_on pic env₁ j.val.val).1
  have p := deposit_ne nz j
  rw [taxes,eq] at p
  have u := installed pic env₁ j.val (outside_free pic att only j) p
  refine ⟨m,h₁.old j.val,h₁.before (h₁.old j.val),rfl,?_⟩
  have a₁ : code t₁ (h₁.old j.val) = (t₁.turn.child j.val.val).val :=
    congrArg Subtype.val (h₁.old_child _)
  have a₂ : code t₁ (h₁.before (h₁.old j.val)) = (t₁.turn.father j.val.val).val :=
    congrArg Subtype.val (h₁.old_father _)
  rw [witness_at wt j,a₁,a₂,taxes,eq]
  exact u


end
end NewtonI.TwoChords.Paper

