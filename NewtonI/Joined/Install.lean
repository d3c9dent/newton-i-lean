import NewtonI.Joined.Tax
import NewtonI.Spread.Aligned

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

include env₁ pic in
lemma clocks_on (j : Ed t₁.q) :
    (z₃.1 j).1 ∈ Icc (-B.Tbar) P.P.s ∧ (z₃.1 j).1 ∈ B.interval :=
  edge_time P env₁.back env₁.stop _ _
    (Tree.edge_horizon (NewtonI.Seed.frame t₁) pic.seen.ready j)

include env₁ pic in
lemma installed (j : Core t₁.q t₁.J) (ut : j.val ∉ tags t₁)
    (nz : tax t₁ F j (z₃.1 j.val) ≠ 0) :
    Permit P (t₁.turn.child j.val).val (t₁.turn.father j.val).val (zoom F)
      (z₃.1 j.val).2 (tax t₁ F j (z₃.1 j.val)) (trunk A F) := by
  have clk := (clocks_on pic env₁ j.val).1
  let t := (z₃.1 j.val).1
  let z := (z₃.1 j.val).2
  change tax t₁ F j (t,z) ≠ 0 at nz
  change Permit _ _ _ _ z (tax t₁ F j (t,z)) _
  unfold tax at nz ⊢
  split at nz
  next l =>
    rw [ite_eq_left l]
    obtain ⟨lo,hi⟩ := Tree.box_small P.one (rate_band bg t₁.cut)
    have low : -1 ≤ t := (neg_le_neg (B.span.trans (NewtonI.Spread.shortTime B))).trans clk.1
    refine bridge_read env₁.exp (t₁.turn.ne j.val) clk.2 lo hi low ?_ nz
    rw [Tree.box_eq P.nn]
    exact cell_near (Real.rpow_pos_of_pos P.nn _) (pic.seen.eq.free j.val l)
  next l =>
    rw [ite_eq_right l]
    have no : j.val.val ∉ t₁.q.order.R.edgeSet :=
      fun h => ut (pair_tagged pic.reg.script pic.us.toPrefixOK pic.reg.dist h)
    have eq : z = Tree.actual t₁.turn (observedTimes z₃.1) P j.val := by
      change (observedData z₃.1 z₃.2).1 j.val = _
      rw [pic.seen.eq.kept _ (not_not.mp l),Tree.pinData,ite_eq_right (fun s => no s.1)]
    rw [eq] at nz ⊢
    exact free_read env₁.exp (t₁.turn.ne _) clk.2
      (fun _ _ => ⟨(Tree.capD_pos A).le,le_rfl⟩) nz


end
end NewtonI.TwoChords.Paper


