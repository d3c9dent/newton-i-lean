import NewtonI.Anchor.Forest

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : Pair} {fixed mode : Bool}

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
open TreeVolume.Kick (cast_sub)
variable {h : Mount t₁}
  (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ r₁ tm z₀) (att : h.Attached e)
  (o : Only P (subgraph t₁) e) (sc : Stable bg P)

namespace Mount
include pic in
lemma clock (fld : Coarse.Field A B L) (back : a₀ = B.Tbar) (j : Ed t₁.q) :
    (z₀.1 j).1 ∈ Icc (-B.Tbar) P.P.s :=
  (edge_time P (pic.seen.back.trans back) fld.time.symm _ _
    (Tree.edge_horizon (Seed.frame t₁) pic.seen.ready j)).1

include pic att o sc in
lemma close (fld : Coarse.Field A B L) (back : a₀ = B.Tbar) :
    h.PinsClose B P (code t₁) (focus t₁.J z₀).1 (primary P.N) := by
  intro j no
  refine ⟨clock pic fld back j.val,?_⟩
  unfold VelocityTest.code
  rw [h.old_child,h.old_father,phaseAt,phaseAt,←cast_sub]
  change ‖(observedData z₀.1 z₀.2).1 j.val - Tree.actual t₁.turn (observedTimes z₀.1) P j.val‖ ≤ _
  by_cases d : lost t₁.q j.val
  · refine (cell_near (Real.rpow_pos_of_pos P.nn _) (pic.seen.eq.free j.val d)).trans ?_
    refine le_trans ?_ (sc.room.trans sc.primary_room)
    have v : Tree.rad H (Seed.rate bg t₁.cut) ≤ P.N^(-(1/2:ℝ)+(seedTau bg+mu₁/2)) := by
      apply Real.rpow_le_rpow_of_exponent_le P.one
      linarith only [(rate_band bg t₁.cut).2,Spread.lam_room bg,mu_gap.1,seedTau_pos bg]
    exact (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_mul_of_one_le_left (by positivity [P.nn]) (by norm_num))
  have v : j.val.val ∉ t₁.q.order.R.edgeSet := fun u =>
    untagged pic att o j no (pair_tagged pic.reg.script pic.us.toPrefixOK pic.reg.dist u).2.1
  rw [pic.seen.eq.kept _ (not_not.mp d),Tree.pinData,ite_eq_right (fun z => v z.1),sub_self,norm_zero]
  exact primary_nn P
end Mount

end
end NewtonI.Anchor
