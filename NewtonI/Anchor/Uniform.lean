import NewtonI.Anchor.Transport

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

open NewtonI.Speed (amp amp_one)
open NewtonI.Coarse (vector errAt phaseAt)
open TreeVolume.Kick (cast_sub shear_gap)
variable {φ : V → Fin A.n} {X : ℝ → Pair} {i₀ : Fin A.n}

namespace Frame
variable (h : Frame D I)

lemma smooth_bounded [Short B] (L : RoughSpatialField) (z : PhasePoint) (ht : t ∈ B.interval) :
    ‖NewtonI.Lag.move B L t z‖ ≤ 2*‖NewtonI.Lag.move B L 0 z‖+L.bound := by
  let X : RoughLeg (B.interval) L.value 0 :=
    RoughLeg.ofSpatialFlow L (B.zero) integrableOn_zero z
  have a := B.zero
  rw [NewtonI.Lag.move_at ht,NewtonI.Lag.move_at a]
  change ‖vector X t‖ ≤ 2*‖vector X 0‖+L.bound
  have d (s) (hs : s ∈ B.interval) : |s-0| ≤ 1 := by
    rw [sub_zero,abs_le]; constructor <;> linarith [hs.1,hs.2,B.span,shortTime B]
  have v (s) (hs : s ∈ B.interval) : ‖X.v s‖ ≤ ‖vector X 0‖+L.bound := by
    refine (norm_le_norm_sub_add (X.v s) (X.v 0)).trans ?_
    rw [X.v_equation _ a _ hs,add_comm]
    refine add_le_add (norm_snd_le (vector X 0)) ?_
    simp only [Pi.zero_apply,add_zero]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun r _ => L.value_bound _ _)).trans
        (mul_le_of_le_one_right L.bound_nonneg (d _ hs))
  refine max_le ?_ ((v t ht).trans (by linarith [norm_nonneg (vector X 0)]))
  have g := norm_le_norm_sub_add (X.x t) (X.x 0)
  rw [X.x_equation _ a _ ht] at g
  refine g.trans ((add_le_add
    ((intervalIntegral.norm_integral_le_of_norm_le_const
      (fun s m => v s (uIcc_subset_Icc a ht (uIoc_subset_uIcc m)))).trans
        (mul_le_of_le_one_right (add_nonneg (norm_nonneg _) L.bound_nonneg) (d _ ht)))
    (norm_fst_le (vector X 0))).trans_eq ?_)
  ring
end Frame

end
end NewtonI.Anchor
