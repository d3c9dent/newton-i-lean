import NewtonI.Anchor.Tree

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

namespace Frame
variable (h : Frame D I)

variable {Ω : Type} [MeasurableSpace Ω] {x₀ : Ω → ℝ → Pair}
   {p₃ : Ω → I → RoughPin} {u₃ : Ω → ℝ} {w₁ : Ω → PhasePoint}

lemma start_m (B : Coarse.Kit) (L : RoughSpatialField)
    (u : Measurable u₃) (w : Measurable w₁) :
    Measurable (fun x => NewtonI.Spread.start B L (u₃ x) (w₁ x)) := by
  refine L.pulse_flow_measurable (g:=fun _ : Ω => fun _ => 0) measurable_const
    (fun _ => integrableOn_zero) ?_ measurable_const (fun _ => (Coarse.rootTime B _).property)
    (fun _ => B.zero) w
  exact (continuous_subtypeVal.comp continuous_projIcc).measurable.comp u

lemma direct_m (i : I) : Measurable (h.direct i) := by
  unfold direct
  split_ifs
  · exact measurable_id
  exact measurable_id.neg

def Moves (x : Ω → ℝ → Pair) := ∀ u : Ω → ℝ, Measurable u → Measurable (fun i => x i (u i))
attribute [local irreducible] follow
lemma moves (B : NewtonBackground) (N R : ℝ) {q₀ : Ω → Pair}
    (s : Measurable u₃) (z : Measurable q₀) :
    Moves (fun i => follow B N R (u₃ i) (q₀ i)) :=
by
  intro u m
  simpa only [Function.comp_def] using (follow_cont B N R).measurable.comp ((s.prodMk z).prodMk m)

lemma view_m (B : Coarse.Kit) (L : RoughSpatialField) (x : Moves x₀) (i : V)
    (u : Measurable u₃) (w : Measurable w₁) :
    Measurable (fun v => h.view B L (x₀ v) i (u₃ v) (w₁ v)) := by
  unfold view
  split_ifs
  · exact (x _ u).fst
  · exact (x _ u).snd
  exact (NewtonI.Lag.move_m B L).comp (u.prodMk w)

lemma plant_m (B : Coarse.Kit) (L : RoughSpatialField) (x : Moves x₀)
    (m₁ : Measurable p₃) (i : V) :
    Measurable (fun v => h.plant B L (x₀ v) (p₃ v) i) := by
  induction i using WellFounded.induction (measure (D.dist h.left)).wf with
  | h i ih =>
    by_cases g : h.free i
    · have m := (measurable_pi_apply (h.idx i)).comp m₁
      have a := ih (h.pred i) (show D.dist _ _ < D.dist _ _ from Nat.lt_of_succ_le (h.below _ g.1).le)
      conv => arg 1; ext v; rw [plant,dite_eq_left g]
      exact start_m B L m.fst ((h.view_m B L x _ m.fst a).add ((h.direct_m _).comp m.snd))
    conv => arg 1; ext v; rw [plant,dite_eq_right g]
    exact measurable_const

lemma walk_m (B : Coarse.Kit) (L : RoughSpatialField) (x : Moves x₀)
    (m₁ : Measurable p₃) (i : V) (u : Measurable u₃) :
    Measurable (fun v => h.walk B L (x₀ v) (p₃ v) i (u₃ v)) :=
  h.view_m B L x _ u (h.plant_m B L x m₁ i)

end Frame

end
end NewtonI.Anchor
