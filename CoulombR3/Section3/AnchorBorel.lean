import CoulombR3.Section3.AnchorTree
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {u v a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁' : PhasePoint}

variable {i₀ j₀ : Fin n} {e : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {Y₀ Q O D' H₁ τ δ₁ : ℝ} {z₀ : R3}

variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}

namespace Frame
variable (h : Frame D I)

variable {Ω : Type} [MeasurableSpace Ω] {x₀ : Ω → ℝ → Pair}
   {p₃ : Ω → I → RoughPin} {u₃ : Ω → ℝ} {w₁ : Ω → PhasePoint}

lemma start_m (B : ExtendedBackground) (L : RoughSpatialField)
    (u : Measurable u₃) (w : Measurable w₁) :
    Measurable (fun x => VelocityTest.start B L (u₃ x) (w₁ x)) := by
  refine L.pulse_flow_measurable (g:=fun _ : Ω => fun _ => 0) measurable_const
    (fun _ => integrableOn_zero) ?_ measurable_const (fun _ => (rootTime B _).property)
    (fun _ => Kick.zero B) w
  exact (continuous_subtypeVal.comp continuous_projIcc).measurable.comp u

lemma direct_m (i : I) : Measurable (h.direct i) := by
  unfold direct
  split_ifs
  · exact measurable_id
  exact measurable_id.neg

def Moves (x : Ω → ℝ → Pair) := ∀ u : Ω → ℝ, Measurable u → Measurable (fun i => x i (u i))
attribute [local irreducible] follow
lemma moves (B : ExtendedBackground) (N R : ℝ) {q₀ : Ω → Pair}
    (s : Measurable u₃) (z : Measurable q₀) :
    Moves (fun i => follow B N R (u₃ i) (q₀ i)) :=
by
  intro u m
  simpa only [Function.comp_def] using (follow_cont B N R).measurable.comp ((s.prodMk z).prodMk m)

lemma view_m (B : ExtendedBackground) (L : RoughSpatialField) (x : Moves x₀) (i : V)
    (u : Measurable u₃) (w : Measurable w₁) :
    Measurable (fun v => h.view B L (x₀ v) i (u₃ v) (w₁ v)) := by
  unfold view
  split_ifs
  · exact (x _ u).fst
  · exact (x _ u).snd
  exact (Lag.move_m B L).comp (u.prodMk w)

lemma plant_m (B : ExtendedBackground) (L : RoughSpatialField) (x : Moves x₀)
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

lemma walk_m (B : ExtendedBackground) (L : RoughSpatialField) (x : Moves x₀)
    (m₁ : Measurable p₃) (i : V) (u : Measurable u₃) :
    Measurable (fun v => h.walk B L (x₀ v) (p₃ v) i (u₃ v)) :=
  h.view_m B L x _ u (h.plant_m B L x m₁ i)

end Frame

end
end CoulombR3.Section3.Anchor
