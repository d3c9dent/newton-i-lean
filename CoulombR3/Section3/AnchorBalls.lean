import CoulombR3.Section3.AnchorAccurate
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

variable {X Y W' : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W']
    {ξ : I} {ν₁ : I → Measure RoughPin} {μ : Measure X} {ρ₁ : Measure Y}
    {f₁ : X → ℝ≥0∞} {K₁ K₂ : ℝ≥0∞}

attribute [local instance] TreeVolume.phaseHaar
lemma area_center (z : PhasePoint) (R : ℝ) :
    volume (Metric.closedBall z R) = area R :=
  Measure.addHaar_closedBall_center _ _ _

lemma area_pos (p : 0 < R) : 0 < area R :=
  (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr p)).trans_le
    (measure_mono Metric.ball_subset_closedBall)

lemma area_scale (p : 0 ≤ R) (q : 0 ≤ W) :
    area (R*W) = ENNReal.ofReal R ^ 6 * area W := by
  unfold area
  rw [Measure.addHaar_closedBall volume _ (mul_nonneg p q),Measure.addHaar_closedBall volume _ q]
  have d : Module.finrank ℝ PhasePoint = 6 := by
    simp [PhasePoint,Module.finrank_prod,R3]
  rw [d,mul_pow,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow p,mul_assoc]

def ballPart (z : PhasePoint) (R : ℝ) (x : PhasePoint) (f : ℝ≥0∞) :=
  (Metric.closedBall z R).indicator (fun _ => f) x
lemma part_m {z x : X → PhasePoint} (mz : Measurable z) (mx : Measurable x) (R : ℝ)
    (mf : Measurable f₁) : Measurable (fun y => ballPart (z y) R (x y) (f₁ y)) := by
  simp only [ballPart,Set.indicator]
  exact Measurable.ite (measurableSet_le (mx.dist mz) measurable_const) mf measurable_const
lemma part_mem (h : ‖z-z'‖ ≤ R) (c : ℝ≥0∞) : ballPart z' R z c = c :=
  Set.indicator_of_mem (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact h)) _
lemma part_le (z z' : PhasePoint) (R : ℝ) (c : ℝ≥0∞) : ballPart z R z' c ≤ c := by
  unfold ballPart Set.indicator;split;exact le_rfl;exact bot_le
lemma part_integral (z : PhasePoint) (R : ℝ) (c : ℝ≥0∞) :
    ∫⁻ x, ballPart z R x c ∂volume = area R * c := by
  unfold ballPart
  rw [lintegral_indicator measurableSet_closedBall,setLIntegral_const,area_center,mul_comm]
lemma part_average {c : ℝ≥0∞} {f : PhasePoint → ℝ≥0∞} (p : 0 < R)
    (h : ∀ y : PhasePoint, ‖y-z‖ ≤ R → c ≤ f y) :
    c ≤ (area R)⁻¹ * ∫⁻ x, f x ∂volume := by
  have v := ENNReal.inv_mul_cancel_left (b:=c) (area_pos p).ne' (area_fin R)
  conv_lhs => rw [←v,←part_integral z]
  apply mul_le_mul_right
  apply lintegral_mono
  intro y
  simp only [ballPart,Set.indicator]
  split
  next hy => exact h y (by rw [←dist_eq_norm]; exact hy)
  exact bot_le

end
end CoulombR3.Section3.Anchor
