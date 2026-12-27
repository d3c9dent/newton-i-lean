import CoulombR3.Section3.AnchorBalls
import CoulombR3.Section3.AnchorSplit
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

variable {σ : Measure W'} {c τ : ℝ≥0∞}
    {G₀' : (X × Y) × W' → ℝ≥0∞} {F : X × W' → ℝ≥0∞} {E : Set W'}
    [SFinite μ] [SFinite ρ₁] [SFinite σ]

lemma exchange (m : Measurable G₀') (mf : Measurable F)
    (mt : MeasurableSet E) (mass : ∀ p x, (∫⁻ z, G₀' ((p,z),x) ∂ρ₁) ≤
        E.indicator (fun y => c * F (p,y)) x)
    (cost : ∀ x ∈ E, (∫⁻ p, F (p,x) ∂μ) ≤ K) :
    (∫⁻ p, ∫⁻ z, τ * (∫⁻ x, G₀' ((p,z),x) ∂σ) ∂ρ₁ ∂μ) ≤ τ * (σ E * (c*K)) := by
  rw [←lintegral_prod (fun q : X × Y => τ * (∫⁻ x, G₀' (q,x) ∂σ))
    (measurable_const.mul m.lintegral_prod_right').aemeasurable,
    lintegral_const_mul _ m.lintegral_prod_right',←lintegral_prod _ m.aemeasurable,
    lintegral_prod_symm _ m.aemeasurable]
  apply mul_le_mul_right
  rw [mul_comm (σ E),←setLIntegral_const,←lintegral_indicator mt]
  apply lintegral_mono
  intro x
  have a : Measurable fun q => G₀' (q,x) := m.comp (measurable_id'.prodMk measurable_const)
  dsimp only
  rw [lintegral_prod _ a.aemeasurable]
  refine (lintegral_mono (fun p => mass p x)).trans ?_
  by_cases t : x ∈ E
  · simp only [Set.indicator_of_mem t]
    rw [lintegral_const_mul _ (show Measurable (fun p => F (p,x)) from
      mf.comp (measurable_id'.prodMk measurable_const))]
    exact mul_le_mul_right (cost x t) _
  simp [t]

def rangeBox (W R : ℝ) : Set Pair :=
  {x | ‖x.1‖ ≤ W ∧ ‖x.2 - x.1‖ ≤ R}
lemma range_m : MeasurableSet (rangeBox W R) :=
  (measurableSet_le measurable_fst.norm measurable_const).inter
    (measurableSet_le (measurable_snd.sub measurable_fst).norm measurable_const)

lemma range_vol (W R : ℝ) : volume (rangeBox W R) = area W * area R := by
  rw [Measure.volume_eq_prod,Measure.prod_apply range_m,mul_comm,←show volume (Metric.closedBall (0 : PhasePoint) W) = area W from rfl,←setLIntegral_const,
    ←lintegral_indicator measurableSet_closedBall]
  apply lintegral_congr
  intro x
  by_cases a : ‖x‖ ≤ W
  · have p : x ∈ Metric.closedBall (0 : PhasePoint) W := by simpa using a
    rw [Set.indicator_of_mem p,←area_center x]
    congr 1
    ext y
    simp [rangeBox,dist_eq_norm,a]
  have p : x ∉ Metric.closedBall (0 : PhasePoint) W := by simpa using a
  rw [Set.indicator_of_notMem p]
  simp [rangeBox,a]

end
end CoulombR3.Section3.Anchor
