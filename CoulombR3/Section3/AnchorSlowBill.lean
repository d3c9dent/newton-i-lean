import CoulombR3.Section3.AnchorFastBudget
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

namespace Model
variable (g : Model ξ) {T : ℝ}

def slowBill (W S R T : ℝ) (p : Config I) :=
  g.below W S R T (p.1 ξ).1 (fun i => p.1 i.val) ((p.1 ξ).2,p.2)

lemma slowBill_m : Measurable (g.slowBill W S R T) :=
  g.below_m ((measurable_pi_apply _).comp measurable_fst).fst
    (Measurable.of_eval fun j : Others ξ => (measurable_pi_apply j.val).comp measurable_fst)
    (((measurable_pi_apply _).comp measurable_fst).snd.prodMk measurable_snd)

lemma slow_law {d₁ d₂ d₃ d₄ d₅ : ℝ} {f : RoughPin → ℝ≥0∞} (m : Measurable f)
    (cost : ∀ t, (∫⁻ y, f (t,y) ∂volume) ≤ K) :
    (∫⁻ j, f j ∂volume.withDensity (slowPin d₁ d₂ d₃ d₄ d₅)) ≤
      ENNReal.ofReal (slowHeight d₃ d₄) * ENNReal.ofReal (d₂ - -d₁) * K := by
  rw [lintegral_withDensity_eq_lintegral_mul _ (slow_meas ..) m,Measure.volume_eq_prod,
    lintegral_prod _ ((slow_meas ..).mul m).aemeasurable,mul_right_comm,
    ← Real.volume_Icc,←setLIntegral_const,←lintegral_indicator measurableSet_Icc]
  apply lintegral_mono
  intro t
  by_cases h : t ∈ Icc (-d₁) d₂
  · rw [Set.indicator_of_mem h]
    refine le_trans (b:=(∫⁻ y, ENNReal.ofReal (slowHeight d₃ d₄) * f (t,y) ∂volume)) ?_ ?_
    · apply lintegral_mono
      intro y
      exact mul_le_mul_left (by simp [slowPin];split <;> simp) _
    rw [lintegral_const_mul _ (show Measurable (fun y => f (t,y)) from
      m.comp (measurable_const.prodMk measurable_id'))]
    exact mul_le_mul_right (cost t) _
  simp only [mem_Icc] at h
  simp [slowPin,slowBox,h]

variable [∀ j, IsFiniteMeasure (ν₁ j)]
lemma slowBill_cost {d₁ d₂ d₃ d₄ d₅ : ℝ}
    (law : ν₁ ξ = volume.withDensity (slowPin d₁ d₂ d₃ d₄ d₅))
    (cost : g.costs ν₁ K) (W S R T : ℝ) :
    (∫⁻ p, g.slowBill W S R T p ∂((Measure.pi ν₁).prod volume)) ≤
    ENNReal.ofReal (slowHeight d₃ d₄) * ENNReal.ofReal (d₂ - -d₁) *
      ((area T * area T)⁻¹ * (area W * area S * (area R * area (2*R)*K))) := by
  rw [split_integral (g.slowBill_m) ξ,law]
  simp only [slowBill,merge_same,merge_other]
  have m : Measurable (fun j : RoughPin => ∫⁻ p, ∫⁻ z,
      g.below W S R T j.1 p (j.2,z) ∂volume ∂rest ν₁ ξ) := by
    apply Measurable.lintegral_prod_right
    apply Measurable.lintegral_prod_right
    exact g.below_m measurable_fst.fst.fst measurable_fst.snd
      (measurable_fst.fst.snd.prodMk measurable_snd)
  apply slow_law m
  intro t
  have q : Measurable (fun j : PhasePoint × PinsLeft ξ =>
      ∫⁻ z, g.below W S R T t j.2 (j.1,z) ∂volume) :=
    Measurable.lintegral_prod_right (g.below_m measurable_const measurable_fst.snd
      (measurable_fst.fst.prodMk measurable_snd))
  dsimp only
  rw [lintegral_lintegral_swap q.aemeasurable]
  refine le_trans ?_ (g.below_cost cost W S R T t)
  apply lintegral_mono
  intro p
  have y : Measurable (fun w : Pair => g.below W S R T t p w) :=
    g.below_m measurable_const measurable_const measurable_id'
  dsimp only
  rw [Measure.volume_eq_prod (α:=PhasePoint) (β:=PhasePoint),lintegral_prod _ y.aemeasurable]
end Model

end
end CoulombR3.Section3.Anchor
