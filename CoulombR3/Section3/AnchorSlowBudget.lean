import CoulombR3.Section3.AnchorFactors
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

lemma below_cost [∀ j, IsFiniteMeasure (ν₁ j)] (cost : g.costs ν₁ K)
    (W S R T t : ℝ) :
    (∫⁻ p, ∫⁻ w, g.below W S R T t p w ∂volume ∂rest ν₁ ξ) ≤
      (area T * area T)⁻¹ * (area W * area S * (area R * area (2*R)*K)) := by
  rw [←range_vol W S]
  refine exchange (μ:=rest ν₁ ξ) (ρ₁:=volume) (σ:=(volume : Measure Pair)) (τ:=(area T * area T)⁻¹) (c:=area R * area (2*R)) (F:=fun y => g.test (second t y.1 y.2))
    (G₀':=fun q => g.slowAt W S R t q.1.1 q.1.2 q.2)
    (g.slowAt_m measurable_const measurable_fst.fst measurable_fst.snd measurable_snd)
    (g.mt.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)))
    (range_m (W:=W) (R:=S)) ?_ (fun x _ => cost _ _)
  intro p x
  by_cases h : x ∈ rangeBox W S
  · simp only [slowAt,Set.indicator_of_mem h]
    exact (g.joint_vol ..).le
  simp [slowAt,h]

lemma pair_average {f : Pair → ℝ≥0∞} {x : Pair} {c : ℝ≥0∞} (m : Measurable f)
    (p : 0 < T) (h : ∀ y, ‖y-x‖ ≤ T → c ≤ f y) :
    c ≤ (area T * area T)⁻¹ * ∫⁻ y, f y ∂volume := by
  rw [Measure.volume_eq_prod,lintegral_prod _ m.aemeasurable,ENNReal.mul_inv (Or.inl (area_pos p).ne') (Or.inl (area_fin T)),mul_assoc,
    ←lintegral_const_mul _ m.lintegral_prod_right']
  apply part_average (z:=x.1) p
  intro y hy
  exact part_average (z:=x.2) p (fun z hz => h (y,z) (max_le hy hz))

lemma below_major {p : PinsLeft ξ} {w x : Pair} {c : ℝ≥0∞} (tp : 0 < T)
    (live : ∀ y, ‖y-x‖ ≤ T → let z := second t p y
      y ∈ rangeBox W S ∧ ‖w.2 - g.center z‖ ≤ R ∧
        ‖w.1 - g.edge z‖ ≤ 2*R ∧ c ≤ g.test z) :
    c ≤ g.below W S R T t p w := by
  refine pair_average (x:=x) (g.slowAt_m measurable_const measurable_const measurable_const
    measurable_id') tp ?_
  intro y hy
  obtain ⟨e,a,b,z⟩ := live y hy
  rw [slowAt,Set.indicator_of_mem e,joint,part_mem a,part_mem b]
  exact z
end Model

end
end CoulombR3.Section3.Anchor
