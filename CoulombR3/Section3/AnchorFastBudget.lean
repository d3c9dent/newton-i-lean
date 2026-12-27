import CoulombR3.Section3.AnchorSlowBudget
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

variable (h : Frame D I) (f : Model h.slot)

def fastAt (W R : ℝ) (j : RoughPin) (p : PinsLeft h.slot) (z x : PhasePoint) :=
  (Metric.closedBall (0 : PhasePoint) W).indicator (fun y =>
    let w := first h j p y
    ballPart (f.center w) R z (f.test w)) x

lemma fastAt_m {j : X → RoughPin} {p : X → PinsLeft h.slot} {z x : X → PhasePoint}
    (mj : Measurable j) (mp : Measurable p) (mz : Measurable z) (mx : Measurable x) :
    Measurable (fun a => fastAt h f W R (j a) (p a) (z a) (x a)) := by
  have b : Measurable (fun a => first h (j a) (p a) (x a)) :=
    mj.prodMk ((h.fast_m.comp (mj.prodMk mx)).prodMk mp)
  simp only [fastAt,Set.indicator]
  exact Measurable.ite (mx measurableSet_closedBall) (part_m (f.mc.comp b) mz _
    (f.mt.comp b)) measurable_const

def above (W R T : ℝ) (j : RoughPin) (p : PinsLeft h.slot) (z : PhasePoint) :=
  (area T)⁻¹ * ∫⁻ x, fastAt h f W R j p z x ∂volume

lemma above_m {j : X → RoughPin} {p : X → PinsLeft h.slot} {z : X → PhasePoint}
    (mj : Measurable j) (mp : Measurable p) (mz : Measurable z) :
    Measurable (fun a => above h f W R T (j a) (p a) (z a)) :=
  measurable_const.mul (Measurable.lintegral_prod_right
    (fastAt_m h f (mj.comp measurable_fst) (mp.comp measurable_fst)
      (mz.comp measurable_fst) measurable_snd))

lemma above_cost [∀ j, IsFiniteMeasure (ν₁ j)] (cost : f.costs ν₁ K)
    (W R T : ℝ) (j : RoughPin) :
    (∫⁻ p, ∫⁻ z, above h f W R T j p z ∂volume ∂rest ν₁ h.slot) ≤
      (area T)⁻¹ * (area W * (area R*K)) := by
  refine exchange (μ:=rest ν₁ h.slot) (ρ₁:=volume) (σ:=(volume : Measure PhasePoint))
    (τ:=(area T)⁻¹) (c:=area R) (F:=fun y => f.test (first h j y.1 y.2))
    (G₀':=fun q => fastAt h f W R j q.1.1 q.1.2 q.2)
    (E:=Metric.closedBall 0 W)
    (fastAt_m h f measurable_const measurable_fst.fst measurable_fst.snd measurable_snd)
    (f.mt.comp (measurable_const.prodMk
      ((h.fast_m.comp (measurable_const.prodMk measurable_snd)).prodMk measurable_fst)))
    measurableSet_closedBall ?_ (fun x _ => cost j (h.fast j x))
  intro p x
  by_cases a : x ∈ Metric.closedBall (0 : PhasePoint) W
  · simp only [fastAt,Set.indicator_of_mem a]
    exact (part_integral ..).le
  simp [fastAt,a]

lemma above_major {p : PinsLeft h.slot} {j : RoughPin} {c : ℝ≥0∞} (tp : 0 < T)
    (live : ∀ y, ‖y-z'‖ ≤ T → let q := first h j p y
      ‖y‖ ≤ W ∧ ‖z - f.center q‖ ≤ R ∧ c ≤ f.test q) :
    c ≤ above h f W R T j p z := by
  refine part_average (z:=z') tp ?_
  intro y hy
  obtain ⟨e,a,b⟩ := live y hy
  have d : y ∈ Metric.closedBall (0 : PhasePoint) W := by simpa using e
  rw [fastAt,Set.indicator_of_mem d]
  exact b.trans_eq (part_mem a _).symm
end Model

end
end CoulombR3.Section3.Anchor
