import CoulombR3.Section3.AnchorSlowBill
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
def smallVelocity (Y : ℝ) := {p : RoughPin | ‖p.2.2‖ ≤ Y}
lemma smallVelocity_m (Y : ℝ) : MeasurableSet (smallVelocity Y) :=
  measurableSet_le measurable_snd.snd.norm measurable_const

lemma velocity_cost {c₁ c₂ R₁ Y : ℝ} {m : Measure RoughPin}
    (ctl : TreeVolume.Control B.Tbar B.T R₁ c₁ c₂ m) (rp : 0 < R₁) (yp : 0 < Y) :
    m (smallVelocity Y) ≤ ENNReal.ofReal c₂ * ENNReal.ofReal (B.T - -B.Tbar) *
      ENNReal.ofReal (257 * unitBallVolumeR3 * Y^2) := by
  obtain ⟨d',i,v⟩ := ctl.dom
  apply rough_ordinary_pin_fiber rp _ _ v (smallVelocity_m _)
  intro t ht x
  have eq : {u | (t,x,u) ∈ smallVelocity Y} = Metric.closedBall (0 : R3) Y := by
    ext u; simp [smallVelocity]
  rw [eq]
  exact roughPinVelocityLaw_ball _ _ yp

def fastBill (W Y R T : ℝ) (p : Config I) :=
  (smallVelocity Y).indicator
    (fun j => above h f W R T j (fun i => p.1 i.val) p.2) (p.1 h.slot)

lemma fastBill_m {Y : ℝ} : Measurable (fastBill h f W Y R T) := by
  change Measurable (fun p => fastBill h f W Y R T p)
  simp only [fastBill,Set.indicator]
  have p : Measurable (fun y : Config I => y.1 h.slot) :=
    (measurable_pi_apply _).comp measurable_fst
  exact Measurable.ite (p (smallVelocity_m _)) (above_m _ _ p
    (Measurable.of_eval fun j : Others h.slot =>
      (measurable_pi_apply j.val).comp measurable_fst) measurable_snd) measurable_const

lemma fastBill_cost [∀ j, IsFiniteMeasure (ν₁ j)] {Y : ℝ}
    (law : ν₁ h.slot (smallVelocity Y) ≤ K₁) (cost : f.costs ν₁ K) (W R T : ℝ) :
    (∫⁻ p, fastBill h f W Y R T p ∂((Measure.pi ν₁).prod volume)) ≤
    K₁ * ((area T)⁻¹ * (area W * (area R*K))) := by
  rw [split_integral (fastBill_m h f) h.slot]
  refine le_trans ?_ (mul_le_mul_left law _)
  rw [mul_comm (ν₁ h.slot _),←setLIntegral_const,←lintegral_indicator (smallVelocity_m _)]
  apply lintegral_mono
  intro j
  by_cases b : j ∈ smallVelocity Y
  · simp only [fastBill,merge_same,merge_other,Set.indicator_of_mem b]
    exact above_cost h f cost _ _ _ _
  simp [fastBill,merge_same,b]
end Model

end
end CoulombR3.Section3.Anchor
