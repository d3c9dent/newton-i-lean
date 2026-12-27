import CoulombR3.Section3.ChordPaid
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.OneChord
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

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


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ}

variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ i₁ : Fin n} {x y u v w : V} {j₁ j₂ : I} {p p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} {mode : Bool}
  {ν₁ : I → Measure RoughPin} {ξ : I}

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

variable {Y : Pair} {μ : Others h.slot → Measure RoughPin} {E F : Set (Input h.slot)}
  {K₁ K₂ : ℝ≥0∞} {i₁ i₂ : Others h.slot}

def windowsFee (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (n l : ℕ) :=
  ENNReal.ofReal (fee r B A n) * ENNReal.ofReal 2 *
    ENNReal.ofReal (257 * unitBallVolumeR3 * extent r B ^ 2) * bulk r B A l

lemma chargeTime (law : Laws h r B A n l μ) (i : Others h.slot) (me : MeasurableSet E)
    (b : ∀ (j : RoughPin) (Y : Pair) (π : PinsLeft h.slot),
      ∃ t, ∀ q, (j,Y,update π i q) ∈ E → |q.1-t| ≤ δ) :
    Paid h μ (windowsFee r B A n l * ENNReal.ofReal δ) E := by
  unfold windowsFee
  rw [mul_right_comm _ (bulk ..),mul_right_comm _ (ENNReal.ofReal (257 * _ * _)),
    mul_assoc _ (ENNReal.ofReal 2),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  refine charge h law i me ?_
  intro j Y π
  obtain ⟨t,b₁⟩ := b j Y π
  obtain ⟨m,hp,dom⟩ := (law.2 i).dom
  let : IsFiniteMeasure (roughPinVelocityLaw (extent r B)) :=
    ⟨(roughPinVelocityLaw_total (extent_pos r B)).trans_lt ENNReal.ofReal_lt_top⟩
  have dom' : μ i ≤ ENNReal.ofReal (fee r B A n) •
      (volume.prod (m.prod (roughPinVelocityLaw (extent r B)))) :=
    by
      refine dom.trans ?_
      have w : FreePin.ref B.Tbar B.T (extent r B) m ≤
          volume.prod (m.prod (roughPinVelocityLaw (extent r B))) :=
        Measure.prod_mono Measure.restrict_le_self le_rfl
      intro E
      rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
      exact mul_le_mul' le_rfl (w E)
  rw [show 2*δ = (t+δ)-(t-δ) by ring]
  refine (measure_mono ?_).trans (roughPin_time_window (extent_pos r B) dom')
  intro q eq
  have v := abs_le.mp (b₁ q eq)
  exact ⟨by linarith,by linarith⟩

def speedFee (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (n l : ℕ) :=
  ENNReal.ofReal (fee r B A n) * ENNReal.ofReal (B.T - -B.Tbar) *
    ENNReal.ofReal (257 * unitBallVolumeR3) * bulk r B A l

def slowPin (u₁ : ℝ) (i : Others h.slot) : Set (Input h.slot) :=
  {o | ‖(o.2.2 i).2.2‖ ≤ u₁}

lemma chargeSpeed (law : Laws h r B A n l μ) (i : Others h.slot) (p : 0 < u₁) :
    Paid h μ (speedFee r B A n l * ENNReal.ofReal (u₁^2)) (slowPin h u₁ i) := by
  unfold speedFee
  rw [mul_right_comm _ (bulk ..),mul_assoc _ (ENNReal.ofReal (257 * _)),
    ← ENNReal.ofReal_mul' (sq_nonneg u₁)]
  have mi : Measurable (fun o : Input h.slot => o.2.2 i) :=
    (measurable_pi_apply i).comp measurable_snd.snd
  refine charge h law i (mi (Model.smallVelocity_m u₁)) ?_
  intro j Y π
  refine (measure_mono ?_).trans (Model.velocity_cost (law.2 i) (extent_pos r B) p)
  intro q hq
  simpa only [Model.smallVelocity,slowPin,mem_ofPred,update_self] using hq
end Pivot

end
end CoulombR3.Section3.OneChord
