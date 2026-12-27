import NewtonI.Chord.Paid

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Chord
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Anchor NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {n : ℕ} {N M ζ : ℝ} {w : V}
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
  {time₀ : TreeVolume.Times a.q} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : V} {fixed mode : Bool}


open TreeVolume.Kick (cast_sub)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m)
variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ : Fin A.n} {p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} 
  {ν₁ : I → Measure RoughPin} {ξ : I} {c₀ t₁ t₂ : ℝ}
variable {π₀ : Pilot B n} [Short B]

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

variable {π₁ : Tariff} {l : ℕ} {Y : Pair} {μ : Others h.slot → Measure RoughPin} {E F : Set (Input h.slot)}
  {K₁ K₂ : ℝ≥0∞} {i₁ i₂ : Others h.slot}

def windowsFee (π₁ : Tariff) (B : Coarse.Kit) (l : ℕ) :=
  ENNReal.ofReal (π₁.fee) * ENNReal.ofReal 2 *
    ENNReal.ofReal (257 * unitBallVolumeR3 * π₁.extent ^ 2) * bulk π₁ B l

lemma chargeTime (law : Laws h π₁ B l μ) (i : Others h.slot) (me : MeasurableSet E)
    (b : ∀ (j : RoughPin) (Y : Pair) (π : PinsLeft h.slot),
      ∃ t, ∀ q, (j,Y,update π i q) ∈ E → |q.1-t| ≤ δ) :
    Paid h μ (windowsFee π₁ B l * ENNReal.ofReal δ) E := by
  unfold windowsFee
  rw [mul_right_comm _ (bulk ..),mul_right_comm _ (ENNReal.ofReal (257 * _ * _)),
    mul_assoc _ (ENNReal.ofReal 2),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  refine charge h law i me ?_
  intro j Y π
  obtain ⟨t,b₁⟩ := b j Y π
  obtain ⟨m,hp,dom⟩ := (law.2 i).dom
  let : IsFiniteMeasure (roughPinVelocityLaw (π₁.extent)) :=
    ⟨(roughPinVelocityLaw_total (π₁.rpos)).trans_lt ENNReal.ofReal_lt_top⟩
  have dom' : μ i ≤ ENNReal.ofReal (π₁.fee) •
      (volume.prod (m.prod (roughPinVelocityLaw (π₁.extent)))) :=
    by
      refine dom.trans ?_
      have w : FreePin.ref B.Tbar B.T (π₁.extent) m ≤
          volume.prod (m.prod (roughPinVelocityLaw (π₁.extent))) :=
        Measure.prod_mono Measure.restrict_le_self le_rfl
      intro E
      rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
      exact mul_le_mul' le_rfl (w E)
  rw [show 2*δ = (t+δ)-(t-δ) by ring]
  refine (measure_mono ?_).trans (roughPin_time_window (π₁.rpos) dom')
  intro q eq
  have v := abs_le.mp (b₁ q eq)
  exact ⟨by linarith,by linarith⟩

def speedFee (π₁ : Tariff) (B : Coarse.Kit) (l : ℕ) :=
  ENNReal.ofReal (π₁.fee) * ENNReal.ofReal (B.T - -B.Tbar) *
    ENNReal.ofReal (257 * unitBallVolumeR3) * bulk π₁ B l

def slowPin (u₁ : ℝ) (i : Others h.slot) : Set (Input h.slot) :=
  {o | ‖(o.2.2 i).2.2‖ ≤ u₁}

lemma chargeSpeed (law : Laws h π₁ B l μ) (i : Others h.slot) (p : 0 < u₁) :
    Paid h μ (speedFee π₁ B l * ENNReal.ofReal (u₁^2)) (slowPin h u₁ i) := by
  unfold speedFee
  rw [mul_right_comm _ (bulk ..),mul_assoc _ (ENNReal.ofReal (257 * _)),
    ← ENNReal.ofReal_mul' (sq_nonneg u₁)]
  have mi : Measurable (fun o : Input h.slot => o.2.2 i) :=
    (measurable_pi_apply i).comp measurable_snd.snd
  refine charge h law i (mi (CoulombR3.Section3.Anchor.Model.smallVelocity_m u₁)) ?_
  intro j Y π
  refine (measure_mono ?_).trans (Mount.velocity_cost (law.2 i) (π₁.rpos) p)
  intro q hq
  simpa only [CoulombR3.Section3.Anchor.Model.smallVelocity,slowPin,mem_ofPred,update_self] using hq
end Pivot

end
end NewtonI.Chord

