import CoulombR3.Section3.SpeedCone
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 170000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {epoch : (V → RoughPin) → ℝ} {E : Set (Config V)}

def phaseBall (W : ℝ) (V : Type) :=
  {p : Config V | p.2 ∈ Metric.closedBall (0 : PhasePoint) W}

lemma phase_meas : MeasurableSet (phaseBall W V) := measurable_snd measurableSet_closedBall

def area (W : ℝ) := volume (Metric.closedBall (0 : PhasePoint) W)

lemma area_fin (W : ℝ) : area W ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne

lemma phase_cost [∀ v, IsFiniteMeasure (ν v)] (mE : MeasurableSet E) (internal : E ⊆ phaseBall W V)
    (cost : ∀ z : PhasePoint, Measure.pi ν {p | (p,z) ∈ E} ≤ K) :
    ((Measure.pi ν).prod volume) E ≤ area W * K := by
  let Y := Metric.closedBall (0 : PhasePoint) W
  rw [Measure.prod_apply_symm mE]
  calc
    _ ≤ ∫⁻ z, Y.indicator (fun _ => K) z ∂volume := by
      refine lintegral_mono fun z => ?_
      change Measure.pi ν {p | (p,z) ∈ E} ≤ _
      by_cases h : z ∈ Y
      · rw [indicator_of_mem h]
        exact cost z
      have e : {p | (p,z) ∈ E} = ∅ :=
        Set.eq_empty_of_forall_notMem fun p u => h (@internal (p,z) u)
      rw [e,measure_empty]; exact bot_le
    _ = _ := by rw [lintegral_indicator measurableSet_closedBall,setLIntegral_const,mul_comm]; rfl

lemma many {c : ℝ} (cap : 1 ≤ c) (small : Fintype.card V ≤ l)
    (mass : ∀ y, ν y univ ≤ ENNReal.ofReal c) (S : Finset V) :
    ∏ y ∈ S, ν y univ ≤ ENNReal.ofReal c ^ l := by
  refine (Finset.prod_le_prod fun y (_ : y ∈ S) => mass y).trans ?_
  rw [Finset.prod_const]
  exact pow_le_pow_right' (ENNReal.one_le_ofReal.mpr cap)
    ((Finset.card_le_univ S).trans small)

def factor (r : Coordinates.Range) (B : ExtendedBackground) (A W : ℝ) (l n : ℕ) :=
  area W * (ENNReal.ofReal (fee r B A n) * ENNReal.ofReal (B.T - -B.Tbar) *
    ENNReal.ofReal (ceiling r B A)^l)

lemma sliced [∀ v, IsFiniteMeasure (ν v)] (mE : MeasurableSet E) (internal : E ⊆ phaseBall W V)
    (small : Fintype.card V ≤ l) (mass : ∀ y, ν y univ ≤ ENNReal.ofReal (ceiling r B A))
    (ctl : TreeVolume.Control B.Tbar B.T (extent r B) (ceiling r B A) (fee r B A n) (ν y))
    (pay : ∀ (p : V → RoughPin) (z : PhasePoint) t, t ∈ Kick.span B → ∀ x : R3,
      roughPinVelocityLaw (extent r B) {w | (update p y (t,x,w),z) ∈ E} ≤ K) :
    ((Measure.pi ν).prod volume) E ≤ factor r B A W l n * K := by
  unfold factor
  rw [mul_assoc (area W),mul_right_comm _ _ K]
  apply phase_cost mE internal
  intro z
  have m : MeasurableSet {p | (p,z) ∈ E} := (measurable_id.prodMk measurable_const) mE
  have j := many (show 1 ≤ ceiling r B A from le_max_left ..) small mass (Finset.univ.erase y)
  refine (roughPi_update_fiber ν y _ m ?_).trans (mul_le_mul' le_rfl j)
  obtain ⟨m₀,i,h⟩ := ctl.dom
  intro base
  refine rough_ordinary_pin_fiber (extent_pos r B) (ν y) m₀ h ?_ (pay base z)
  apply MeasurableSet.preimage m
  apply Measurable.of_eval
  intro v
  by_cases t : v = y
  · simp [t]; exact measurable_id
  simp only [update_of_ne t]; exact measurable_const

end
end CoulombR3.Section3.VelocityTest
