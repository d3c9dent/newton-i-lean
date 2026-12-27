-- Adapted from CoulombR3/Section3/DoublePhase.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.DoubleMotion
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open NewtonI.Lag
open CoulombR3.Section3.Lag (Circuit box content box_mem box_m ball_eq box_eq sphere)
lemma unitBallVolumeR3_pos : 0 < unitBallVolumeR3 :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : R3) zero_lt_one).ne'
    measure_ball_lt_top.ne

lemma volume_closedBall_R3 (x : R3) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (unitBallVolumeR3 * r ^ 3) := by
  rw [← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  have h := volume_real_closedBall_R3 x hr
  rw [measureReal_def] at h
  rw [h, mul_comm]
variable (data : RoughFieldData B.Tbar B.T)
lemma WIntegrand_mass_le {t : ℝ} (_ht : t ∈ Icc (-B.Tbar) B.T)
    {C3 p q : ℝ} (hC3 : 0 < C3) (hp : 0 < p) (hq : 0 < q)
    (Xpos Xvel : ℝ → R3) :
    ∫⁻ z : PhasePoint,
        WIntegrand C3 p q Xpos Xvel (fun s => (move B data.field s z).1) (fun s => (move B data.field s z).2) t
           ≤
      ENNReal.ofReal (unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) := by
  let h : PhasePoint → ℝ≥0∞ := fun w =>
    if ‖Xpos t - w.1‖ ≤ C3 * p ∧ ‖Xvel t - w.2‖ ≤ C3 * q then
      ENNReal.ofReal ((p ^ 3 * q)⁻¹)
    else 0
  have hh_meas : Measurable h := by
    have hset : MeasurableSet {w : PhasePoint | ‖Xpos t - w.1‖ ≤ C3 * p ∧ ‖Xvel t - w.2‖ ≤ C3 * q} :=
      (measurableSet_le (measurable_const.sub measurable_fst).norm measurable_const).inter
        (measurableSet_le (measurable_const.sub measurable_snd).norm measurable_const)
    exact measurable_const.ite hset measurable_const
  change ∫⁻ z : PhasePoint, h (move B data.field t z)  ≤ _
  rw [(move_mp data t).lintegral_comp hh_meas]
  have hprod : ∫⁻ w : PhasePoint, h w =
      ENNReal.ofReal ((p ^ 3 * q)⁻¹) *
        (volume (Metric.closedBall (Xpos t) (C3 * p)) *
          volume (Metric.closedBall (Xvel t) (C3 * q))) := by
    let S : Set PhasePoint :=
      Metric.closedBall (Xpos t) (C3 * p) ×ˢ Metric.closedBall (Xvel t) (C3 * q)
    have hS_meas : MeasurableSet S := measurableSet_closedBall.prod measurableSet_closedBall
    have heq : h = S.indicator (fun _ => ENNReal.ofReal ((p ^ 3 * q)⁻¹)) := by
      ext w
      by_cases hw : w ∈ S
      · have h1 : ‖Xpos t - w.1‖ ≤ C3 * p := by
          rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hw.1
        have h2 : ‖Xvel t - w.2‖ ≤ C3 * q := by
          rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hw.2
        simp [h, Set.indicator_of_mem hw, h1, h2]
      · have hnot : ¬ (‖Xpos t - w.1‖ ≤ C3 * p ∧ ‖Xvel t - w.2‖ ≤ C3 * q) := by
          intro ⟨h1, h2⟩
          apply hw
          exact ⟨by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h1,
                 by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h2⟩
        simp [h, Set.indicator_of_notMem hw, hnot]
    rw [heq, lintegral_indicator hS_meas, setLIntegral_const,
      Measure.volume_eq_prod, Measure.prod_prod]
  rw [hprod, volume_closedBall_R3 (Xpos t) (by positivity), volume_closedBall_R3 (Xvel t) (by positivity)]
  rw [← ENNReal.ofReal_mul (by have := unitBallVolumeR3_pos; positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq; congr 1
  field_simp [ne_of_gt hp, ne_of_gt hq]

/-- Two-time density bound for `H_t` against any measurable `h : R3 → ℝ≥0∞` evaluated at `Y(t')`. -/
lemma WIntegrand_two_time_le {t t' : ℝ}
    (ht : t ∈ Icc (-B.Tbar) B.T) (ht' : t' ∈ Icc (-B.Tbar) B.T) (hne : t ≠ t')
    {C3 p q : ℝ} (hC3 : 0 < C3) (hp : 0 < p) (hq : 0 < q)
    (Xpos Xvel : ℝ → R3) {h : R3 → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z : PhasePoint,
        WIntegrand C3 p q Xpos Xvel (fun s => (move B data.field s z).1) (fun s => (move B data.field s z).2) t *
          h (move B data.field t' z).1  ≤
      ENNReal.ofReal ((15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 / (q * |t - t'| ^ 3)) *
        ∫⁻ y : R3, h y := by
  let g : R3 × R3 → ℝ≥0∞ := fun xy =>
    (if ‖Xpos t - xy.1‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) * h xy.2
  have hg_meas : Measurable g := by
    have h1 : Measurable (fun xy : R3 × R3 =>
        if ‖Xpos t - xy.1‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) :=
      measurable_const.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
    exact h1.mul (hh.comp measurable_snd)
  have hle : ∫⁻ z : PhasePoint,
      WIntegrand C3 p q Xpos Xvel (fun s => (move B data.field s z).1) (fun s => (move B data.field s z).2) t *
        h (move B data.field t' z).1  ≤
      ∫⁻ z : PhasePoint, g ((move B data.field t z).1, (move B data.field t' z).1)  := by
    refine lintegral_mono fun z => ?_
    dsimp only [g, WIntegrand]
    gcongr
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 h1.1)
    · exact zero_le
    · exact le_rfl
  refine hle.trans ((two_time data ht ht' hne hg_meas).trans ?_)
  have hint_g : ∫⁻ x : R3, ∫⁻ y : R3, g (x, y) =
      ENNReal.ofReal (unitBallVolumeR3 * C3 ^ 3 / q) * ∫⁻ y : R3, h y := by
    have h1 : ∀ x : R3, ∫⁻ y : R3, g (x, y) =
        (if ‖Xpos t - x‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) * ∫⁻ y : R3, h y :=
      fun x => by
        dsimp only [g]
        exact lintegral_const_mul' (if ‖Xpos t - x‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) h
          (by split_ifs <;> simp)
    simp_rw [h1]
    have hball : ∀ x : R3,
        (if ‖Xpos t - x‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) * (∫⁻ y : R3, h y) =
        (Metric.closedBall (Xpos t) (C3 * p)).indicator
          (fun _ => ENNReal.ofReal ((p ^ 3 * q)⁻¹) * ∫⁻ y : R3, h y) x := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (Xpos t) (C3 * p)
      · have : ‖Xpos t - x‖ ≤ C3 * p := by
          rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hx
        simp [Set.indicator_of_mem hx, this]
      · have : ¬ ‖Xpos t - x‖ ≤ C3 * p := by
          intro h1; apply hx; rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h1
        simp [Set.indicator_of_notMem hx, this]
    simp_rw [hball]
    rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const,
      volume_closedBall_R3 (Xpos t) (by positivity), mul_right_comm,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp [ne_of_gt hp, ne_of_gt hq]
  rw [hint_g, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq; congr 2
  have hd_pos : 0 < |t - t'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  field_simp [ne_of_gt hq, ne_of_gt hd_pos]
end
end NewtonI.TwoChords
