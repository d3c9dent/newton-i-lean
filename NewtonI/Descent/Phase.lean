import NewtonI.Descent.Shell

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Descent
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Pair

def phaseFee (M : ℝ) := ballC^2 * 16^3 * 8 * (M+1) * M^2

lemma window_volume (hm : 0 ≤ m) (hp : 0 < p) (hM : 0 ≤ M) (hq : 0 ≤ q)
    (hb : q ≤ fall m p) :
    volume (window m p q M) ≤ ENNReal.ofReal (phaseFee M * p^3 * q^2 * fall m p) := by
  let V := ballC * (2 * (2*(M+1)*fall m p) * (2*(M*q)^2))
  have hf : 0 ≤ fall m p := Real.sqrt_nonneg _
  have hc := ballC_pos
  have hv : 0 ≤ V := by unfold V; positivity
  let R := closedBall (0:R3) (16*p)
  rw [Measure.volume_eq_prod,Measure.prod_apply (window_meas _ _ _ _)]
  apply (lintegral_mono (g:=R.indicator fun _ => ENNReal.ofReal V) ?_).trans
  · rw [lintegral_indicator measurableSet_closedBall,setLIntegral_const,
      ColdMeanField.volume_closedBall_R3 _ (by positivity),← ENNReal.ofReal_mul hv]
    exact le_of_eq (congrArg ENNReal.ofReal (by unfold V phaseFee ballC; ring))
  intro y
  by_cases r : p ≤ ‖y‖ ∧ ‖y‖ ≤ 16*p
  · have hy : y ∈ R := by simpa [R,mem_closedBall,dist_zero_right] using r.2
    rw [indicator_of_mem hy]
    exact (measure_mono (show Prod.mk y ⁻¹' window m p q M ⊆
      shell (4*m*‖y‖⁻¹) (2*(M*q)^2) from fun _ h => h.2.2)).trans
      (shell_volume (by positivity) (by positivity) (shell_speed hm hp r.1 hM hq hb))
  have he : Prod.mk y ⁻¹' window m p q M = ∅ :=
    eq_empty_of_forall_notMem (fun _ h => r ⟨h.1,h.2.1⟩)
  change volume (Prod.mk y ⁻¹' window m p q M) ≤ _
  rw [he,measure_empty]
  exact bot_le

def box (K : ℝ) : Set PhasePoint := closedBall (0:R3) K ×ˢ closedBall (0:R3) K

lemma box_meas (K : ℝ) : MeasurableSet (box K) :=
  measurableSet_closedBall.prod measurableSet_closedBall

lemma box_volume (hk : 0 ≤ K) :
    volume (box K) = ENNReal.ofReal ((ballC*K^3)^2) := by
  rw [box,Measure.volume_eq_prod,Measure.prod_prod,ColdMeanField.volume_closedBall_R3 _ hk,
    ← ENNReal.ofReal_mul (by positivity),sq]
  rfl

def unpack (z : PhasePoint × PhasePoint) : PhasePoint × PhasePoint :=
  (z.1-z.2, z.2 + (1/2:ℝ) • (z.1-z.2))

lemma unpack_volume (S T : Set PhasePoint) (hs : MeasurableSet S) (ht : MeasurableSet T) :
    volume (unpack ⁻¹' (S ×ˢ T)) = volume S * volume T := by
  letI : (volume : Measure PhasePoint).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  let Z := {z : PhasePoint × PhasePoint | z.1 ∈ S ∧ z.2 + (1/2:ℝ) • z.1 ∈ T}
  have mz : MeasurableSet Z := (measurable_fst hs).inter
    ((measurable_snd.add ((measurable_const (a:=(1/2:ℝ))).smul measurable_fst)) ht)
  change (volume.prod volume) ((fun z : PhasePoint × PhasePoint => (z.1-z.2,z.2)) ⁻¹' Z) = _
  have mp : MeasurePreserving (fun z : PhasePoint × PhasePoint => (z.1-z.2,z.2))
      (volume.prod volume) (volume.prod volume) := measurePreserving_sub_prod _ _
  rw [mp.measure_preimage mz.nullMeasurableSet,Measure.prod_apply mz]
  have eq (w : PhasePoint) : volume (Prod.mk w ⁻¹' Z) = S.indicator (fun _ => volume T) w := by
    by_cases h : w ∈ S
    · rw [indicator_of_mem h]
      have ew : Prod.mk w ⁻¹' Z = (fun v => v + (1/2:ℝ) • w) ⁻¹' T := by
        ext v
        simp [Z,h]
      rw [ew]
      exact (measurePreserving_add_right volume _).measure_preimage ht.nullMeasurableSet
    · have ew : Prod.mk w ⁻¹' Z = ∅ := eq_empty_of_forall_notMem (fun _ z => h z.1)
      rw [ew,measure_empty,indicator_of_notMem h]
  simp_rw [eq]
  rw [lintegral_indicator hs,setLIntegral_const,mul_comm]

def target (m p q M K : ℝ) := unpack ⁻¹' (window m p q M ×ˢ box K)

lemma target_meas (m p q M K : ℝ) : MeasurableSet (target m p q M K) :=
  (show Continuous unpack by unfold unpack; fun_prop).measurable
    ((window_meas ..).prod (box_meas K))

def pairFee (M K : ℝ) := phaseFee M * (ballC*K^3)^2

theorem target_volume (hm : 0 ≤ m) (hp : 0 < p) (hM : 0 ≤ M) (hq : 0 ≤ q)
    (hb : q ≤ fall m p) (hk : 0 ≤ K) :
    volume (target m p q M K) ≤ ENNReal.ofReal (pairFee M K * p^3 * q^2 * fall m p) := by
  rw [target,unpack_volume _ _ (window_meas ..) (box_meas _),box_volume hk]
  apply (mul_le_mul_left (window_volume hm hp hM hq hb) _).trans
  rw [← ENNReal.ofReal_mul' (sq_nonneg _)]
  exact le_of_eq (congrArg ENNReal.ofReal (by unfold pairFee; ring))

end
end NewtonI.Descent


