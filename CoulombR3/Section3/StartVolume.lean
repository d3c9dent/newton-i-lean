import CoulombR3.Section3.StartSpeed
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Start
open Section1 Section2 SimpleGraph Counting
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : ExtendedBackground}


def box (R : ℝ) := FreePin.ball R ×ˢ FreePin.ball R
def nearFee (A R : ℝ) := K A R * (vK*R) * vK
def farFee (A R : ℝ) := K A R * vK * (K A R+1) * (8 * unitBallVolumeR3)
def truncFee (A R : ℝ) :=
  nearFee A R + farFee A R * (2 + (Real.log R+1) / Real.log 2)
lemma fees (hR : 1 ≤ R) (ha : 0 < A) :
    0 ≤ nearFee A R ∧ 0 ≤ farFee A R ∧ 0 ≤ truncFee A R := by
  have hv := vnn
  have v := unitBallVolumeR3_nonneg
  have hl := Real.log_nonneg hR
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold truncFee nearFee farFee K
  constructor
  · positivity
  constructor <;> positivity

lemma box_fubini {f : PhasePoint → ℝ≥0∞} (mf : Measurable f) (R : ℝ) :
    (∫⁻ z in box R, f z) =
      ∫⁻ x in FreePin.ball R, ∫⁻ v in FreePin.ball R, f (x,v) := by
  rw [box,Measure.volume_eq_prod,←Measure.prod_restrict,lintegral_prod _ mf.aemeasurable]

lemma nearby (hR : 1 ≤ R) (ha : 0 < A) (ht : 0 < t)
    {f : PhasePoint → ℝ≥0∞} (hf : ∀ z, f z ≤ ENNReal.ofReal (Y N A z)) :
    (∫⁻ x in FreePin.ball t, ∫⁻ v in FreePin.ball R, f (x,v)) ≤
      ENNReal.ofReal (nearFee A R * t) := by
  have hv := vnn
  have hc : 0 ≤ K A R * (vK*R) := by unfold K; positivity
  refine (lintegral_mono (fun x => (lintegral_mono
    (μ:=volume.restrict (FreePin.ball R)) (fun v => hf (x,v))).trans (full_slice hR ha N x))).trans ?_
  simp_rw [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul _ (by fun_prop),nearFee,mul_assoc (K A R * (vK*R)), ENNReal.ofReal_mul hc]
  exact mul_le_mul_right (inverse_square ht) _

lemma mean_vol (N : ℝ) (hR : 1 ≤ R) (ha : 0 < A) :
    (∫⁻ z in box R, ENNReal.ofReal (Y N A z)) ≤
      ENNReal.ofReal (nearFee A R * R) := by
  rw [box_fubini (y_meas N A).ennreal_ofReal]
  exact nearby (f:=fun z => ENNReal.ofReal (Y N A z)) (t:=R) (N:=N) hR ha (by linarith) (fun _ => le_rfl)

lemma faraway (N : ℝ) (hR : 1 ≤ R) (ha : 0 < A) (ht : 1 ≤ t) :
    (∫⁻ x in FreePin.ann (1/t) R, ∫⁻ v in FreePin.ball R, tail N A t (x,v)) ≤
      ENNReal.ofReal (farFee A R / t * (2 + Real.log (R/(1/t)) / Real.log 2)) := by
  have hv := vnn
  have hp : 0 < t := by linarith
  have hc : 0 ≤ K A R * vK * (K A R + 1) / t := by unfold K; positivity
  have h : 1/t ≤ R := (one_div_le_one_div_of_le one_pos ht).trans (by simpa using hR)
  have hs := FreePin.S_three (by positivity) h
  let c := K A R * vK * (K A R + 1) / t
  calc
    _ ≤ ∫⁻ x in FreePin.ann (1/t) R, ENNReal.ofReal (c * (‖x‖^3)⁻¹) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae (show ∀ᵐ x : R3 ∂volume, x ≠ 0 by simp [ae_iff])] with x ne
      exact tail_slice hR ha hp N ne
    _ = ENNReal.ofReal c * FreePin.S (1/t) R 3 := by
      unfold c
      simp_rw [ENNReal.ofReal_mul hc]
      rw [lintegral_const_mul _ (by fun_prop)]
      rfl
    _ ≤ _ := by
      refine (mul_le_mul_right hs (ENNReal.ofReal c)).trans (le_of_eq ?_)
      rw [←ENNReal.ofReal_mul hc]
      unfold farFee
      congr 1
      ring

end
end CoulombR3.Section3.Start
