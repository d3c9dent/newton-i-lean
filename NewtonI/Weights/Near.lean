import NewtonI.Weights.Cost

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2

open Pair
namespace Pulse
variable (P : Pulse) {t : ℝ}

variable {B : Set ℝ} {d τ : ℝ}

lemma radius_eq (ht : t ∈ P.J) : P.i t = P.r t * P.D t := by
  have h := P.rad _ ht
  unfold i D
  field_simp

lemma near_term (ht : t ∈ P.J) (hd : 0 < d) : P.i t ≤ d*P.D t+P.m/d^2 := by
  have hm := P.mm
  rcases le_total (P.r t) d with h|h
  · rw [P.radius_eq ht]
    exact (mul_le_mul_of_nonneg_right h (P.D_nn ht)).trans
      (le_add_of_nonneg_right (by positivity))
  · apply le_add_of_nonneg_left (mul_nonneg hd.le (P.D_nn ht)) |>.trans'
    rw [i,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hm.le (by positivity) (pow_le_pow_left₀ hd.le h 2)

lemma zero_charge (hB : MeasurableSet B) (hs : B ⊆ P.J)
    (hz : (∫ t in B, P.D t) = 0) : (∫ t in B, P.i t) ≤ 0 := by
  obtain ⟨a,ha,hh⟩ := isCompact_Icc.exists_isMaxOn ⟨0,P.zero⟩ P.cr
  have h := setIntegral_mono_on (P.interval hs P.ci)
    ((P.interval hs P.cD).const_mul (P.r a)) hB (fun t ht =>
      (P.radius_eq (hs ht)).le.trans (mul_le_mul_of_nonneg_right (hh (hs ht)) (P.D_nn (hs ht))))
  rwa [integral_const_mul (P.r a) P.D,hz,mul_zero] at h

lemma near (hB : MeasurableSet B) (hs : B ⊆ P.J) (hd : 0 < d) {b : ℝ} (hb : 0 < b) :
    (∫ t in B ∩ Icc (τ-d) (τ+d), P.i t) ≤
      b*(∫ t in B, P.D t)+2*d*(P.m/b^2) := by
  let E := B ∩ Icc (τ-d) (τ+d)
  have he : E ⊆ P.J := inter_subset_left.trans hs
  have hv : volume.real E ≤ 2*d := by
    have h : volume.real E ≤ volume.real (Icc (τ-d) (τ+d)) := measureReal_mono inter_subset_right
    rw [Real.volume_real_Icc] at h
    exact h.trans (max_le (by linarith) (by positivity))
  have hi : IntegrableOn (fun _ => P.m/b^2) E :=
    integrableOn_const ((measure_mono he).trans_lt measure_Icc_lt_top).ne
  have hf := (P.interval he P.cD).const_mul b
  have h := setIntegral_mono_on (P.interval he P.ci) (hf.add hi) (hB.inter measurableSet_Icc)
    (fun _ ht => P.near_term (he ht) hb)
  have hD : (∫ t in E, P.D t) ≤ ∫ t in B, P.D t :=
    setIntegral_mono_set (P.interval hs P.cD)
      ((ae_restrict_mem hB).mono fun _ ht => P.D_nn (hs ht))
      (Eventually.of_forall fun _ hx => hx.1)
  apply h.trans
  simp only [Pi.add_apply]
  rw [integral_add hf hi,integral_const_mul,setIntegral_const,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hD hb.le)
    (mul_le_mul_of_nonneg_right hv (div_nonneg P.mm.le (sq_nonneg _)))

end Pulse

end
end NewtonI.Weights
