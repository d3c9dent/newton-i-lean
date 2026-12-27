import NewtonI.Weights.Cube
import NewtonI.Weights.Enhance

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2
open Pair
namespace Pulse
variable (P : Pulse) {t u w c : ℝ} {B D : Set ℝ} {k : ℕ}

abbrev slice (k : ℕ) := blockTrunc P.T P.N P.s k
abbrev mass (k : ℕ) := P.raw.block P.T P.N k
abbrev dual (k : ℕ) := P.mass (k-1) + P.mass k

lemma slice_meas (k : ℕ) : MeasurableSet (P.slice k) := blockTrunc_measurableSet _ _ _ _
lemma slice_sub (k : ℕ) : P.slice k ⊆ P.J := inter_subset_right
lemma mass_nn (k : ℕ) : 0 ≤ P.mass k := P.raw.block_nonneg _ _ _
lemma dual_nn (k : ℕ) : 0 ≤ P.dual k := add_nonneg (P.mass_nn _) (P.mass_nn _)
lemma slice_zero : P.slice 0 = {0} := by
  simp [slice,blockTrunc,blockSet,singleton_inter_of_mem P.zero]
lemma mass_zero : P.mass 0 = 0 := by
  unfold mass Density.block
  rw [show blockTrunc P.T P.N P.s 0 = {0} from P.slice_zero]
  simp

lemma paid (k : ℕ) :
    (if k = 1 then P.start else 0) ≤ P.Z*P.mass k ∧
    P.ℓ⁻¹*(∫ u in P.slice k, P.i u) ≤ P.Z*P.mass k ∧
    (∫ u in P.slice k, P.W u) ≤ P.Z*P.mass k := by
  have h₁ : 0 ≤ (if k = 1 then P.start else 0) := by split; exacts [P.initial.le,le_rfl]
  have h₂ := mul_nonneg (inv_pos.mpr P.length).le
    (setIntegral_nonneg (μ:=volume) (P.slice_meas k) (fun t _ => P.i_nn t))
  have h₃ := setIntegral_nonneg (μ:=volume) (P.slice_meas k) (fun _ ht => P.W_nn ht.2)
  rw [mass,P.raw_block,mul_inv_cancel_left₀ P.ZZ.ne']
  constructor
  · exact (le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right h₃)
  · exact ⟨(le_add_of_nonneg_left h₁).trans (le_add_of_nonneg_right h₃),
      le_add_of_nonneg_left (add_nonneg h₁ h₂)⟩

lemma full_paid :
    P.start ≤ P.Z*P.raw.mass ∧ (∫ u in P.J, P.W u) ≤ P.Z*P.raw.mass := by
  rw [P.raw_mass,mul_div_cancel₀ _ P.ZZ.ne',J,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le P.origin]
  have h₂ := mul_nonneg (inv_pos.mpr P.length).le P.I_nn
  have h₃ := intervalIntegral.integral_nonneg (μ:=volume) P.origin (fun _ h => P.W_nn h)
  exact ⟨(le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right h₃),
    le_add_of_nonneg_left (add_nonneg P.initial.le h₂)⟩

abbrev due (w : ℝ) := Real.sqrt (P.N*(P.Z*w))

lemma initial_inv (h : P.start ≤ P.Z*w) : (P.r 0)⁻¹ ≤ P.due w := by
  have hn := P.nn
  have hr := P.rad 0 P.zero
  have hq := P.QQ
  have hl : P.Q ≤ 1 := P.scale_upper _ P.zero
  apply Real.le_sqrt_of_sq_le
  apply le_trans _ (mul_le_mul_of_nonneg_left h hn.le)
  rw [start,m,inv_pow]
  field_simp
  exact pow_le_one₀ hq.le hl

lemma due_mono (h : c ≤ w) : P.due c ≤ P.due w := Real.sqrt_le_sqrt
  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h P.ZZ.le) P.nn.le)

lemma W_mono (hs : B ⊆ D) (hd : D ⊆ P.J) (hm : MeasurableSet D) :
    (∫ u in B, P.W u) ≤ ∫ u in D, P.W u := by
  apply setIntegral_mono_set (P.interval hd P.cW) _ (Eventually.of_forall fun _ h => hs h)
  filter_upwards [ae_restrict_mem hm] with x hx
  exact P.W_nn (hd hx)

lemma impulse_paid (hc : 0 ≤ c) (hd : ∀ j, P.distBound (dyad j) c (P.J ∩ P.shell j))
    (hB : MeasurableSet B) (hs : B ⊆ P.J) (he : (∫ u in B, P.W u) ≤ P.Z*w) :
    P.N*(∫ u in B, P.i u) ≤ Real.sqrt (64*c)*P.due w := by
  have hn := P.nn
  have hz := P.ZZ
  have hh := (P.square hc hd hB hs).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity)) hn.le)
  rw [due,← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq
  field_simp

end Pulse

end
end NewtonI.Weights
