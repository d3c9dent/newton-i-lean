import NewtonI.Background
import ColdMeanField.Section2.NewtonShell
import CoulombR3.Section2.FieldMajorant

/-!
# Explicit field constants, first part of l:window

Split the gravitational kernel algebraically at radius one. The exterior
extension is globally 2-Lipschitz. The residual is supported in the unit
ball with L¹ norm at most 4π. This avoids a boundary term in the estimate
of the spatial derivative. The split is only used in field estimates.
-/

open MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace
open CoulombR3.Section1 CoulombR3.Section2.Background
namespace NewtonI.VP
noncomputable section
set_option maxHeartbeats 800000

def coeff (r : ℝ) := (max 1 r ^ 3)⁻¹
def outer (x : R3) := -(coeff ‖x‖ • x)
def residual (x : R3) := gravity x - outer x

lemma coeff_pos (r : ℝ) : 0 < coeff r := by unfold coeff; positivity
lemma coeff_le (r : ℝ) : coeff r ≤ 1 := by
  unfold coeff
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_left ..))

lemma coeff_small {r : ℝ} (h : r ≤ 1) : coeff r = 1 := by simp [coeff,max_eq_left h]
lemma radial_large {r : ℝ} (h : 1 ≤ r) : coeff r * r = r⁻¹^2 := by
  have : 0 < r := zero_lt_one.trans_le h
  rw [coeff,max_eq_right h]
  field_simp

lemma radial_far {r s : ℝ} (hs : 1 ≤ s) (hr : s ≤ r) :
    |coeff r * r - coeff s * s| ≤ 2 * (r - s) := by
  rw [radial_large hs,radial_large (hs.trans hr)]
  have hp := zero_lt_one.trans_le hs
  have hq := hp.trans_le hr
  have i := inv_anti₀ hp hr
  have h1 := inv_le_one_of_one_le₀ hs
  have h2 := inv_le_one_of_one_le₀ (hs.trans hr)
  have hi : s⁻¹ - r⁻¹ ≤ r-s := by
    calc
      _ = (r-s) * (s⁻¹*r⁻¹) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (sub_nonneg.mpr hr)
        ((mul_le_of_le_one_left (by positivity) h1).trans h2)
  rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ (by positivity) i 2))]
  calc
    _ = (s⁻¹+r⁻¹) * (s⁻¹-r⁻¹) := by ring
    _ ≤ 2 * (r-s) := mul_le_mul (by linarith) hi (sub_nonneg.mpr i) (by norm_num)

lemma radial_le {r s : ℝ} (h : s ≤ r) :
    |coeff r * r - coeff s * s| ≤ 2 * (r-s) := by
  by_cases hr : r ≤ 1
  · rw [coeff_small hr,coeff_small (h.trans hr),one_mul,one_mul,abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  by_cases hs : 1 ≤ s
  · exact radial_far hs h
  have k := radial_far (r:=r) (s:=1) le_rfl (le_of_not_ge hr)
  have h' := le_of_not_ge hs
  refine (abs_sub_le _ (coeff 1 * 1) _).trans ?_
  rw [coeff_small (le_refl (1:ℝ)),coeff_small h',one_mul,one_mul,
    abs_of_nonneg (sub_nonneg.mpr h')]
  rw [coeff_small (le_refl (1:ℝ)),one_mul] at k
  linarith

lemma outer_lip (x y : R3) : ‖outer x - outer y‖ ≤ 2 * ‖x - y‖ := by
  let a := coeff ‖x‖
  let b := coeff ‖y‖
  have ha : 0 < a := coeff_pos _
  have hb : 0 < b := coeff_pos _
  have hab : a * b ≤ 1 := (mul_le_of_le_one_left hb.le (coeff_le _)).trans (coeff_le _)
  have h : |a * ‖x‖ - b * ‖y‖| ≤ 2 * |‖x‖ - ‖y‖| := by
    rcases le_total ‖y‖ ‖x‖ with e | e
    · rw [abs_of_nonneg (sub_nonneg.mpr e)]
      exact radial_le e
    rw [abs_sub_comm, abs_sub_comm ‖x‖, abs_of_nonneg (sub_nonneg.mpr e)]
    exact radial_le e
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,sq_abs] at hsq
  have hxy : ⟪x,y⟫ ≤ ‖x‖ * ‖y‖ := (le_abs_self _).trans (abs_real_inner_le_norm x y)
  have hk := mul_nonneg (show 0 ≤ 4 - a*b by linarith) (sub_nonneg.mpr hxy)
  change ‖-(a • x) - -(b • y)‖ ≤ _
  rw [neg_sub_neg, norm_sub_rev]
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq_real, norm_smul,norm_smul,Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le,real_inner_smul_left,real_inner_smul_right,mul_pow (2:ℝ),
      norm_sub_sq_real]
  nlinarith only [hsq,hk]

theorem outer_bound (x : R3) : ‖outer x‖ ≤ 1 := by
  rw [outer,norm_neg,norm_smul,Real.norm_of_nonneg (coeff_pos _).le]
  rcases le_total ‖x‖ 1 with h | h
  · rwa [coeff_small h,one_mul]
  rw [radial_large h]
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h)

theorem residual_bound (x : R3) :
    ‖residual x‖ ≤ (ball (0:R3) 1).indicator (fun u => ‖coulombK u‖) x := by
  by_cases h : ‖x‖ < 1
  · rw [indicator_of_mem (mem_ball_zero_iff.mpr h)]
    by_cases e : x = 0
    · simp [e,residual,outer]
    have hx := norm_pos_iff.mpr e
    have hq : 1 ≤ (‖x‖ ^ 3)⁻¹ := one_le_inv₀ (by positivity) |>.mpr
      (pow_le_one₀ hx.le h.le)
    rw [residual,gravity,outer,coeff_small h.le,coulombK,neg_sub_neg,norm_sub_rev,
      ← sub_smul,norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hq),
      Real.norm_of_nonneg (by positivity : 0 ≤ (‖x‖ ^ 3)⁻¹)]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (norm_nonneg _)
  rw [indicator_of_notMem (fun he => h (mem_ball_zero_iff.mp he))]
  simp [residual,gravity,outer,coulombK,coeff,max_eq_right (le_of_not_gt h)]

lemma nearK_nonneg (R : ℝ) (z : PhasePoint) : 0 ≤ nearK R z :=
  mul_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) _)
    (indicator_nonneg (fun _ _ => zero_le_one) _)

lemma residual_major (R : ℝ) (z : PhasePoint) {c b : ℝ} (hb : 0 ≤ b)
    (hc : ‖c‖ ≤ b) (hs : c ≠ 0 → ‖z.2‖ ≤ R) :
    ‖c • residual z.1‖ ≤ b * nearK R z := by
  by_cases e : c = 0
  · simpa [e] using mul_nonneg hb (nearK_nonneg R z)
  rw [norm_smul,nearK,indicator_of_mem (mem_closedBall_zero_iff.mpr (hs e)),mul_one]
  exact mul_le_mul hc (residual_bound _) (norm_nonneg _) hb

lemma integral_kernel_unit :
    ∫ x in ball (0:R3) 1, ‖coulombK x‖ = 4 * Real.pi := by
  simp_rw [norm_coulombK]
  rw [ColdMeanField.setIntegral_ball_fun_norm zero_le_one (fun r => (r^2)⁻¹)]
  have h : (∫ t in (0:ℝ)..1, t ^ 2 * (t ^ 2)⁻¹) = ∫ _t in (0:ℝ)..1, (1:ℝ) := by
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_congr_fun measurableSet_Ioc
    exact fun t ht => mul_inv_cancel₀ (pow_ne_zero 2 ht.1.ne')
  rw [h,intervalIntegral.integral_const]
  simp

lemma integral_nearK {R : ℝ} (hR : 0 ≤ R) :
    ∫ z, nearK R z = 4 * Real.pi * (4 / 3 * Real.pi * R ^ 3) := by
  unfold nearK
  rw [show (volume : Measure PhasePoint) =
        (volume : Measure R3).prod (volume : Measure R3) from rfl,
      integral_prod_mul,integral_indicator measurableSet_ball,
      integral_indicator measurableSet_closedBall,integral_kernel_unit,setIntegral_const,
      Measure.real, ColdMeanField.volume_closedBall_R3 _ hR, ENNReal.toReal_ofReal (by positivity)]
  simp

end
end NewtonI.VP
