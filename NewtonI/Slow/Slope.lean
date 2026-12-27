import NewtonI.Slow.Ramp

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Slow
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}


variable {z u t : ℝ}
def rad (M B z t : ℝ) := 1 / M + |t-z| / B
def slope (M B z c d : ℝ) := (1 + rise d c / rad M B z d) / rad M B z c
def gain (M B z c d : ℝ) := plane c d (slope M B z c d) (slope M B z d c)
def toll (M B z c d t : ℝ) := rad M B z t + 2*min |t-c| |t-d|
def ceiling (M B : ℝ) := (3+4*B)*M
lemma gain_flip (M B z c d : ℝ) : gain M B z c d = gain M B z d c :=
  funext fun _ => plane_flip ..
lemma gain_cont (M B z c d : ℝ) : Continuous (gain M B z c d) := by
  unfold gain plane rise
  fun_prop
lemma toll_cont (M B z c d : ℝ) : Continuous (toll M B z c d) := by
  unfold toll rad
  fun_prop

variable (hM : 1 ≤ M) (hB : 1 ≤ B)
include hM hB

lemma rad_pos (z t : ℝ) : 0 < rad M B z t := by unfold rad; positivity
lemma rad_mul (z c : ℝ) : 1 ≤ M * rad M B z c := by
  have h : 0 < M := by linarith
  unfold rad
  rw [mul_add,mul_one_div_cancel h.ne']
  exact le_add_of_nonneg_right (by positivity)
lemma rad_dist (z c : ℝ) : |c-z| ≤ B * rad M B z c := by
  have h : 0 < B := by linarith
  unfold rad
  rw [mul_add,mul_div_cancel₀ _ h.ne']
  exact le_add_of_nonneg_left (by positivity)
lemma rad_shift (z c u : ℝ) : rad M B z c + |u-c| ≤ rad M B z u + 2*|u-c| := by
  unfold rad
  have h := div_le_div_of_nonneg_right (abs_sub_le c u z) (by linarith : 0 ≤ B)
  rw [abs_sub_comm c u,add_div] at h
  linarith only [h, div_le_self (abs_nonneg (u-c)) hB]

lemma slope_nn (z c d : ℝ) : 0 ≤ slope M B z c d :=
  div_nonneg (add_nonneg zero_le_one
    (div_nonneg (rise_nn ..) (rad_pos hM hB z d).le)) (rad_pos hM hB z c).le

lemma slope_le (z c d : ℝ) : slope M B z c d ≤ (1+2*B)*M := by
  have hc := rad_pos hM hB z c
  have hd := rad_pos hM hB z d
  have er : rise d c ≤ B*rad M B z c + B*rad M B z d := by
    apply max_le (by positivity)
    linarith [le_abs_self (c-z),neg_le_abs (d-z),rad_dist hM hB z c,rad_dist hM hB z d]
  unfold slope
  rw [div_le_iff₀ hc,← le_sub_iff_add_le',div_le_iff₀ hd]
  linarith only [er,mul_le_mul_of_nonneg_right (rad_mul hM hB z c) hd.le,
    mul_le_mul_of_nonneg_right (rad_mul hM hB z c) (by positivity : 0 ≤ B*rad M B z d),
    mul_le_mul_of_nonneg_right (rad_mul hM hB z d) (by positivity : 0 ≤ B*rad M B z c)]

lemma peak (z c d : ℝ) :
    gain M B z c d c = slope M B z c d * rad M B z c := by
  have h := rad_pos hM hB z c
  have g := rad_pos hM hB z d
  unfold gain plane slope
  rw [div_mul_cancel₀ _ h.ne',show rise c c = 0 by simp [rise],mul_zero,add_zero]
  rcases le_total c d with e|e
  · simp [show rise d c = 0 from max_eq_left (sub_nonpos.mpr e)]
  rw [show rise c d = 0 from max_eq_left (sub_nonpos.mpr e)]
  simp [div_eq_inv_mul]

lemma total_slope (z c d : ℝ) :
    1+slope M B z c d+slope M B z d c ≤ ceiling M B := by
  unfold ceiling
  linarith only [hM,slope_le hM hB z c d,slope_le hM hB z d c]

lemma gain_one (z c d t : ℝ) : 1 ≤ gain M B z c d t :=
  plane_one (slope_nn hM hB ..) (slope_nn hM hB ..) c d t
lemma gain_gap_one (z c d : ℝ) (ht : u ≤ t) :
    (t-u)*gain M B z c d u ≤ (rad M B z u + 2*|u-c|)*gain M B z c d t :=
  (plane_gap (slope_nn hM hB ..) (slope_nn hM hB ..) (rad_pos hM hB z c).le
    (peak hM hB z c d) ht).trans (mul_le_mul_of_nonneg_right (rad_shift hM hB z c u)
      (zero_le_one.trans (gain_one hM hB z c d t)))
lemma gain_gap (z c d : ℝ) (ht : u ≤ t) :
    (t-u)*gain M B z c d u ≤ toll M B z c d u*gain M B z c d t := by
  unfold toll
  rcases le_total |u-c| |u-d| with h|h
  · rw [min_eq_left h]
    exact gain_gap_one hM hB z c d ht
  rw [min_eq_right h,gain_flip]
  exact gain_gap_one hM hB z d c ht


lemma toll_nn (z c d t : ℝ) : 0 ≤ toll M B z c d t :=
  add_nonneg (rad_pos hM hB z t).le (by positivity)
lemma ceiling_one : 1 ≤ ceiling M B := by unfold ceiling; nlinarith

lemma gain_cap_one (z c d u : ℝ) :
    gain M B z c d u ≤ ceiling M B*(rad M B z u + 2*|u-c|) := by
  have h := plane_tilt (slope_nn hM hB z c d) (slope_nn hM hB z d c) c d u c
  change gain M B z c d u ≤ gain M B z c d c + _ at h
  rw [peak hM hB z c d] at h
  refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (rad_shift hM hB z c u)
    (zero_le_one.trans (ceiling_one hM hB))))
  rw [mul_add]
  have v := total_slope hM hB z c d
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [slope_nn hM hB z d c])
    (rad_pos hM hB z c).le) (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

lemma gain_cap (z c d u : ℝ) : gain M B z c d u ≤ ceiling M B*toll M B z c d u := by
  unfold toll
  rcases le_total |u-c| |u-d| with h|h
  · rw [min_eq_left h]
    exact gain_cap_one hM hB z c d u
  rw [min_eq_right h,gain_flip]
  exact gain_cap_one hM hB z d c u
end
end NewtonI.Slow

