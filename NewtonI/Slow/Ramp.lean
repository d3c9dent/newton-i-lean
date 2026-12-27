import NewtonI.Moment.Reflection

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


/-! A two-centre majorant for nonzero initial displacement.
The nearest-centre moment pays for Gronwall. The moment about z is
only used linearly in the terminal slope. -/
variable {z r u t n : ℝ}

def rise (c t : ℝ) := max 0 (t-c)
lemma rise_nn (c t : ℝ) : 0 ≤ rise c t := le_max_left _ _
lemma rise_ge (c t : ℝ) : t-c ≤ rise c t := le_max_right _ _
lemma rise_le {u t : ℝ} (c : ℝ) (h : u ≤ t) : rise c u ≤ rise c t :=
  max_le_max le_rfl (by linarith)
lemma rise_diff (c t u : ℝ) : rise c u ≤ rise c t + |u-t| :=
  max_le (add_nonneg (rise_nn ..) (abs_nonneg _)) (by linarith [rise_ge c t,le_abs_self (u-t)])
lemma rise_chord (k : ℝ) (h : c ≤ u) (h' : u ≤ t) :
    (t-c)*rise k u ≤ (t-u)*rise k c + (u-c)*rise k t := by
  have l := sub_nonneg.mpr h
  have w := sub_nonneg.mpr h'
  rcases le_total u k with e|e
  · rw [show rise k u = 0 from max_eq_left (sub_nonpos.mpr e),mul_zero]
    exact add_nonneg (mul_nonneg w (rise_nn ..)) (mul_nonneg l (rise_nn ..))
  rw [show rise k u = u-k from max_eq_right (sub_nonneg.mpr e),
    show (t-c)*(u-k) = (t-u)*(c-k)+(u-c)*(t-k) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_left (rise_ge ..) w)
    (mul_le_mul_of_nonneg_left (rise_ge ..) l)

def plane (c d m n t : ℝ) := 1 + m * rise c t + n * rise d t
lemma plane_flip (c d m n t : ℝ) : plane c d m n t = plane d c n m t := by unfold plane; ring

variable (hm : 0 ≤ m) (hn : 0 ≤ n)
include hm hn
lemma plane_one (c d t : ℝ) : 1 ≤ plane c d m n t :=
  le_trans (le_add_of_nonneg_right (mul_nonneg hm (rise_nn ..)))
    (le_add_of_nonneg_right (mul_nonneg hn (rise_nn ..)))

lemma plane_mono (c d : ℝ) (h : u ≤ t) : plane c d m n u ≤ plane c d m n t :=
  add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (rise_le c h) hm))
    (mul_le_mul_of_nonneg_left (rise_le d h) hn)

lemma plane_tilt (c d u t : ℝ) :
    plane c d m n u ≤ plane c d m n t + (m+n)*|u-t| := by
  unfold plane
  linarith only [mul_le_mul_of_nonneg_left (rise_diff c t u) hm,
    mul_le_mul_of_nonneg_left (rise_diff d t u) hn]

lemma plane_chord (d : ℝ) (h : c ≤ u) (h' : u ≤ t) :
    (t-c)*plane c d m n u ≤ (t-u)*plane c d m n c + (u-c)*plane c d m n t := by
  unfold plane
  linarith only [mul_le_mul_of_nonneg_left (rise_chord c h h') hm,
    mul_le_mul_of_nonneg_left (rise_chord d h h') hn]

lemma plane_gap (hr : 0 ≤ r) (he : plane c d m n c = m*r) (ht : u ≤ t) :
    (t-u)*plane c d m n u ≤ (r+|u-c|)*plane c d m n t := by
  have pos := zero_le_one.trans (plane_one hm hn c d t)
  have mon := plane_mono hm hn c d ht
  have sc : rise c t * plane c d m n c ≤ r*plane c d m n t := by
    rw [he,show rise c t*(m*r)=r*(m*rise c t) by ring]
    exact mul_le_mul_of_nonneg_left (by unfold plane; linarith [mul_nonneg hn (rise_nn d t)]) hr
  rcases le_total u c with h|h
  · have su := mul_le_mul_of_nonneg_left (plane_mono hm hn c d h) (rise_nn c t)
    have g := mul_le_mul_of_nonneg_right (rise_ge c t) (zero_le_one.trans (plane_one hm hn c d u))
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [su,g,sc,mul_le_mul_of_nonneg_left mon (sub_nonneg.mpr h)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  have c₁ := mul_le_mul_of_nonneg_right (sub_le_sub_left h t) (zero_le_one.trans (plane_one hm hn c d u))
  have c₂ := mul_le_mul_of_nonneg_right ((sub_le_sub_left h t).trans (rise_ge c t))
    (zero_le_one.trans (plane_one hm hn c d c))
  linarith only [c₁,c₂,sc,plane_chord hm hn d h ht]

end
end NewtonI.Slow
