import NewtonI.Slow.Response

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 Interval
open CoulombR3.Section1
namespace NewtonI.Slow
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 1600
set_option synthInstance.maxHeartbeats 90000

variable {N m q p M a b c K B d : ℝ}
variable {J z u t E : ℝ} {X V F : ℝ → ℝ}

/-- A continuous weight for the transfer from a pin with zero initial
position difference. The two corners are clipped at the starting time. -/
def lift (M a c d m p t : ℝ) :=
  1/M + rise a t + m * rise (max a c) t + p * rise (max a d) t

lemma lift_swap (M a c d m p : ℝ) : lift M a c d m p = lift M a d c p m := by
  ext t; unfold lift; ring

lemma lift_cont (M a c d m p : ℝ) : Continuous (lift M a c d m p) := by
  unfold lift rise; fun_prop

variable (hM : 1 ≤ M) (hm : 0 ≤ m) (hp : 0 ≤ p)
include hm hp
lemma lift_inc (M a c d : ℝ) (h : u ≤ t) :
    lift M a c d m p u ≤ lift M a c d m p t :=
  add_le_add (add_le_add (add_le_add le_rfl (rise_le _ h))
    (mul_le_mul_of_nonneg_left (rise_le _ h) hm))
    (mul_le_mul_of_nonneg_left (rise_le _ h) hp)

lemma lift_convex (M a d : ℝ) (h : c ≤ u) (h' : u ≤ t) :
    (t-c)*lift M a c d m p u ≤ (t-u)*lift M a c d m p c + (u-c)*lift M a c d m p t := by
  unfold lift
  linarith only [rise_chord a h h',mul_le_mul_of_nonneg_left (rise_chord (max a c) h h') hm,
    mul_le_mul_of_nonneg_left (rise_chord (max a d) h h') hp]

include hM
lemma lift_pos (a c d u : ℝ) : 0 < lift M a c d m p u :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (by positivity) (rise_nn ..))
    (mul_nonneg hm (rise_nn ..))) (mul_nonneg hp (rise_nn ..))

lemma lift_gap (hr : 0 ≤ q) (he : lift M a c d m p c ≤ m*q)
    (ha : a ≤ c) (ht : u ≤ t) :
    (t-u)*lift M a c d m p u ≤ (q+|u-c|)*lift M a c d m p t := by
  have pos := (lift_pos hM hm hp a c d u).le
  have mon := lift_inc hm hp M a c d ht
  have sc : rise c t * lift M a c d m p c ≤ q*lift M a c d m p t := by
    refine (mul_le_mul_of_nonneg_left he (rise_nn c t)).trans ?_
    rw [show rise c t*(m*q)=q*(m*rise c t) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hr
    unfold lift
    rw [max_eq_right ha]
    linarith only [mul_nonneg hp (rise_nn (max a d) t),rise_nn a t,show 0 ≤ 1/M by positivity]
  rcases le_total u c with h|h
  · have su := mul_le_mul_of_nonneg_left (lift_inc hm hp M a c d h) (rise_nn c t)
    have g := mul_le_mul_of_nonneg_right (rise_ge c t) pos
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [su,g,sc,mul_le_mul_of_nonneg_left mon (sub_nonneg.mpr h)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  have c₁ := mul_le_mul_of_nonneg_right (sub_le_sub_left h t) pos
  have c₂ := mul_le_mul_of_nonneg_right ((sub_le_sub_left h t).trans (rise_ge c t))
    (lift_pos hM hm hp a c d c).le
  linarith only [c₁,c₂,sc,lift_convex hm hp M a d h ht]

end
end NewtonI.Slow
