import NewtonI.Single.Lift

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

def tilt (B c d : ℝ) := if d < c then (1+B)*B else B
def tilted (M B a c d : ℝ) := lift M a c d (tilt B c d) (tilt B d c)
lemma tilted_swap (M B a c d : ℝ) : tilted M B a c d = tilted M B a d c := lift_swap ..

variable (hM : 1 ≤ M) (hB : 1 ≤ B)
include hB
lemma tilt_nn (c d : ℝ) : 0 ≤ tilt B c d := by unfold tilt;split <;> positivity
lemma tilt_cap (c d : ℝ) : tilt B c d ≤ (1+B)*B := by
  unfold tilt; split
  · exact le_rfl
  exact le_mul_of_one_le_left (by positivity) (by linarith)
include hM

lemma tilted_pos (a c d t : ℝ) : 0 < tilted M B a c d t :=
  lift_pos hM (tilt_nn hB ..) (tilt_nn hB ..) .. 

lemma corner_bound (a c d : ℝ) :
    tilted M B a c d (max a c) ≤ tilt B c d * rad M B a c := by
  have u : rise a (max a c) ≤ |c-a| :=
    max_le (abs_nonneg _) (sub_le_iff_le_add.mpr (max_le
      (le_add_of_nonneg_left (abs_nonneg _)) (by linarith [le_abs_self (c-a)])))
  have v : 1/M + rise a (max a c) ≤ B * rad M B a c := by
    unfold rad; rw [mul_add,mul_div_cancel₀ _ (by positivity : B ≠ 0)]
    exact add_le_add (le_mul_of_one_le_left (by positivity) hB) u
  unfold tilted lift
  rw [show rise (max a c) (max a c) = 0 by simp [rise],mul_zero,add_zero]
  by_cases e : d < c
  · rw [tilt,ite_eq_right (not_lt.mpr e.le),tilt,ite_eq_left e,mul_assoc,add_mul,one_mul]
    exact add_le_add v (mul_le_mul_of_nonneg_left ((show rise (max a d) (max a c) ≤
      rise a (max a c) from max_le_max le_rfl (sub_le_sub_left (le_max_left _ _) _)).trans
        (u.trans (rad_dist hM hB a c))) (by positivity))
  rw [show rise (max a d) (max a c) = 0 from max_eq_left (sub_nonpos.mpr
    (max_le_max le_rfl (le_of_not_gt e))),mul_zero,add_zero,tilt,ite_eq_right e]
  exact v

lemma tilted_gap_one (a c d : ℝ) (ha : a ≤ u) (ht : u ≤ t) :
    (t-u)*tilted M B a c d u ≤ (rad M B a u + 2*|u-c|)*tilted M B a c d t := by
  have eq : lift M a (max a c) d (tilt B c d) (tilt B d c) = tilted M B a c d := by
    ext z; simp [lift,tilted]
  have x := corner_bound hM hB a c d
  rw [←eq] at x
  have g := lift_gap hM (tilt_nn hB c d) (tilt_nn hB d c) (rad_pos hM hB a c).le x
    (le_max_left a c) ht
  rw [eq] at g
  refine g.trans (mul_le_mul_of_nonneg_right (le_trans ?_ (rad_shift hM hB a c u))
    (tilted_pos hM hB ..).le)
  apply add_le_add le_rfl
  rcases le_total a c with b|b
  · rw [max_eq_right b]
  rw [max_eq_left b,abs_of_nonneg (sub_nonneg.mpr ha),
    abs_of_nonneg (sub_nonneg.mpr (b.trans ha))]
  linarith

lemma tilted_gap (a c d : ℝ) (ha : a ≤ u) (ht : u ≤ t) :
    (t-u)*tilted M B a c d u ≤ toll M B a c d u * tilted M B a c d t := by
  unfold toll
  rcases le_total |u-c| |u-d| with b|b
  · rw [min_eq_left b]
    exact tilted_gap_one hM hB a c d ha ht
  rw [min_eq_right b,tilted_swap]
  exact tilted_gap_one hM hB a d c ha ht

end
end NewtonI.Slow


