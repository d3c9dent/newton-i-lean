import NewtonI.Secant.Anchor
import NewtonI.Weights.Tracked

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

variable {b : ℝ}

/-- Outside the time support the expression is clamped. -/
def out (b : ℝ) := {t | b < P.r (P.clip t)*P.q (P.clip t)}
lemma out_meas (b : ℝ) : MeasurableSet (P.out b) :=
  measurableSet_lt measurable_const ((P.cr.mul P.cq).comp_continuous
    (show Continuous P.clip by unfold clip; fun_prop) P.clip_mem).measurable

lemma out_bound (ht : t ∈ P.J) (he : t ∈ P.out b) : b < P.r t*P.q t := by
  change b < P.r (P.clip t)*P.q (P.clip t) at he
  rwa [P.clip_eq ht] at he

lemma count_bins : (bins P.N:ℝ) ≤ 4*P.L := by
  have hi := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (by linarith [P.sample] : 1 ≤ P.N))
  have ha := P.LL
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : Real.logb 2 P.N ≤ 2*P.L := by
    rw [Real.logb,div_le_iff₀ hl]
    change P.L ≤ _
    linarith only [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (zero_le_one.trans ha.le),ha]
  rw [bins,Nat.cast_add,Nat.cast_one]
  linarith

lemma out_shell (hc : 0 ≤ c) (hb : 0 < b) (j : ℕ)
    (hd : P.distBound (dyad j) c (P.J ∩ P.shell j))
    (hm : MeasurableSet B) (hs : B ⊆ P.J) (hg : B ⊆ P.out b) :
    (∫ t in B ∩ P.shell j, P.W t) ≤ 32*c*P.L^2*P.m/b^2 := by
  have hj := dyad_pos j
  have hl (t) (ht : t ∈ B ∩ P.shell j) : b/dyad j ≤ P.r t :=
    (div_le_iff₀ hj).mpr ((P.out_bound (hs ht.1) (hg ht.1)).le.trans
      (mul_le_mul_of_nonneg_left ((P.scale_in_shell (hs ht.1)).mp ht.2).2 (P.rad _ (hs ht.1)).le))
  have h := hm.inter (P.meas_shell j)
  have hsub : B ∩ P.shell j ⊆ P.J := inter_subset_left.trans hs
  have he := P.ordered (ν:=3) (by decide) h hsub hc hj (div_pos hb hj) hl
    (P.restrict_dist hd (inter_subset_inter_left _ hs))
  have h₁ : (∫ t in B ∩ P.shell j, P.W t) ≤
      ∫ t in B ∩ P.shell j, 8*P.L^2/dyad j*P.D t := by
    apply setIntegral_mono_on (P.interval hsub P.cW) ((P.interval hsub P.cD).const_mul _) h
    intro t ht
    apply (P.W_upper (hsub ht)).trans
    apply mul_le_mul_of_nonneg_right _ (P.D_nn (hsub ht))
    rw [div_le_div_iff₀ (P.qq (hsub ht)) hj]
    linarith only [mul_le_mul_of_nonneg_left ((P.scale_in_shell (hsub ht)).mp ht.2).1.le
      (sq_nonneg P.L)]
  rw [integral_const_mul,integral_const_mul P.m] at h₁
  have hp := P.mm
  apply h₁.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hp.le)
    (by positivity : 0 ≤ 8*P.L^2/dyad j)).trans_eq
  norm_num
  field_simp
  ring

lemma out_W (hc : 0 ≤ c) (hb : 0 < b) (hd : ∀ j, P.distBound (dyad j) c (P.J ∩ P.shell j))
    (hm : MeasurableSet B) (hs : B ⊆ P.J) (hg : B ⊆ P.out b) :
    (∫ t in B, P.W t) ≤ 128*c*P.L^3*P.m/b^2 := by
  rw [P.partition B hm (P.interval hs P.cW)]
  apply (Finset.sum_le_sum (s:=Finset.range (bins P.N)) fun j _ =>
    P.out_shell hc hb j (hd j) hm hs hg).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hp := P.mm
  apply (mul_le_mul_of_nonneg_right P.count_bins
    (by positivity : 0 ≤ 32*c*P.L^2*P.m/b^2)).trans_eq
  ring

end Pulse

end
end NewtonI.Weights
