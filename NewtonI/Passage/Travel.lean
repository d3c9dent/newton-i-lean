import NewtonI.Passage.Spike

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

namespace Side
variable {P : Arc} (J : Side P)

lemma spike_integral {b : ℝ} (hb : b ∈ Icc 0 J.l) (hd : b ≤ P.m) :
    (∫ x in (0:ℝ)..b, P.excess (J.t x)) ≤ 6*P.m := by
  have hs := P.SS
  have hz : -(1:ℝ) < -1/3 := by norm_num
  have hg : IntervalIntegrable (fun x : ℝ => 4*P.S*x^((-1:ℝ)/3)) volume 0 b :=
    (intervalIntegral.intervalIntegrable_rpow' hz).const_mul _
  apply (intervalIntegral.integral_mono_on_of_le_Ioo hb.1
    (Integrate.on_sub (J.c P.cexcess) le_rfl hb.2 hb.1) hg ?_).trans
  · rw [intervalIntegral.integral_const_mul,integral_rpow (.inl hz),
      show (-1:ℝ)/3+1 = 2/3 by norm_num,Real.zero_rpow (by norm_num : (2:ℝ)/3 ≠ 0),sub_zero]
    have he := Real.rpow_le_rpow hb.1 hd (show (0:ℝ) ≤ 2/3 by norm_num)
    linarith only [mul_le_mul_of_nonneg_left he hs.le,P.balance]
  · intro x hx
    have hx' := Icc_subset_Icc_right hb.2 (Ioo_subset_Icc_self hx)
    have hd' := J.dist x hx'
    have h := P.travel (J.mem x hx') (hx.1.trans_eq hd'.symm)
    rw [hd'] at h
    apply max_le
    · exact le_trans (P.fall_pos (J.mem x hx')).le h
    exact (sub_le_self _ (by norm_num)).trans h

lemma cost : (∫ x in (0:ℝ)..J.l, P.excess (J.t x)) ≤ 6*P.m := by
  apply (Integrate.split (J.c P.cexcess) le_rfl J.nn P.mm.le le_rfl
    (fun _ hb hd => J.spike_integral hb hd) ?_).trans_eq (add_zero _)
  intro hl
  apply (intervalIntegral.integral_mono_on hl (Integrate.on_sub (J.c P.cexcess)
    P.mm.le le_rfl hl) (intervalIntegrable_const (c:=(0:ℝ))) ?_).trans_eq
  · simp
  · intro x hx
    have hx' := Icc_subset_Icc_left P.mm.le hx
    exact max_le le_rfl (sub_nonpos.mpr (P.spike (J.mem x hx') (by rw [J.dist x hx']; exact hx.1)))

end Side

theorem Arc.travel_integral (P : Arc) : (∫ x in P.J₀, P.excess x) ≤ 12*P.m := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le P.orbit.time,
    P.sides _ P.cexcess.integrableOn_Icc]
  linarith only [P.left.cost,P.right.cost]

end
end NewtonI.Passage
