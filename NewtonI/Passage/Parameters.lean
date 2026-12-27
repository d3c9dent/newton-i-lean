import NewtonI.Passage.Depth

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

open Weights

def viable (T H M ρ κ : ℝ) (n : ℕ) :=
  10^8 ≤ T*(n:ℝ)^κ ∧
  (n:ℝ)^(-ρ/3)*budget H M ((n:ℝ)^κ)^2 ≤ T/10^6 ∧
  depthFraction κ n ≤ 1 ∧ shallow κ (incidentC H M) n ≤ 1

theorem eventually_viable {T H M ρ κ : ℝ} (ht : 0 < T)
    (hκ : 0 < κ) (h₁ : 200*κ < ρ/3) (h₂ : 200*κ < 7/30) :
    ∀ᶠ n : ℕ in atTop, viable T H M ρ κ n := by
  have hf := (depthFraction_limit h₂).eventually (gt_mem_nhds zero_lt_one)
  have hs := (shallow_limit hκ h₂ (incidentC H M)).eventually (gt_mem_nhds zero_lt_one)
  have hb := ((tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (10^8/T))
  have h := (((tendsto_rpow_neg_atTop (sub_pos.mpr h₁)).comp tendsto_natCast_atTop_atTop).const_mul
    (4*incidentC H M^2)).eventually (gt_mem_nhds (show 4*incidentC H M^2*0 < T/10^6 by
      rw [mul_zero]; positivity))
  filter_upwards [hf,hs,hb,h,eventually_gt_atTop 1] with n hfn hsn hbn hn hn'
  have hp : 1 < (n:ℝ) := by exact_mod_cast hn'
  have hn₀ : 0 < (n:ℝ) := by positivity
  refine ⟨?_,?_,le_of_lt hfn,le_of_lt hsn⟩
  · rw [mul_comm]
    exact (div_le_iff₀ ht).mp hbn
  · have hq : 1 ≤ ((n:ℝ)^κ)^100 := one_le_pow₀ (Real.one_le_rpow hp.le hκ.le)
    have hsq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+((n:ℝ)^κ)^100)
      (show 1+((n:ℝ)^κ)^100 ≤ 2*((n:ℝ)^κ)^100 by linarith) 2
    have h₃ : (n:ℝ)^(-ρ/3)*(((n:ℝ)^κ)^100)^2 = (n:ℝ)^(-(ρ/3-200*κ)) := by
      rw [← Real.rpow_mul_natCast hn₀.le,← Real.rpow_mul_natCast hn₀.le,← Real.rpow_add hn₀]
      congr 1
      push_cast
      ring
    unfold budget
    rw [mul_pow]
    apply le_trans _ (le_of_lt hn)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq
      (sq_nonneg (incidentC H M))) (Real.rpow_nonneg hn₀.le _)).trans_eq
    change _ = 4*incidentC H M^2 * (n:ℝ)^(-(ρ/3-200*κ))
    rw [← h₃]; ring

theorem boost_size {C : ℝ} :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(0.08:ℝ)*Real.log n * (32*C^2) ≤ n*scale n^2 := by
  have hu := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/3-0.08 by norm_num)).tendsto_div_nhds_zero
  have h := ((hu.comp tendsto_natCast_atTop_atTop).const_mul (32*C^2)).eventually
    (gt_mem_nhds (show 32*C^2*0 < 1 by norm_num))
  filter_upwards [h,eventually_gt_atTop 0] with n hn h₀
  have hp : 0 < (n:ℝ) := by positivity
  have he : (n:ℝ)*scale n^2 = (n:ℝ)^(1/3:ℝ) := by
    rw [scale,← Real.rpow_mul_natCast hp.le,mul_comm,← Real.rpow_add_one hp.ne']
    congr 1; push_cast; ring
  have hi : 32*C^2*(Real.log n/(n:ℝ)^((1:ℝ)/3-0.08)) < 1 := hn
  rw [Real.rpow_sub hp,div_div_eq_mul_div,← mul_div_assoc,div_lt_iff₀ (by positivity)] at hi
  rw [he]
  linarith

end
end NewtonI.Passage
