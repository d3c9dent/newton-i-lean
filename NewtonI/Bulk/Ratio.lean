import NewtonI.Bulk.Control

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Bulk
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix Passage CoulombR3.Section2 Occupation Net
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} {q : Settings} {n : ℕ} {t u p d U C D G L h ρ : ℝ}

open Physical.Trial
lemma ratio {b N r w W β : ℝ} (hn : 0 < N) (hl : 0 < L) (hb : 0 < b) (hr : 0 < r)
    (_hw : 0 ≤ w) (hW : 0 ≤ W) (hc : 0 ≤ C)
    (hi : r⁻¹ ≤ b^102 * Real.sqrt (N * L * w))
    (hm : w*W ≤ N^(-(β/2)))
    (hk : 4*C*b^202*L ≤ N^(β/4)) :
    C*b^100 * Real.sqrt (1*L*W/N) ≤ 1/4*r := by
  have he : Real.sqrt (1*L*W/N) * Real.sqrt (N*L*w) = L * Real.sqrt (w*W) := by
    rw [← Real.sqrt_mul (by positivity),show 1*L*W/N*(N*L*w) = L^2*(w*W) by field_simp,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hl.le]
  have hs : Real.sqrt (w*W) ≤ (N^(β/4))⁻¹ := by
    apply (Real.sqrt_le_sqrt hm).trans_eq
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hn.le,← Real.rpow_neg hn.le]
    congr 1; ring
  rw [← div_le_iff₀ hr,div_eq_mul_inv]
  apply le_trans (mul_le_mul_of_nonneg_left hi (show 0 ≤ C*b^100*Real.sqrt (1*L*W/N) by positivity))
  rw [show C*b^100*Real.sqrt (1*L*W/N)*(b^102*Real.sqrt (N*L*w)) =
    C*b^202*(Real.sqrt (1*L*W/N) * Real.sqrt (N*L*w)) by ring,he,← mul_assoc]
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ C*b^202*L)).trans
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith

end
end NewtonI.Bulk
namespace NewtonI.Physical.Trial
noncomputable section
open Pair Weights Particles Prefix Occupation Bulk
open scoped Classical
set_option maxHeartbeats 1100000
variable {A : Cover.Family} (R : Trial A) {G t r : ℝ} {i j : Fin A.n}

lemma small_ratio (a : R.Control G) (h : R.offHeavy i j) (ht : t ∈ R.P.J) :
    R.largeShift j ≤ 1/4 * R.P.r i j t := by
  rw [R.large_eq]
  split
  · rename_i hm
    apply Bulk.ratio R.nn R.log_pos A.bp (R.P.rr h.1 ht) (R.wn i j) (R.Wp j).le
      (mul_nonneg R.gr_pos.le (Nat.cast_nonneg _))
      (R.bulk_inverse a.s a.trace h.1 ht) (R.light_row h hm)
    rw [R.scale]
    exact a.size.inverse
  · rw [mul_zero]
    exact mul_nonneg (by norm_num) (R.P.rr h.1 ht).le

abbrev gap (i j : Fin A.n) (t : ℝ) := ‖R.P.X i t - R.refX j t‖
lemma compare (a : R.Control G) (h : R.offHeavy i j) (ht : t ∈ R.P.J)
    (hr : R.rho t ≤ r) (hg : 10*r ≤ R.gap i j t) :
    R.gap i j t/2 ≤ R.P.r i j t ∧ R.P.r i j t ≤ 2*R.gap i j t := by
  apply cutoff_ratio_of_shift (s:=R.shift j t) (ε:=1/4) (norm_nonneg _) (R.P.rr h.1 ht).le
    hg le_rfl (by norm_num) le_rfl
  · exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  · rw [shift,norm_sub_rev (R.P.X j t)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  · exact (R.displacement a j ht hr).trans (add_le_add le_rfl (R.small_ratio a h ht))

end
end NewtonI.Physical.Trial
