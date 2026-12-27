import NewtonI.Weights.Cost

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2

open Pair
namespace Pulse
variable (P : Pulse) {t : ℝ}

lemma dyad_step {i j : ℕ} (h : i < j) : dyad j ≤ dyad i/2 := by
  unfold dyad LocalEdge.dyadicScale
  rw [div_eq_mul_inv,← mul_inv,← pow_succ]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

lemma disjoint_shells {i j : ℕ} (h : i ≠ j) : Disjoint (P.shell i) (P.shell j) := by
  apply disjoint_left.mpr
  intro t hi hj
  rcases h.lt_or_gt with hl|hg
  · exact (not_lt_of_ge (hj.2.trans (dyad_step hl))) hi.1
  · exact (not_lt_of_ge (hi.2.trans (dyad_step hg))) hj.1

lemma partition (B : Set ℝ) (hB : MeasurableSet B) {f : ℝ → ℝ} (h : IntegrableOn f B) :
    (∫ t in B, f t) = ∑ j ∈ Finset.range (bins P.N), ∫ t in B ∩ P.shell j, f t := by
  have he : B = ⋃ j ∈ Finset.range (bins P.N), B ∩ P.shell j := by
    rw [← inter_iUnion₂,P.cover,inter_univ]
  refine Eq.trans (congrArg (fun E => ∫ t in E, f t) he) ?_
  exact integral_biUnion_finset _ (fun i _ => hB.inter (P.meas_shell i))
    (fun _ _ _ _ hij => (P.disjoint_shells hij).mono inter_subset_right inter_subset_right)
    (fun _ _ => h.mono_set inter_subset_left)

lemma log_weight {j : ℕ} (ht : t ∈ P.J) (h : t ∈ P.shell j) :
    ((j:ℝ)+1)^2/dyad j*P.D t ≤ 4*P.W t := by
  have hq := P.qq ht
  have hu := ((P.scale_in_shell ht).mp h).2
  have hl := Real.log_le_log hq hu
  rw [dyad,LocalEdge.dyadicScale,Real.log_inv,Real.log_pow] at hl
  have hl' : (j:ℝ)+1 ≤ 2*(1+|Real.log (P.q t)|) := by
    linarith only [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) j),
      hl,neg_le_abs (Real.log (P.q t)),Nat.cast_nonneg (α:=ℝ) j]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ)+1) hl' 2
  rw [W,← mul_assoc 4,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity)
    (by linarith only [hp]) hq hu) (P.D_nn ht)

lemma invsum (m : ℕ) : (∑ j ∈ Finset.range m, ((j:ℝ)+1)⁻¹^2) ≤ 2 := by
  let f (j : ℕ) := 2/((j:ℝ)+1)
  have h (j : ℕ) : ((j:ℝ)+1)⁻¹^2 ≤ f j-f (j+1) := by
    unfold f
    push_cast
    field_simp
    linarith
  apply (Finset.sum_le_sum (s:=Finset.range m) (fun j _ => h j)).trans
  rw [Finset.sum_range_sub']
  have hm : 0 ≤ f m := by unfold f; positivity
  have he : f 0 = 2 := by norm_num [f]
  linarith

end Pulse

end
end NewtonI.Weights
