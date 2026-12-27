import NewtonI.Weights.Partition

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

variable {c : ℝ} {B : Set ℝ}
lemma sector (hc : 0 ≤ c) (j : ℕ)
    (hd : P.distBound (dyad j) c (P.J ∩ P.shell j)) (hB : MeasurableSet B) (hs : B ⊆ P.J) :
    (((j:ℝ)+1)*(∫ t in B ∩ P.shell j, P.i t))^2 ≤
      32*c*P.m*(∫ t in B ∩ P.shell j, P.W t) := by
  let E := B ∩ P.shell j
  have he : MeasurableSet E := hB.inter (P.meas_shell _)
  have sub : E ⊆ P.J := inter_subset_left.trans hs
  have hq := P.ordered_sq he sub hc (dyad_pos j)
    (P.restrict_dist hd (inter_subset_inter hs (Subset.refl _)))
  have hi : (∫ t in E, P.i t)^2 ≤ 8*c*P.m/dyad j*(∫ t in E, P.D t) := by
    unfold i D
    rw [integral_const_mul,integral_const_mul,mul_pow]
    apply (mul_le_mul_of_nonneg_left hq (sq_nonneg P.m)).trans_eq
    ring
  have hw := setIntegral_mono_on
    ((P.interval sub P.cD).const_mul (((j:ℝ)+1)^2/dyad j))
    ((P.interval sub P.cW).const_mul 4) he (fun _ ht => P.log_weight (sub ht) ht.2)
  rw [integral_const_mul,integral_const_mul 4 P.W] at hw
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans
  have hm := P.mm
  calc
    _ = 8*c*P.m*(((j:ℝ)+1)^2/dyad j*(∫ t in E, P.D t)) := by ring
    _ ≤ 8*c*P.m*(4*(∫ t in E, P.W t)) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = 32*c*P.m*(∫ t in E, P.W t) := by ring

/-- The square estimate uses the ordered impulse inequality in the
companion project. The logarithm in W pays for summing the shells. -/
theorem square (hc : 0 ≤ c) (hd : ∀ j, P.distBound (dyad j) c (P.J ∩ P.shell j))
    (hB : MeasurableSet B) (hs : B ⊆ P.J) :
    (∫ t in B, P.i t)^2 ≤ 64*c*(∫ t in B, P.W t)/P.N := by
  let F (j : ℕ) := ∫ t in B ∩ P.shell j, P.i t
  let H (j : ℕ) := ∫ t in B ∩ P.shell j, P.W t
  let S := Finset.range (bins P.N)
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun j => ((j:ℝ)+1)⁻¹)
    (fun j => ((j:ℝ)+1)*F j)
  have he (j : ℕ) : ((j:ℝ)+1)⁻¹ * (((j:ℝ)+1)*F j) = F j :=
    inv_mul_cancel_left₀ (by positivity) _
  simp_rw [he] at h
  rw [P.partition B hB (P.interval hs P.ci),P.partition B hB (P.interval hs P.cW)]
  have hi := Finset.sum_le_sum (s:=S) (fun j _ => P.sector hc j (hd j) hB hs)
  rw [← Finset.mul_sum] at hi
  apply h.trans
  apply (mul_le_mul (invsum (bins P.N)) hi
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans_eq
  unfold S m
  ring

end Pulse

end
end NewtonI.Weights
