import NewtonI.Rates.Labels

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Extreme
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial VP VP.Picard
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 8192
open scoped NewtonI.Descent
open NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open NewtonI.Tree
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B T b κ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {I : Initial} {ht : 0 < T} {hT : T ≤ I.T₀}

open CoulombR3.Section3.Stop (Decay)
open SimpleGraph
open Physical.Prefix
open NewtonI.Descent (Band bands depth speed Class price tile wheels tick)
open NewtonI.Run (Draw)
variable {r z Qm ρ ξ : ℝ} {e : Physical.Edge A.n}
set_option linter.unusedSectionVars false
variable {i j : Fin A.n} {t u L M N ε γ δ η κ : ℝ}




open Finset
/-- Keep the weight of a depth band only when the measured inverse
distance can exceed the threshold there. -/
def tailWeight (C₀ z : ℝ) (v : Band) :=
  if z ≤ depth C₀ v * (speed v)^2 then (depth C₀ v)⁻¹ else 0

lemma tail_nn (c : 2 ≤ C₀) (z : ℝ) (v : Band) : 0 ≤ tailWeight C₀ z v := by
  unfold tailWeight
  split
  · exact inv_nonneg.mpr (zero_le_one.trans (Descent.depth_large c v))
  exact le_rfl

lemma depth_sum (c : 2 ≤ C₀) (hz : 0 < z) (i k : ℕ) :
    ∑ j ∈ range k, tailWeight C₀ z (i,j) ≤ 2 * ((1/2:ℝ)^i)^2 / z := by
  let a := ((1/2:ℝ)^i)^2 / z
  let x (j : ℕ) := (depth C₀ (i,j))⁻¹
  have p (j) : 0 < depth C₀ (i,j) := zero_lt_one.trans_le (Descent.depth_large c _)
  have r (j) : x (j+1) = x j / 2 := by
    change (C₀*2^(j+1+1))⁻¹ = (C₀*2^(j+1))⁻¹/2
    rw [pow_succ _ (j+1),← mul_assoc,mul_inv_rev,div_eq_mul_inv,mul_comm]
  have w (j) : tailWeight C₀ z (i,j) ≤ 2*min a (x j) - 2*min a (x (j+1)) := by
    rw [r,tailWeight]
    have u : 0 ≤ x j := (inv_pos.mpr (p j)).le
    split
    next h =>
      have h₁ : x j ≤ a := by
        unfold x a
        rw [← one_div,div_le_div_iff₀ (p j) hz,one_mul,mul_comm]
        exact h
      rw [min_eq_right h₁,min_eq_right (by linarith : x j / 2 ≤ a)]
      change x j ≤ _
      linarith
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (min_le_min le_rfl (half_le_self u)) (by norm_num))
  refine (sum_le_sum (fun j _ => w j)).trans ?_
  rw [sum_range_sub' (fun j => 2*min a (x j)) k]
  have u : 0 ≤ min a (x k) := le_min (by unfold a;positivity) (inv_pos.mpr (p k)).le
  rw [mul_div_assoc]
  exact (sub_le_self _ (mul_nonneg (by norm_num) u)).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))

lemma total_weight (c : 2 ≤ C₀) (hz : 0 < z) (N r : ℝ) :
    (∑ v ∈ bands N r, tailWeight C₀ z v) ≤ 4/z := by
  rw [bands,sum_product]
  refine (sum_le_sum fun i _ => depth_sum c hz i _).trans ?_
  simp_rw [← pow_mul,mul_comm _ (2 : ℕ),pow_mul]
  rw [← sum_div,← mul_sum,div_le_div_iff_of_pos_right hz]
  have h := geom_sum_mul ((1/2:ℝ)^2) (Descent.count (Real.log N))
  linarith only [h,show 0 ≤ ((1/2:ℝ)^2)^Descent.count (Real.log N) by positivity]


end
end NewtonI.Extreme

