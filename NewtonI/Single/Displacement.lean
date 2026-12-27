import NewtonI.Single.Zero

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 Interval
open CoulombR3.Section1
namespace NewtonI.Slow
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 1600
set_option synthInstance.maxHeartbeats 90000

variable {N m q M a b c K B d : ℝ}
variable {J z u t E : ℝ} {X V F : ℝ → ℝ}

namespace Cost
variable (L : Cost a b M B J)

lemma h_upper (hk : B ≤ K) : L.H b ≤ 7 * ceiling K B := by
  have m := L.moment
  have r := L.mass
  have h := (div_le_self zero_le_one r)
  have s : rise a b ≤ 1 := by exact max_le zero_le_one L.short
  have v (c : ℝ) : rise (max a c) b ≤ 1 :=
    (max_le_max le_rfl (sub_le_sub_left (le_max_left _ _) _)).trans s
  have k (c d : ℝ) : tilt B c d * rise (max a c) b ≤ (1+B)*B :=
    (mul_le_of_le_one_right (tilt_nn m c d) (v c)).trans (tilt_cap m ..)
  unfold H tilted lift ceiling
  linarith only [h,s,k L.c L.d,k L.d L.c,hk,m,sq_nonneg B,
    mul_le_mul_of_nonneg_left hk (by linarith : 0 ≤ B)]

lemma endpoint_zero (p : March L X V F E) (init : ∀ t ∈ Icc a b, X t ≤ ∫ v in a..t, V v)
    (pin : L.z = a) (hk : B ≤ K) : X b ≤ price K B J * E := by
  have v := L.normalized_zero p init pin (show b ∈ Icc a b from ⟨L.order,le_rfl⟩)
  rw [L.reassemble X b]
  have b₀ := L.h_upper hk
  refine (mul_le_mul b₀ v (L.u_pos p (show b ∈ Icc a b from ⟨L.order,le_rfl⟩))
    ((L.h_pos _).le.trans b₀)).trans ?_
  rw [price,mul_assoc _ (Real.exp _),mul_comm E]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [L.pay])) p.seed)
    ((L.h_pos _).le.trans b₀)
end Cost


end
end NewtonI.Slow
