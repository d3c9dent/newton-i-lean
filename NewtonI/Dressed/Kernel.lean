import NewtonI.Dressed.Diagonal

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}
variable {C c B α ξ : ℝ}

variable (S : Trial A)
lemma cubic_kernel (f : Edge A.n) (t : ℝ) :
    R.kernel S f f t ≤ 2*((R.G.path f).D t + (S.G.path f).D t) := by
  let x := R.invR f t
  let y := S.invR f t
  have hx : 0 ≤ x := inv_nonneg.mpr (norm_nonneg _)
  have hy : 0 ≤ y := inv_nonneg.mpr (norm_nonneg _)
  rw [R.kernel_eq]
  simp only [Pulse.i,Pulse.D,← inv_pow]
  change 2*(x*(R.N⁻¹*y^2) + y*(R.N⁻¹*x^2)) ≤ 2*(R.N⁻¹*x^3+R.N⁻¹*y^3)
  linarith only [mul_nonneg (inv_pos.mpr R.nn).le (mul_nonneg (sq_nonneg (x-y)) (add_nonneg hx hy))]

abbrev profileCost (A : Cover.Family) := Binary.responseConstant A.T A.H (A.H+2)
abbrev diagCost (A : Cover.Family) := 64*profileCost A
abbrev diagPower (A : Cover.Family) := Binary.responsePower A.T A.H (A.H+2)
lemma profile_one (A : Cover.Family) : 1 ≤ profileCost A := Binary.constant_one _ _ _
lemma diag_pos (A : Cover.Family) : 0 < diagCost A :=
  mul_pos (by norm_num) (zero_lt_one.trans_le (profile_one A))

lemma charged (h : R.SameCell S e) (f : Edge A.n) (ht : t ∈ R.commonSet S) :
    2*profileCost A*(R.Ω e t)^2 * ‖R.signed S f t‖ ≤
      diagCost A*R.load e f t + diagCost A*S.load e f t := by
  have hm := zero_le_one.trans (profile_one A)
  have hv := R.P.full (R.common_left S ht)
  have hu : R.Ω e t ≤ 4*S.Ω e t := A.omega_compare (R.P.valid R.init h.left)
    (S.P.valid S.init h.right) h.key hv
  have hh := pow_le_pow_left₀ (zero_le_one.trans (((R.omega_bounds h.left).2 t hv).1)) hu 2
  have hg := (R.signed_bound S f ht).trans (R.cubic_kernel S f t)
  apply (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2*profileCost A*(R.Ω e t)^2)).trans
  unfold diagCost load
  linarith only [mul_nonneg hm (R.load_pos e f (R.common_left S ht)),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
      ((S.G.path f).D_nn (R.common_right S ht))) hm]

lemma charged_side (h : R.SameCell S e) (J : Finset (Outside i j)) (ht : t ∈ R.commonSet S) :
    2*profileCost A*(R.Ω e t)^2 * ‖R.external S J t‖ ≤
      R.side (diagCost A) e i j t + S.side (diagCost A) e i j t := by
  have hm := zero_le_one.trans (profile_one A)
  have hp : 0 ≤ 2*profileCost A*(R.Ω e t)^2 := by positivity
  unfold external
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hp).trans
  rw [side,side,← Finset.sum_add_distrib,Finset.mul_sum]
  apply (Finset.sum_le_sum (fun x (_ : x ∈ J) => R.charged S h (armEdge x) ht)).trans
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro x _ _
  exact add_nonneg (mul_nonneg (diag_pos A).le (R.load_pos _ _ (R.common_left S ht)))
    (mul_nonneg (diag_pos A).le (S.load_pos _ _ (R.common_right S ht)))

end
end NewtonI.Physical.Trial
