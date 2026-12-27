import NewtonI.Pair.Work

/-! Spatial derivative of the inverse-square force on R³, with the
sharp absolute constant and the negative sign for gravity. -/
open MeasureTheory Set Function Filter
open scoped ContDiff Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Pair
noncomputable section
set_option maxHeartbeats 800000

variable {y : R3}

def DK (y : R3) := fderiv ℝ coulombK y

lemma smooth_K (hy : 0 < ‖y‖) : ContDiffAt ℝ ∞ coulombK y := by
  exact (((contDiffAt_id.norm ℝ (norm_pos_iff.mp hy)).pow 3).inv
    (pow_ne_zero _ hy.ne')).smul contDiffAt_id

lemma DK_cont (hy : 0 < ‖y‖) : ContinuousAt DK y :=
  (smooth_K hy).continuousAt_fderiv (by simp)

lemma DK_deriv (hy : 0 < ‖y‖) : HasFDerivAt coulombK (DK y) y :=
  ((smooth_K hy).differentiableAt (by simp)).hasFDerivAt

lemma Dgravity_deriv (hy : 0 < ‖y‖) : HasFDerivAt gravity (-DK y) y :=
  (DK_deriv hy).neg

lemma DK_apply (hy : 0 < ‖y‖) (d : R3) :
    DK y d = (‖y‖^3)⁻¹ • d - (3*⟪y,d⟫/‖y‖^5) • y := by
  have hi := hasFDerivAt_id (𝕜:=ℝ) y
  have hn := hi.norm_sq.sqrt (pow_ne_zero _ hy.ne')
  simp only [id,Real.sqrt_sq (norm_nonneg _)] at hn
  have ht := (hasDerivAt_inv (pow_ne_zero 3 hy.ne')).comp_hasFDerivAt y (hn.pow 3)
  have he := ht.smul hi
  unfold DK
  rw [show fderiv ℝ coulombK y = _ from he.fderiv]
  change (‖y‖^3)⁻¹ • d + (-((‖y‖^3)^2)⁻¹ * ((3 • ‖y‖^(3-1)) *
    ((1/(2*‖y‖)) * (2 • ⟪y,d⟫)))) • y = _
  rw [sub_eq_add_neg,← neg_smul]
  congr 2
  simp only [nsmul_eq_mul,Nat.cast_ofNat,show 3-1 = (2:ℕ) by decide]
  field_simp

lemma DK_factor (hy : 0 < ‖y‖) (d : R3) :
    DK y d = (‖y‖^3)⁻¹ • (d - (3*⟪y,d⟫/‖y‖^2) • y) := by
  rw [DK_apply hy,smul_sub,smul_smul]
  congr 2
  field_simp

lemma reflection_bound (hy : 0 < ‖y‖) (d : R3) :
    ‖d - (3*⟪y,d⟫/‖y‖^2) • y‖ ≤ 2*‖d‖ := by
  have hc := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℝ) y d) 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow,real_inner_comm d y] at hc
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm d y,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs]
  field_simp
  linarith

lemma DK_bound (hy : 0 < ‖y‖) (d : R3) :
    ‖DK y d‖ ≤ 2 / ‖y‖^3 * ‖d‖ := by
  rw [DK_factor hy,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (‖y‖^3)⁻¹)]
  exact (mul_le_mul_of_nonneg_left (reflection_bound hy d) (by positivity)).trans_eq (by ring)

lemma DK_op (hy : 0 < ‖y‖) : ‖DK y‖ ≤ 2/‖y‖^3 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (DK_bound hy)

lemma DK_symmetric (hy : 0 < ‖y‖) (d e : R3) : ⟪d,DK y e⟫ = ⟪DK y d,e⟫ := by
  rw [DK_apply hy,DK_apply hy,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,real_inner_comm d y]
  ring

end
end NewtonI.Pair
