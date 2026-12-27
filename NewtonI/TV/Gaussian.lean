import NewtonI.TV.Taylor

/-! The positive Gaussian component of the auxiliary law in p:tv.
Its total mass before normalization is kept symbolic. -/
open MeasureTheory Set Function
open CoulombR3.Section1
namespace NewtonI.Gaussian
noncomputable section
set_option maxHeartbeats 700000

def kernel (x : R3) := Real.exp (-(1/2:ℝ)*‖x‖^2)
lemma kernel_integrable : Integrable kernel volume := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b:=((1/2:ℝ) : ℂ)) (by norm_num) 0 (0:R3)).norm
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [kernel, Complex.norm_exp,zero_mul,add_zero]
  rw [← Complex.ofReal_neg,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

def weight (z : PhasePoint) := kernel z.1 * kernel z.2
def Z := ∫ z, weight z
lemma weight_pos (z : PhasePoint) : 0 < weight z := mul_pos (Real.exp_pos _) (Real.exp_pos _)
lemma continuous_weight : Continuous weight := by unfold weight kernel; fun_prop
lemma integrable_weight : Integrable weight volume := kernel_integrable.mul_prod kernel_integrable
lemma Z_pos : 0 < Z := integral_pos_of_integrable_nonneg_ne_zero
  continuous_weight integrable_weight (fun x => (weight_pos x).le) (weight_pos 0).ne'

def G : Density where
  f z := weight z / Z
  meas := continuous_weight.measurable.div_const _
  nn z := (div_pos (weight_pos z) Z_pos).le
  prob := by
    refine Density.prob_of_integral (fun z => (div_pos (weight_pos z) Z_pos).le)
      (integrable_weight.div_const Z) ?_
    rw [integral_div]
    exact div_self Z_pos.ne'

lemma pos (z) : 0 < G.f z := div_pos (weight_pos z) Z_pos

def factor (R : ℝ) := Z * Real.exp (2*R^2)
lemma factor_pos (R : ℝ) : 0 < factor R := mul_pos Z_pos (Real.exp_pos _)

theorem reciprocal_bound {R : ℝ} {w : PhasePoint} (hw : ‖w‖ ≤ R) (z : PhasePoint) :
    (G.f z)⁻¹ ≤ factor R * Real.exp (2*‖w-z‖^2) := by
  have h : ‖z‖ ≤ R + ‖w-z‖ := by
    exact (norm_le_norm_add_norm_sub w z).trans (add_le_add hw le_rfl)
  have h' : ‖z‖^2 ≤ 2*R^2 + 2*‖w-z‖^2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (R-‖w-z‖)]
  change (weight z / Z)⁻¹ ≤ Z * Real.exp (2*R^2) * Real.exp (2*‖w-z‖^2)
  rw [weight,kernel,kernel,← Real.exp_add,inv_div,div_eq_mul_inv,← Real.exp_neg,
    mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ Z_pos.le
  apply Real.exp_le_exp.mpr
  linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le z) 2,
    pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) 2]

end
end NewtonI.Gaussian
