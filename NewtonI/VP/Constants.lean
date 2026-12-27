import NewtonI.VP.FieldBounds

/-! Newton-I (C). The operator norm defining D uses the Euclidean norm
on six-dimensional phase space. The Picard iteration uses the maximum
product norm, so a factor √2 occurs exactly once. -/
open MeasureTheory Set Filter Function
open CoulombR3.Section1
open scoped ContDiff
namespace NewtonI
noncomputable section
set_option maxHeartbeats 600000

abbrev Phase := WithLp 2 PhasePoint
def euclidean : PhasePoint ≃L[ℝ] Phase := (WithLp.prodContinuousLinearEquiv 2 ℝ R3 R3).symm

lemma norm_euclidean_sq (z : PhasePoint) :
    ‖euclidean z‖^2 = ‖z.1‖^2 + ‖z.2‖^2 := WithLp.prod_norm_sq_eq_of_L2 _

lemma norm_euclidean (z : PhasePoint) : ‖euclidean z‖ ≤ Real.sqrt 2 * ‖z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_euclidean_sq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le z) 2,
    pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) 2]

namespace VP.Picard.Initial
variable (I : Initial)

def F : ℝ := ⨆ z, I.p z
def grad (z : PhasePoint) : Phase →L[ℝ] ℝ :=
  (fderiv ℝ I.p z).comp euclidean.symm.toContinuousLinearMap
def D : ℝ := ⨆ z, ‖I.grad z‖
def V₀ : ℝ := ⨆ z : Function.support I.p, ‖z.val.2‖
def A := ballVol (I.V₀+1)
def M := 1 + 4*Real.pi*I.A*I.F
def H := 2 + 4*Real.pi*I.A*I.F + 8*Real.pi*I.A*I.D
def T₀ := min (1/(2*I.M)) (min (Real.log 2 / (2*(1+I.H))) (1/(8*Real.sqrt I.H)))

lemma exists_pos : ∃ z, 0 < I.p z := by
  by_contra! h
  have he : I.p = 0 := funext fun z => le_antisymm (h z) (I.nn z)
  have hm := density_mass I.smooth.continuous I.nn I.prob
  simp [he] at hm

lemma F_le (z) : I.p z ≤ I.F := by
  obtain ⟨M,h⟩ := I.compact.exists_bound_of_continuous I.smooth.continuous
  exact le_ciSup (show BddAbove (range I.p) from
    ⟨M,by rintro _ ⟨x,rfl⟩; exact (le_abs_self _).trans (h x)⟩) z

lemma F_pos : 0 < I.F := by
  obtain ⟨z,hz⟩ := I.exists_pos
  exact hz.trans_le (I.F_le z)

lemma grad_le (z) : ‖I.grad z‖ ≤ I.D := by
  obtain ⟨M,h⟩ := (I.compact.fderiv ℝ).exists_bound_of_continuous
    (I.smooth.continuous_fderiv (by simp))
  apply le_ciSup (f := fun x => ‖I.grad x‖) _ z
  refine ⟨M * ‖euclidean.symm.toContinuousLinearMap‖,?_⟩
  rintro _ ⟨x,rfl⟩
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))

lemma D_nn : 0 ≤ I.D := (norm_nonneg _).trans (I.grad_le 0)

lemma speed_le (z) (h : I.p z ≠ 0) : ‖z.2‖ ≤ I.V₀ := by
  obtain ⟨R,hr⟩ := I.compact.exists_bound_of_continuousOn (continuousOn_id (s := tsupport I.p))
  refine le_ciSup (f := fun z : Function.support I.p => ‖z.val.2‖) ?_ ⟨z,h⟩
  refine ⟨R,?_⟩
  rintro _ ⟨x,rfl⟩
  exact (norm_snd_le x.val).trans (hr _ (subset_tsupport _ x.property))

lemma V_nn : 0 ≤ I.V₀ := by
  obtain ⟨z,hz⟩ := I.exists_pos
  exact (norm_nonneg _).trans (I.speed_le z hz.ne')

lemma A_pos : 0 < I.A := by
  have := I.V_nn
  unfold A ballVol
  positivity
lemma M_pos : 0 < I.M := by
  have := I.A_pos
  have := I.F_pos
  unfold M
  positivity
lemma H_strict : 2 + 4 * Real.pi * I.A * (2*I.D) < I.H := by
  have h := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) Real.pi_pos) I.A_pos) I.F_pos
  unfold H
  linarith
lemma H_two : 2 < I.H := by
  have := I.D_nn
  have := I.A_pos
  exact (le_add_of_nonneg_right (by positivity)).trans_lt I.H_strict
lemma H_pos : 0 < I.H := lt_trans (by norm_num) I.H_two

theorem lip (z w : PhasePoint) : ‖I.p z-I.p w‖ ≤ (I.D * Real.sqrt 2)*‖z-w‖ := by
  have hp := I.D_nn
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (I.smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    ?_ convex_univ (mem_univ w) (mem_univ z)
  intro x _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have he : I.grad x (euclidean v) = fderiv ℝ I.p x v := by simp [grad]
  rw [← he,mul_assoc]
  exact ((I.grad x).le_opNorm _).trans (mul_le_mul (I.grad_le _) (norm_euclidean _)
    (norm_nonneg _) hp)

lemma T_pos : 0 < I.T₀ := by
  have := I.M_pos
  have := I.H_pos
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold T₀
  positivity

lemma velocity_time : I.M * I.T₀ ≤ 1/2 := by
  have h := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) I.M_pos)).mp
    (show I.T₀ ≤ 1/(2*I.M) from min_le_left ..)
  linarith
lemma gradient_time : I.T₀ + I.H * I.T₀ ≤ Real.log 2 / 2 := by
  have := I.H_pos
  have h := (le_div_iff₀ (by positivity : 0 < 2*(1+I.H))).mp
    (show I.T₀ ≤ _ from (min_le_right ..).trans (min_le_left ..))
  linarith
lemma quadratic_time : I.H * I.T₀^2 ≤ 1/64 := by
  have hH := I.H_pos
  have hT := I.T_pos
  have h := (le_div_iff₀ (by positivity : 0 < 8*Real.sqrt I.H)).mp
    (show I.T₀ ≤ _ from (min_le_right ..).trans (min_le_right ..))
  have hsq := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hH.le] at hsq
  linarith
lemma H_time : I.H * I.T₀ < 0.347 := by
  linarith [I.gradient_time,I.T_pos,Real.log_two_lt_d9]
lemma T_small : I.T₀ < 0.089 := by
  nlinarith [I.quadratic_time,mul_le_mul_of_nonneg_right I.H_two.le (sq_nonneg I.T₀)]
lemma T_one : I.T₀ ≤ 1 := by linarith [I.T_small]
end VP.Picard.Initial
end
end NewtonI
