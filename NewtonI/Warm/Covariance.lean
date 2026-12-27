import NewtonI.Warm.Density

open Set Filter Function MeasureTheory Metric
open scoped Classical ContDiff ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Warm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

/-! First and second moments of the triaxial example. -/

lemma coord (i : Fin 3) : Continuous (fun x : R3 => x i) :=
  (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous

lemma weighted {g : R3 → ℝ} (c : Continuous g) :
    Integrable (fun x => g x * φ x) volume :=
  (c.mul φ_smooth.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_left (f:=g) φ_compact)

lemma radial (L : R3 ≃ₗᵢ[ℝ] R3) (x : R3) : φ (L x) = φ x := by
  unfold φ bump
  rw [L.norm_map]

lemma change (L : R3 ≃ₗᵢ[ℝ] R3) (g : R3 → ℝ) :
    (∫ x, g (L x) * φ x) = (∫ x, g x * φ x) := by
  have h := L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
    (fun x => g x * φ x)
  simpa only [radial] using h

lemma twice (i : Fin 3) (x : R3) :
    scale (fun j => if j = i then -1 else 1) (scale (fun j => if j = i then -1 else 1) x) = x := by
  ext k
  rw [scale_apply,scale_apply]
  split <;> ring

def reflection (i : Fin 3) : R3 ≃ₗᵢ[ℝ] R3 where
  toLinearMap := scale (fun j => if j = i then -1 else 1)
  invFun := scale (fun j => if j = i then -1 else 1)
  left_inv x := twice i x
  right_inv x := twice i x
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro k _
    change ‖scale (fun j => if j = i then -1 else 1) x k‖^2 = _
    rw [scale_apply]
    split <;> simp

lemma reflect (i : Fin 3) (x : R3) (j : Fin 3) :
    reflection i x j = (if j = i then -1 else 1) * x j :=
  scale_apply _ x j

lemma centre (i : Fin 3) : (∫ x : R3, x i * φ x) = 0 := by
  have h := change (reflection i) (fun x => x i)
  simp only [reflect,ite_true,one_mul,neg_mul,integral_neg] at h
  linarith

lemma mixed (i j : Fin 3) (hij : i ≠ j) : (∫ x : R3, x i * x j * φ x) = 0 := by
  have h := change (reflection i) (fun x => x i * x j)
  simp only [reflect,ite_true,ite_eq_right hij.symm,one_mul,neg_mul,integral_neg] at h
  linarith

def variance := ∫ x : R3, x 0 * x 0 * φ x

lemma variance_pos : 0 < variance := by
  let u : R3 := PiLp.single 2 (0:Fin 3) (1/2:ℝ)
  have b : ‖u‖ < 1 := by
    rw [show u = PiLp.single 2 (0:Fin 3) (1/2:ℝ) from rfl,PiLp.norm_single]
    norm_num
  have a : u 0 = 1/2 := PiLp.single_eq_same _ _ _
  refine (((coord 0).mul (coord 0)).mul φ_smooth.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.mul_left (f:=fun x : R3 => x 0*x 0) φ_compact)
    (fun x => mul_nonneg (mul_self_nonneg _) (φ_nonneg _)) (x:=u) ?_
  exact (mul_pos (mul_pos (by rw [a]; norm_num) (by rw [a]; norm_num)) (φ_pos b)).ne'

lemma same (i : Fin 3) : (∫ x : R3, x i * x i * φ x) = variance := by
  let L : R3 ≃ₗᵢ[ℝ] R3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 i)
  have k (x : R3) : L x 0 = x i := by
    change x ((Equiv.swap (0:Fin 3) i).symm 0) = _
    simp
  unfold variance
  rw [← change L (fun x => x 0 * x 0)]
  simp_rw [k]

lemma covariance (i j : Fin 3) :
    (∫ x : R3, x i * x j * φ x) = if i = j then variance else 0 := by
  split
  · subst j; exact same i
  · exact mixed _ _ ‹_›

theorem space_mean (i : Fin 3) : (∫ x : R3, x i * space x) = 0 := by
  rw [average _ (coord i)]
  simp_rw [expand,scale_apply,mul_assoc,integral_const_mul,centre,mul_zero]

theorem space_covariance (i j : Fin 3) :
    (∫ x : R3, x i * x j * space x) = if i = j then length i ^ 2 * variance else 0 := by
  rw [average (fun x => x i * x j) ((coord i).mul (coord j))]
  have e (x : R3) : expand x i * expand x j * φ x =
      (length i * length j) * (x i * x j * φ x) := by
    rw [expand,scale_apply,scale_apply]
    ring
  simp_rw [e,integral_const_mul,covariance]
  split
  · subst j; ring
  · simp

lemma shift (x : R3) (g : R3 → ℝ) :
    (∫ v, g v * velocity x v) = ∫ y, g (y+flow x) * φ y := by
  rw [← integral_add_right_eq_self (fun v => g v * velocity x v) (flow x)]
  simp only [velocity,add_sub_cancel_right]

theorem conditional_mean (x : R3) (i : Fin 3) :
    (∫ v : R3, v i * velocity x v) = flow x i := by
  rw [shift x (fun v => v i)]
  simp only [PiLp.add_apply,add_mul]
  rw [integral_add (weighted (coord i)) (weighted continuous_const),
    integral_const_mul,φ_mass,centre]
  ring

theorem conditional_covariance (x : R3) (i j : Fin 3) :
    (∫ v : R3, (v i - flow x i) * (v j - flow x j) * velocity x v) =
      if i = j then variance else 0 := by
  rw [shift x (fun v => (v i - flow x i)*(v j - flow x j))]
  simp only [PiLp.add_apply,add_sub_cancel_right,covariance]

/-- Two points in the positive spatial marginal have different mean velocities. -/
theorem varying :
    ∃ x y : R3, (0 < ∫ v, datum (x,v)) ∧ (0 < ∫ v, datum (y,v)) ∧
      (∫ v : R3, v 2 * velocity x v) ≠ (∫ v : R3, v 2 * velocity y v) := by
  let y : R3 := PiLp.single 2 (0:Fin 3) (1/2:ℝ)
  have size : ‖y‖ < 1 := by
    unfold y
    rw [PiLp.norm_single]
    norm_num
  have h (x : R3) (a : ‖x‖ < 1) : 0 < ∫ v, datum (expand x,v) := by
    rw [spatial_marginal,space,shrink_expand]
    exact mul_pos (by norm_num) (φ_pos a)
  refine ⟨expand 0, expand y, h 0 (by simp), h y size, ?_⟩
  rw [conditional_mean,conditional_mean]
  rw [(flow_components (expand 0)).2.2,(flow_components (expand y)).2.2]
  simp only [map_zero,PiLp.zero_apply,expand,scale_apply]
  norm_num [length,y,PiLp.single_apply]

end
end NewtonI.Warm
