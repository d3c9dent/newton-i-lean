import NewtonI.Warm.Covariance

open Set Filter Function MeasureTheory Metric
open scoped Classical ContDiff ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Warm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

/-! The spatial density admits no nonconstant continuous rigid motion through
the identity. This rules out axial symmetry, including axes away from the origin. -/

abbrev Orthogonal := R3 ≃ₗᵢ[ℝ] R3

def axis (i : Fin 3) : R3 := EuclideanSpace.single i 1

lemma basis_sum (x : R3) : (∑ i, x i • axis i) = x := by
  simpa only [OrthonormalBasis.repr_apply_apply,EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left,map_one,one_mul,axis] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x

lemma transpose (L : Orthogonal) (i j : Fin 3) : L.symm (axis j) i = L (axis i) j := by
  have h := L.inner_map_eq_flip (axis i) (axis j)
  simpa [axis,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right] using h.symm

lemma expansion (L : Orthogonal) (x : R3) (j : Fin 3) :
    L x j = ∑ i, x i * L (axis i) j := by
  let f := EuclideanSpace.proj j (𝕜:=ℝ)
  have h := congrArg (fun y => f (L y)) (basis_sum x)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  exact h.symm

lemma space_weighted {g : R3 → ℝ} (c : Continuous g) :
    Integrable (fun x => g x * space x) volume := by
  have k : HasCompactSupport space := by
    refine HasCompactSupport.of_support_subset_isCompact
      (φ_compact.image expand.continuous_of_finiteDimensional) ?_
    intro x hx
    refine ⟨shrink x,subset_tsupport _ ?_,expand_shrink x⟩
    exact (mul_ne_zero_iff.mp (show (1/6:ℝ)*φ (shrink x) ≠ 0 from hx)).2
  have s : Continuous space :=
    continuous_const.mul (φ_smooth.continuous.comp shrink.continuous_of_finiteDimensional)
  exact (c.mul s).integrable_of_hasCompactSupport (HasCompactSupport.mul_left (f:=g) k)

lemma space_change (L : Orthogonal) (a : R3) (sym : ∀ x, space (L x+a) = space x)
    (g : R3 → ℝ) : (∫ x, g (L x+a) * space x) = ∫ x, g x * space x := by
  let f (x : R3) := g x * space x
  have h := L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding (fun y => f (y+a))
  rw [integral_add_right_eq_self f a] at h
  simpa only [f,sym] using h

lemma fixed_centre (L : Orthogonal) (a : R3) (sym : ∀ x, space (L x+a) = space x) : a = 0 := by
  ext j
  have h := space_change L a sym (fun x => x j)
  have c : Continuous (fun x => L x j) := (coord j).comp L.continuous
  have o := integral_neg_eq_self (fun x => L x j * space x) volume
  have e (x : R3) : space (-x) = space x := by simp [space,φ,bump]
  simp only [map_neg,PiLp.neg_apply,e,neg_mul,integral_neg] at o
  simp only [PiLp.add_apply,add_mul] at h
  rw [integral_add (space_weighted c) (space_weighted continuous_const),
    integral_const_mul,space_mass,space_mean] at h
  change a j = 0
  linarith

lemma with_linear (L : Orthogonal) (i j : Fin 3) :
    (∫ x : R3, x i * L x j * space x) = L (axis i) j * (length i ^ 2 * variance) := by
  let g (k : Fin 3) (x : R3) := L (axis k) j * (x i * x k * space x)
  have e (x : R3) : x i * L x j * space x = ∑ k, g k x := by
    rw [expansion,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by unfold g;ring)
  have each (k) : Integrable (g k) volume :=
    (space_weighted (g:=fun x => x i*x k) ((coord i).mul (coord k))).const_mul _
  simp_rw [e]
  rw [integral_finsetSum _ (fun k _ => each k)]
  simp only [g,integral_const_mul,space_covariance,mul_ite,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

lemma diagonal (L : Orthogonal) (sym : ∀ x, space (L x) = space x)
    (i j : Fin 3) (h : i ≠ j) : L (axis i) j = 0 := by
  have a := space_change L 0 (by simpa using sym) (fun x => x j * L.symm x i)
  simp only [add_zero, LinearIsometryEquiv.symm_apply_apply] at a
  simp_rw [mul_comm (L _ j) _] at a
  rw [with_linear,with_linear,transpose] at a
  have d : length i ^ 2 ≠ length j ^ 2 := by
    fin_cases i <;> fin_cases j <;> norm_num [length] at *
  exact (mul_eq_zero.mp (show L (axis i) j * (length i ^ 2 * variance - length j ^ 2 * variance) = 0 by
    rw [mul_sub,a,sub_self])).resolve_right (sub_ne_zero.mpr
      (mul_left_inj' variance_pos.ne' |>.not.mpr d))

lemma along_axis (L : Orthogonal) (sym : ∀ x, space (L x) = space x) (i : Fin 3) :
    L (axis i) = (L (axis i) i) • axis i ∧ |L (axis i) i| = 1 := by
  have f : L (axis i) = (L (axis i) i) • axis i := by
    ext j
    rw [PiLp.smul_apply,smul_eq_mul]
    by_cases h : i = j
    · subst j; simp [axis,EuclideanSpace.single]
    · rw [diagonal L sym i j h]
      simp [axis,EuclideanSpace.single,Ne.symm h]
  refine ⟨f,?_⟩
  have t : ‖axis i‖ = 1 := by
    unfold axis EuclideanSpace.single
    rw [PiLp.norm_single]
    norm_num
  have a := congrArg norm f
  rw [L.norm_map,norm_smul,Real.norm_eq_abs,t,mul_one] at a
  exact a.symm

/-- A continuous family of spatial isometries preserving the marginal
cannot move any point if it starts at the identity. -/
theorem no_axis (L : ℝ → Orthogonal) (a : ℝ → R3)
    (c : ∀ x, Continuous fun t => L t x + a t)
    (init : ∀ x, L 0 x + a 0 = x)
    (sym : ∀ t x, space (L t x + a t) = space x) :
    ∀ t x, L t x + a t = x := by
  have zero (t) := fixed_centre (L t) (a t) (sym t)
  simp only [zero,add_zero] at c init sym ⊢
  intro t x
  have fix (i : Fin 3) : L t (axis i) = axis i := by
    let g (s : ℝ) := L s (axis i) i
    have c' : Continuous g := (coord i).comp (c (axis i))
    have eq (s) : |g s| = 1 := (along_axis (L s) (sym s) i).2
    have u : g 0 = 1 := by
      unfold g
      rw [init]
      exact PiLp.single_eq_same _ _ _
    have v : g t = 1 := by
      rcases le_total 0 (g t) with pos|neg
      · exact (abs_of_nonneg pos).symm.trans (eq t)
      · obtain ⟨s,hs⟩ := intermediate_value_univ t 0 c' (show (0:ℝ) ∈ Icc (g t) (g 0) by
          exact ⟨neg,by rw [u];norm_num⟩)
        have z := eq s
        rw [hs,abs_zero] at z
        exact absurd z zero_ne_one
    exact (along_axis (L t) (sym t) i).1.trans (by change g t • _ = _;rw [v,one_smul])
  conv_lhs => rw [← basis_sum x]
  rw [map_sum]
  simp only [map_smul,fix]
  exact basis_sum _

end
end NewtonI.Warm
