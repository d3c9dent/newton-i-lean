import CoulombR3.Section2.RoughActualCut

/-! The Euclidean coordinate interface from the actual phase derivative
to the Riccati bad-time estimate. -/

open Set MeasureTheory Matrix
open scoped ENNReal RealInnerProductSpace Matrix.Norms.Operator

namespace CoulombR3.Section2
open CoulombR3.Section1

private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

noncomputable local instance (priority := 2000) : TopologicalSpace Mat3 :=
  (@NormedAddCommGroup.toMetricSpace Mat3 Matrix.linftyOpNormedAddCommGroup).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

noncomputable def roughCutMatrix : (R3 →L[ℝ] R3) →L[ℝ] Mat3 :=
  (Matrix.toEuclideanLin.symm.toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap

@[simp] theorem roughCutMatrix_apply (A : R3 →L[ℝ] R3) (u : R3) :
    Matrix.toEuclideanLin (roughCutMatrix A) u = A u := by
  change (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm A.toLinearMap)) u = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem roughCutMatrix_mul (A B : R3 →L[ℝ] R3) :
    roughCutMatrix (A.comp B) = roughCutMatrix A * roughCutMatrix B := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro u
  rw [roughCutMatrix_apply]
  change A (B u) = Matrix.toLpLin 2 2 (roughCutMatrix A * roughCutMatrix B) u
  rw [Matrix.toLpLin_apply, ← Matrix.mulVec_mulVec]
  have h₁ := roughCutMatrix_apply A (B u)
  have h₂ := roughCutMatrix_apply B u
  change Matrix.toLpLin 2 2 _ _ = _ at h₁ h₂
  rw [Matrix.toLpLin_apply] at h₁ h₂
  rw [← h₁, ← h₂, WithLp.ofLp_toLp]

/-- The least expansion estimate on the good set controls the entire
three-dimensional position determinant. -/
theorem rough_cut_det_of_expansion (A : R3 →L[ℝ] R3) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x, δ * ‖x‖ ≤ ‖A x‖) : δ ^ 3 ≤ |A.det| := by
  let M := roughCutMatrix A
  let G := Mᵀ * M
  have hHerm : G.IsHermitian := by
    change Gᴴ = G
    simp [G, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  have hGram := rough_variational_gram_of_energy M 0 (c := δ) (fun x => by
    rw [roughCutMatrix_apply, map_zero, LinearMap.zero_apply, norm_zero]
    nlinarith only [pow_le_pow_left₀ (mul_nonneg hδ (norm_nonneg x)) (h x) 2])
  have hg (i : Fin 3) : δ ^ 2 ≤ hHerm.eigenvalues i := by
    let x := hHerm.eigenvectorBasis i
    have hx : ‖x‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
    have hG : (G - δ ^ 2 • (1 : Mat3)).PosSemidef := by simpa [G] using hGram
    have hh := hG.dotProduct_mulVec_nonneg x.ofLp
    have he : star x.ofLp ⬝ᵥ (G *ᵥ x.ofLp) = hHerm.eigenvalues i := by
      simpa only [RCLike.re_to_real, x] using (hHerm.eigenvalues_eq i).symm
    have hxx : star x.ofLp ⬝ᵥ x.ofLp = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_self_eq_norm_sq, hx, one_pow]
    rw [Matrix.sub_mulVec, dotProduct_sub, he, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, hxx, smul_eq_mul, mul_one] at hh
    linarith only [hh]
  have hb : δ ^ 6 ≤ G.det := by
    rw [hHerm.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
      show 2 * 3 = (6 : ℕ) by decide] using
      (Finset.prod_le_prod₀ (fun _ _ => sq_nonneg δ) (fun i _ => hg i) :
        (∏ _i : Fin 3, δ ^ 2) ≤ ∏ i, hHerm.eigenvalues i)
  have hd : M.det = A.det := by
    change (Matrix.toEuclideanLin.symm A.toLinearMap).det = A.toLinearMap.det
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    let basis := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    change (LinearMap.toMatrix basis basis A.toLinearMap).det = _
    exact LinearMap.det_toMatrix basis _
  change δ ^ 6 ≤ (Mᵀ * M).det at hb
  rw [Matrix.det_mul, Matrix.det_transpose, hd] at hb
  have hb' : (δ ^ 3) ^ 2 ≤ |A.det| ^ 2 := by
    rw [sq_abs]
    nlinarith only [hb]
  exact (sq_le_sq₀ (pow_nonneg hδ 3) (abs_nonneg _)).mp hb'

theorem RoughActualCut.parent_variational_matrix
    {B : RoughSpatialField} {a b : ℝ} (C : RoughActualCut B a b) (u : R3) :
    ∃ M P : ℝ → R3 →L[ℝ] R3, ContinuousOn M (Icc a b) ∧ ContinuousOn P (Icc a b) ∧
      (∀ t ∈ Icc a b,
        HasFDerivAt (fun v => (C.parent v t).1) (M t) u ∧
        HasFDerivAt (fun v => (C.parent v t).2) (P t) u) ∧
      (∀ t ∈ interior (Icc a b),
        ContinuousAt (fun r => B.spatial r (C.parent u r).1) t →
        HasDerivAt (roughCutMatrix ∘ M) (roughCutMatrix (P t)) t ∧
        HasDerivAt (roughCutMatrix ∘ P)
          (roughCutMatrix (B.spatial t (C.parent u t).1) * roughCutMatrix (M t)) t) := by
  obtain ⟨M, P, hM, hP, hD, htime⟩ := C.parent_variational u
  refine ⟨M, P, hM, hP, hD, fun t ht hc => ?_⟩
  obtain ⟨h₁, h₂⟩ := htime t ht hc
  refine ⟨roughCutMatrix.hasFDerivAt.comp_hasDerivAt t h₁, ?_⟩
  rw [← roughCutMatrix_mul]
  exact roughCutMatrix.hasFDerivAt.comp_hasDerivAt t h₂

/-- The Riccati bound evaluated on the derivative of the actual cut.
The uniform estimates here are on its matrices, with the time equations
supplied by the actual forced legs. -/
theorem RoughActualCut.parent_bad_time
    {T B₀ c D : ℝ} (hT : 0 ≤ T) (hB₀ : 0 ≤ B₀) (hc : 0 < c) (hD : 0 ≤ D)
    (Λ : NNReal) :
    ∃ H : ℝ, 0 < H ∧
    ∀ {B : RoughSpatialField} {a b d e δ : ℝ} (C : RoughActualCut B a b) (u : R3),
      a ≤ d → d ≤ e → e ≤ b → e - d ≤ T → 0 ≤ δ →
      ∀ (M P : ℝ → R3 →L[ℝ] R3),
      (∀ t ∈ Icc a b,
        HasFDerivAt (fun v => (C.parent v t).1) (M t) u ∧
        HasFDerivAt (fun v => (C.parent v t).2) (P t) u) →
      (∀ t ∈ interior (Icc d e), ContinuousAt (fun r => B.spatial r (C.parent u r).1) t) →
      LipschitzOnWith Λ (roughCutMatrix ∘ M) (Icc d e) →
      LipschitzOnWith Λ (roughCutMatrix ∘ P) (Icc d e) →
      (∀ t ∈ Icc d e, ‖roughCutMatrix (M t)‖ ≤ B₀ ∧ ‖roughCutMatrix (P t)‖ ≤ B₀) →
      (∀ t ∈ Icc d e, (roughCutMatrix (M t))ᵀ * roughCutMatrix (P t) =
        (roughCutMatrix (P t))ᵀ * roughCutMatrix (M t)) →
      (∀ t ∈ Icc d e, ∀ x : R3, c ^ 2 * ‖x‖ ^ 2 ≤ ‖M t x‖ ^ 2 + ‖P t x‖ ^ 2) →
      (∀ t ∈ Icc d e, ((D - 1) • (1 : Mat3) -
        roughCutMatrix (B.spatial t (C.parent u t).1)).PosSemidef) →
      volume {t ∈ Icc d e | ∃ x : R3, x ≠ 0 ∧ ‖M t x‖ ≤ δ * ‖x‖} ≤
        ENNReal.ofReal (H * δ) := by
  obtain ⟨H, hH, hr⟩ := rough_variational_bad_time_uniform hT hB₀ hc hD Λ
  refine ⟨H, hH, ?_⟩
  intro B a b d e δ C u had hde heb hlen hδ M P hd hs hM hP hb hw hg hgap
  obtain ⟨M', P', _, _, hd', htime⟩ := C.parent_variational_matrix u
  have hm (t : ℝ) (ht : t ∈ Icc a b) : M' t = M t :=
    (hd' t ht).1.unique (hd t ht).1
  have hp (t : ℝ) (ht : t ∈ Icc a b) : P' t = P t :=
    (hd' t ht).2.unique (hd t ht).2
  have hsub : Icc d e ⊆ Icc a b := Icc_subset_Icc had heb
  have ht (t : ℝ) (ht : t ∈ interior (Icc d e)) :
      HasDerivAt (roughCutMatrix ∘ M) (roughCutMatrix (P t)) t ∧
      HasDerivAt (roughCutMatrix ∘ P)
        (roughCutMatrix (B.spatial t (C.parent u t).1) * roughCutMatrix (M t)) t := by
    have ht' := interior_mono hsub ht
    have hj := interior_subset ht'
    obtain ⟨h₁,h₂⟩ := htime t ht' (hs t ht)
    rw [hp t hj] at h₁
    rw [hm t hj] at h₂
    refine ⟨h₁.congr_of_eventuallyEq ?_, h₂.congr_of_eventuallyEq ?_⟩
    · filter_upwards [mem_interior_iff_mem_nhds.mp ht] with r hr
      exact congrArg roughCutMatrix (hm r (hsub hr)).symm
    · filter_upwards [mem_interior_iff_mem_nhds.mp ht] with r hr
      exact congrArg roughCutMatrix (hp r (hsub hr)).symm
  have h := hr hde hlen hδ
    (roughCutMatrix ∘ M) (roughCutMatrix ∘ P)
    (fun t => roughCutMatrix (B.spatial t (C.parent u t).1)) hM hP hb
    (fun t h => (ht t h).1) (fun t h => (ht t h).2) hw
    (fun t h => rough_variational_gram_of_energy _ _ (fun x => by
      simpa only [Function.comp_apply, roughCutMatrix_apply] using hg t h x)) hgap
  simpa only [Function.comp_apply, roughCutMatrix_apply] using h

end CoulombR3.Section2
