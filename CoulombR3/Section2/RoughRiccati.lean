import CoulombR3.Section2.RoughSpectralCrossing
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! The bad-time estimate on a uniformly invertible variational chart. -/

open Set MeasureTheory Matrix
open scoped Polynomial ENNReal InnerProductSpace Matrix.Norms.Operator

namespace CoulombR3.Section2

private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

noncomputable local instance (priority := 2000) : TopologicalSpace Mat3 :=
  (@NormedAddCommGroup.toMetricSpace Mat3 Matrix.linftyOpNormedAddCommGroup).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private theorem rough_hasDerivAt_matrix_inv {Q : ℝ → Mat3} {w : Mat3} {t : ℝ}
    (hQ : HasDerivAt Q w t) (hunit : IsUnit (Q t)) :
    HasDerivAt (fun s => (Q s)⁻¹) (-((Q t)⁻¹ * w * (Q t)⁻¹)) t := by
  obtain ⟨U, hU⟩ := hunit
  have hh := hasFDerivAt_ringInverse (𝕜 := ℝ) U
  rw [hU] at hh
  have hh := hh.comp_hasDerivAt t hQ
  have hInv : ((U⁻¹ : Mat3ˣ) : Mat3) = (Q t)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hU, Ring.inverse_unit]
  change HasDerivAt (fun s => Ring.inverse (Q s)) (-(((U⁻¹ : Mat3ˣ) : Mat3) * w *
    ((U⁻¹ : Mat3ˣ) : Mat3))) t at hh
  simpa only [hInv, Matrix.nonsing_inv_eq_ringInverse] using hh

private noncomputable def roughQuad (x : Vec3) : Mat3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ⟪x, Matrix.toEuclideanLin A x⟫_ℝ
      map_add' := fun A B => by rw [map_add, LinearMap.add_apply, inner_add_right]
      map_smul' := fun r A => by rw [map_smul, LinearMap.smul_apply, inner_smul_right]; rfl }

private theorem roughQuad_nonneg (x : Vec3) {A : Mat3} (hA : A.PosSemidef) :
    0 ≤ roughQuad x A := by
  change 0 ≤ ⟪x, Matrix.toEuclideanLin A x⟫_ℝ
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact hA.dotProduct_mulVec_nonneg x.ofLp

private theorem roughQuad_one (x : Vec3) : roughQuad x 1 = ‖x‖ ^ 2 := by
  change ⟪x, Matrix.toEuclideanLin (1 : Mat3) x⟫_ℝ = _
  rw [show Matrix.toEuclideanLin (1 : Mat3) x = x by
    change Matrix.toLpLin 2 2 (1 : Mat3) x = x
    rw [Matrix.toLpLin_apply, one_mulVec, WithLp.toLp_ofLp]]
  exact real_inner_self_eq_norm_sq x

set_option maxHeartbeats 1700000 in
/-- A fixed Riccati chart for a variational segment. The assumptions
(M'=P) and (P'=RM) are used to compute the derivative of (MQ^{-1}). -/
theorem rough_riccati_chart_bad_time {a b D c δ q : ℝ}
    (M P R : ℝ → Mat3) (α : ℝ → ℝ)
    (hc : 0 < c) (hδ : 0 ≤ δ) (hq : 0 < q)
    (hM : ContinuousOn M (Icc a b)) (hP : ContinuousOn P (Icc a b))
    (hα : ContinuousOn α (Icc a b))
    (hMt : ∀ t ∈ interior (Icc a b), HasDerivAt M (P t) t)
    (hPt : ∀ t ∈ interior (Icc a b), HasDerivAt P (R t * M t) t)
    (hαt : ∀ t ∈ interior (Icc a b), HasDerivAt α (-D) t)
    (hWr : ∀ t ∈ Icc a b, (M t)ᵀ * P t = (P t)ᵀ * M t)
    (hR : ∀ t ∈ Icc a b, ((D - 1) • (1 : Mat3) - R t).PosSemidef)
    (hcα : ∀ t ∈ Icc a b, c ≤ (1 + α t ^ 2)⁻¹)
    (hQ : ∀ t ∈ Icc a b, IsUnit ((P t + α t • M t).det))
    (hQlower : ∀ t ∈ Icc a b, ∀ x : Vec3,
      q * ‖x‖ ≤ ‖Matrix.toEuclideanLin (P t + α t • M t) x‖) :
    volume {t ∈ Icc a b | ∃ x : Vec3, x ≠ 0 ∧
      ‖Matrix.toEuclideanLin (M t) x‖ ≤ δ * ‖x‖} ≤
      (3 : ℝ≥0∞) * ENNReal.ofReal (2 * (δ / q) / c) := by
  let Q t := P t + α t • M t
  let S t := M t * (Q t)⁻¹
  let S' t := P t * (Q t)⁻¹ - S t * ((R t * M t - D • M t + α t • P t) * (Q t)⁻¹)
  let Slin (t : ℝ) : Vec3 →ₗ[ℝ] Vec3 :=
    if t ∈ Icc a b then Matrix.toEuclideanLin (S t) else 0
  have hSym (t : ℝ) : (Slin t).IsSymmetric := by
    unfold Slin
    split
    · rename_i ht
      apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
      change (S t)ᴴ = S t
      rw [conjTranspose_eq_transpose_of_trivial]
      exact riccati_symmetric (M t) (P t) (Q t)⁻¹ (α t) (hWr t ht)
        (Matrix.nonsing_inv_mul _ (hQ t ht)) (Matrix.mul_nonsing_inv _ (hQ t ht))
    · exact LinearMap.IsSymmetric.zero
  have hSc : ContinuousOn S (Icc a b) := by
    have hQc : ContinuousOn Q (Icc a b) := hP.add (hα.smul hM)
    refine hM.mul ?_
    intro t ht
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    have hu : IsUnit (Q t) := (Matrix.isUnit_iff_isUnit_det _).2 (hQ t ht)
    exact ((differentiableAt_inverse (𝕜 := ℝ) hu).continuousAt.comp_continuousWithinAt (hQc t ht))
  have hder (t : ℝ) (ht : t ∈ interior (Icc a b)) : HasDerivAt S (S' t) t := by
    have hQt : HasDerivAt Q (R t * M t - D • M t + α t • P t) t := by
      convert (hPt t ht).add ((hαt t ht).smul (hMt t ht)) using 1
      rw [neg_smul, sub_eq_add_neg]
      abel
    have hh := (hMt t ht).mul (rough_hasDerivAt_matrix_inv hQt
      ((Matrix.isUnit_iff_isUnit_det _).2 (hQ t (interior_subset ht))))
    convert hh using 1
    dsimp [S', S]
    rw [mul_neg, sub_eq_add_neg]
    simp only [mul_assoc]
  have hLoewner (t : ℝ) (ht : t ∈ Icc a b) :
      (S' t - (1 + α t ^ 2)⁻¹ • (1 : Mat3)).PosSemidef :=
    riccati_deriv_posSemidef (M t) (P t) (R t) (Q t)⁻¹ (α t) D
      (hWr t ht) (Matrix.nonsing_inv_mul _ (hQ t ht)) (Matrix.mul_nonsing_inv _ (hQ t ht)) (hR t ht)
  have hdom : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
      ∀ x, ⟪x, Slin u x⟫_ℝ + (c * (v - u)) * ‖x‖ ^ 2 ≤ ⟪x, Slin v x⟫_ℝ := by
    intro u hu v hv huv x
    have hqd (t : ℝ) (ht : t ∈ interior (Icc a b)) :
        HasDerivAt (fun s => roughQuad x (S s)) (roughQuad x (S' t)) t :=
      (roughQuad x).hasFDerivAt.comp_hasDerivAt t (hder t ht)
    have hlow (t : ℝ) (ht : t ∈ interior (Icc a b)) : c * ‖x‖ ^ 2 ≤
        deriv (fun s => roughQuad x (S s)) t := by
      rw [(hqd t ht).deriv]
      have hp := roughQuad_nonneg x (hLoewner _ (interior_subset ht))
      rw [map_sub, map_smul, roughQuad_one, smul_eq_mul] at hp
      exact (mul_le_mul_of_nonneg_right (hcα t (interior_subset ht)) (sq_nonneg _)).trans
        (sub_nonneg.mp hp)
    have hh := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
      ((roughQuad x).continuous.comp_continuousOn hSc)
      (fun t ht => (hqd t ht).differentiableAt.differentiableWithinAt) hlow u hu v hv huv
    simp only [Slin, hu, hv, ite_true]
    change roughQuad x (S u) + _ ≤ roughQuad x (S v)
    change c * ‖x‖ ^ 2 * (v - u) ≤ roughQuad x (S v) - roughQuad x (S u) at hh
    nlinarith only [hh]
  refine (measure_mono (fun t ht => ?_)).trans
    (rough_symmetric_bad_time Slin hSym (by simp : Module.finrank ℝ Vec3 = 3) hc (div_nonneg hδ hq.le) hdom)
  obtain ⟨ht, x, hx, hm⟩ := ht
  let y := Matrix.toEuclideanLin (Q t) x
  have hqnorm : q * ‖x‖ ≤ ‖y‖ := hQlower t ht x
  have hy : y ≠ 0 := norm_pos_iff.mp
    ((mul_pos hq (norm_pos_iff.mpr hx)).trans_le hqnorm)
  have he : Slin t y = Matrix.toEuclideanLin (M t) x := by
    simp only [Slin, ht, ite_true]
    change Matrix.toLpLin 2 2 (M t * (Q t)⁻¹) (Matrix.toLpLin 2 2 (Q t) x) = _
    change ((Matrix.toLpLin 2 2 (M t * (Q t)⁻¹)) ∘ₗ
      (Matrix.toLpLin 2 2 (Q t))) x = _
    rw [← Matrix.toLpLin_mul, mul_assoc, Matrix.nonsing_inv_mul _ (hQ t ht), mul_one]
  refine ⟨ht, y, hy, ?_⟩
  rw [he]
  exact hm.trans (by
    rw [div_mul_eq_mul_div, le_div_iff₀ hq]
    nlinarith only [mul_le_mul_of_nonneg_left hqnorm hδ])

set_option maxHeartbeats 3200000 in
/-- Among the four real Riccati charts one has a quantitative determinant
bound. This uses the complex Gram identity and the cubic interpolation. -/
theorem rough_riccati_choose_chart (M P : Mat3) {c : ℝ} (hc : 0 < c)
    (hWr : Mᵀ * P = Pᵀ * M)
    (hGram : (Pᵀ * P + Mᵀ * M - c ^ 2 • (1 : Mat3)).PosSemidef) :
    ∃ j : Fin 4, c ^ 3 / 20 ≤ |(P + (j : ℝ) • M).det| := by
  let G := Pᵀ * P + Mᵀ * M
  have hHerm : G.IsHermitian := by
    change Gᴴ = G
    simp [G, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  have hg (i : Fin 3) : c ^ 2 ≤ hHerm.eigenvalues i := by
    let x := hHerm.eigenvectorBasis i
    have hx : ‖x‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
    have hh := roughQuad_nonneg x hGram
    change 0 ≤ roughQuad x (G - c ^ 2 • (1 : Mat3)) at hh
    rw [map_sub, map_smul, roughQuad_one, hx, one_pow, smul_eq_mul, mul_one] at hh
    have he : roughQuad x G = hHerm.eigenvalues i := by
      have he' := hHerm.eigenvalues_eq i
      change ⟪x, Matrix.toEuclideanLin G x⟫_ℝ = _
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      change star x.ofLp ⬝ᵥ ((Matrix.toLpLin 2 2 G) x).ofLp = _
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
      simpa only [RCLike.re_to_real, x] using he'.symm
    linarith only [hh, he]
  have hdet : c ^ 6 ≤ G.det := by
    rw [hHerm.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
      show 2 * 3 = (6 : ℕ) by decide] using
      (Finset.prod_le_prod₀ (fun _ _ => sq_nonneg c) (fun i _ => hg i) :
        (∏ _i : Fin 3, c ^ 2) ≤ ∏ i : Fin 3, hHerm.eigenvalues i)
  let Qc (z : ℂ) := (Complex.ofRealHom.mapMatrix P) + z • (Complex.ofRealHom.mapMatrix M)
  have hG : (Qc Complex.I)ᴴ * Qc Complex.I = Complex.ofRealHom.mapMatrix G := by
    have hsum (A : Mat3) : (Complex.ofRealHom.mapMatrix A)ᴴ =
        Complex.ofRealHom.mapMatrix Aᵀ := by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, RingHom.mapMatrix_apply]
    have hcross : Complex.ofRealHom.mapMatrix (Mᵀ * P) =
        Complex.ofRealHom.mapMatrix (Pᵀ * M) := congrArg Complex.ofRealHom.mapMatrix hWr
    simp only [Qc, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hsum,
      add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, G,
      ← map_mul, map_add] at *
    rw [hcross]
    simp [Complex.I_mul_I, neg_smul]
  have hcx : c ^ 3 ≤ ‖(Qc Complex.I).det‖ := by
    have hh := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => ‖A.det‖) hG
    simp only [Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, ← Complex.ofRealHom.map_det] at hh
    change ‖(starRingEnd ℂ) (Qc Complex.I).det‖ * ‖(Qc Complex.I).det‖ = ‖(G.det : ℂ)‖ at hh
    rw [Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ((pow_pos hc 6).le.trans hdet)] at hh
    by_contra! hl
    have hs := pow_lt_pow_left₀ hl (norm_nonneg _) (by norm_num : 2 ≠ 0)
    rw [← pow_mul, show 3 * 2 = (6 : ℕ) by decide, pow_two] at hs
    rw [hh] at hs
    exact (not_lt_of_ge hdet) hs
  let K : Matrix (Fin 3) (Fin 3) ℂ[X] :=
    fun i j => Polynomial.C (P i j : ℂ) + Polynomial.C (M i j : ℂ) * Polynomial.X
  have hK (i j : Fin 3) : (K i j).natDegree ≤ 1 :=
    by simpa only [K, add_comm] using
      (Polynomial.natDegree_linear_le (a := (M i j : ℂ)) (b := (P i j : ℂ)))
  have htriple (i₁ j₁ i₂ j₂ i₃ j₃ : Fin 3) :
      (K i₁ j₁ * K i₂ j₂ * K i₃ j₃).natDegree ≤ 3 := by
    exact (Polynomial.natDegree_mul_le ..).trans
      (Nat.add_le_add ((Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add (hK _ _) (hK _ _)))
        (hK _ _))
  have hsub {p q : ℂ[X]} (hp : p.natDegree ≤ 3) (hq : q.natDegree ≤ 3) :
      (p - q).natDegree ≤ 3 :=
    (Polynomial.natDegree_sub_le_of_le hp hq).trans (max_self 3).le
  have hdK : K.det.natDegree ≤ 3 := by
    rw [Matrix.det_fin_three]
    exact hsub
      (Polynomial.natDegree_add_le_of_degree_le
        (Polynomial.natDegree_add_le_of_degree_le
          (hsub
            (hsub (htriple ..) (htriple ..)) (htriple ..))
          (htriple ..)) (htriple ..)) (htriple ..)
  have he (z : ℂ) : K.det.eval z = (Qc z).det := by
    change (Polynomial.evalRingHom z) K.det = _
    rw [(Polynomial.evalRingHom z).map_det]
    congr 1
    ext i j
    change (Polynomial.C (P i j : ℂ) + Polynomial.C (M i j : ℂ) * Polynomial.X).eval z =
      (P i j : ℂ) + z * (M i j : ℂ)
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X, mul_comm]
  have hs (z : ℂ) : (Qc z).det =
      K.det.coeff 0 + K.det.coeff 1 * z + K.det.coeff 2 * z ^ 2 + K.det.coeff 3 * z ^ 3 := by
    have hu := congrArg (fun p : ℂ[X] => p.eval z)
      (K.det.as_sum_range_C_mul_X_pow' (n := 4) (by omega))
    simpa [he z, Finset.sum_range_succ] using hu
  obtain ⟨j, hj⟩ := lagrange_cubic_interp_I (K.det.coeff 0) (K.det.coeff 1)
    (K.det.coeff 2) (K.det.coeff 3)
  dsimp only at hj
  rw [← hs, ← hs] at hj
  have hjr : (Qc (j : ℕ)).det = ((P + (j : ℝ) • M).det : ℂ) := by
    rw [show ((P + (j : ℝ) • M).det : ℂ) =
      (Complex.ofRealHom.mapMatrix (P + (j : ℝ) • M)).det from
        Complex.ofRealHom.map_det _]
    congr 1
    ext i k
    change (P i k : ℂ) + (j.val : ℂ) * (M i k : ℂ) =
      ((P i k + (j.val : ℝ) * M i k : ℝ) : ℂ)
    push_cast
    rfl
  rw [hjr, Complex.norm_real, Real.norm_eq_abs] at hj
  exact ⟨j, (div_le_div_of_nonneg_right hcx (by norm_num)).trans hj⟩

private noncomputable def roughEntry (i j : Fin 3) : Mat3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem rough_det_continuous : Continuous (Matrix.det : Mat3 → ℝ) := by
  have h (i j : Fin 3) : Continuous (fun A : Mat3 => A i j) := (roughEntry i j).continuous
  rw [show (Matrix.det : Mat3 → ℝ) = fun A =>
    A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
      A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0 from
    funext Matrix.det_fin_three]
  fun_prop

private noncomputable def roughMatCL : Mat3 →ₗ[ℝ] (Vec3 →L[ℝ] Vec3) :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap

set_option maxHeartbeats 1500000 in
/-- A bounded matrix with a uniformly positive determinant has a
uniform neighborhood of invertible matrices with a lower expansion bound. -/
theorem rough_chart_uniform_invertibility {B d : ℝ} (hd : 0 < d) :
    ∃ ε q : ℝ, 0 < ε ∧ 0 < q ∧ ∀ Q₀ Q : Mat3,
      ‖Q₀‖ ≤ B → ‖Q‖ ≤ B → d ≤ |Q₀.det| → ‖Q - Q₀‖ < ε →
      IsUnit Q.det ∧ ∀ x : Vec3, q * ‖x‖ ≤ ‖Matrix.toEuclideanLin Q x‖ := by
  let ball := Metric.closedBall (0 : Mat3) B
  let S := ball ∩ {A | d / 2 ≤ |A.det|}
  have hball : IsCompact ball := isCompact_closedBall ..
  have hDet : Continuous (fun A : Mat3 => |A.det|) := rough_det_continuous.abs
  have hclosed : IsClosed {A : Mat3 | d / 2 ≤ |A.det|} :=
    isClosed_le continuous_const hDet
  have hS : IsCompact S := hball.inter_right hclosed
  obtain ⟨ε, hε, hεuse⟩ := Metric.uniformContinuousOn_iff.mp
    (hball.uniformContinuousOn_of_continuous hDet.continuousOn) (d / 2) (by positivity)
  have hu (A : Mat3) (hA : A ∈ S) : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (abs_pos.mp ((by positivity : 0 < d / 2).trans_le hA.2))
  have hSc : ContinuousOn (fun A : Mat3 => A⁻¹) S := by
    intro A hA
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact (differentiableAt_inverse (𝕜 := ℝ) ((Matrix.isUnit_iff_isUnit_det _).2
      (hu A hA))).continuousAt.continuousWithinAt
  have hCL : Continuous roughMatCL := roughMatCL.continuous_of_finiteDimensional
  obtain ⟨K₀, hK₀⟩ := (hS.image_of_continuousOn (hCL.comp_continuousOn hSc).norm).bddAbove
  let K := max 1 K₀
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨ε, K⁻¹, hε, inv_pos.mpr hK, ?_⟩
  intro Q₀ Q hQ₀ hQ hdet hnear
  have hQ₀b : Q₀ ∈ ball := by simpa [ball, Metric.mem_closedBall, dist_eq_norm] using hQ₀
  have hQb : Q ∈ ball := by simpa [ball, Metric.mem_closedBall, dist_eq_norm] using hQ
  have habs := hεuse Q hQb Q₀ hQ₀b (by rwa [dist_eq_norm])
  rw [Real.dist_eq] at habs
  have hQS : Q ∈ S := ⟨hQb, by change d / 2 ≤ |Q.det|; linarith only [(abs_lt.mp habs).1, hdet]⟩
  have hKQ : ‖roughMatCL Q⁻¹‖ ≤ K :=
    (hK₀ ⟨Q, hQS, rfl⟩).trans (le_max_right _ _)
  refine ⟨hu Q hQS, fun x => ?_⟩
  have he : roughMatCL Q⁻¹ (Matrix.toEuclideanLin Q x) = x := by
    change ((Matrix.toLpLin 2 2 Q⁻¹) ∘ₗ (Matrix.toLpLin 2 2 Q)) x = x
    rw [← Matrix.toLpLin_mul, Matrix.nonsing_inv_mul _ (hu Q hQS), Matrix.toLpLin_apply, one_mulVec,
      WithLp.toLp_ofLp]
  have hh := (roughMatCL Q⁻¹).le_opNorm (Matrix.toEuclideanLin Q x)
  rw [he] at hh
  rw [← div_eq_inv_mul, div_le_iff₀ hK]
  exact hh.trans (by rw [mul_comm _ K]; exact mul_le_mul_of_nonneg_right hKQ (norm_nonneg _))

set_option maxHeartbeats 4200000 in
/-- The bad time set for a bounded variational flow is (O(\delta))
on the whole observation interval. The interval subdivision and the
constant are uniform over all matrices satisfying the stated bounds. -/
theorem rough_variational_bad_time_uniform {T B c D : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hc : 0 < c) (hD : 0 ≤ D) (Λ : NNReal) :
    ∃ H : ℝ, 0 < H ∧ ∀ {a b δ : ℝ}, a ≤ b → b - a ≤ T → 0 ≤ δ →
      ∀ (M P R : ℝ → Mat3),
      LipschitzOnWith Λ M (Icc a b) → LipschitzOnWith Λ P (Icc a b) →
      (∀ t ∈ Icc a b, ‖M t‖ ≤ B ∧ ‖P t‖ ≤ B) →
      (∀ t ∈ interior (Icc a b), HasDerivAt M (P t) t) →
      (∀ t ∈ interior (Icc a b), HasDerivAt P (R t * M t) t) →
      (∀ t ∈ Icc a b, (M t)ᵀ * P t = (P t)ᵀ * M t) →
      (∀ t ∈ Icc a b, ((P t)ᵀ * P t + (M t)ᵀ * M t - c ^ 2 • (1 : Mat3)).PosSemidef) →
      (∀ t ∈ Icc a b, ((D - 1) • (1 : Mat3) - R t).PosSemidef) →
      volume {t ∈ Icc a b | ∃ x : Vec3, x ≠ 0 ∧
        ‖Matrix.toEuclideanLin (M t) x‖ ≤ δ * ‖x‖} ≤ ENNReal.ofReal (H * δ) := by
  let A := 3 + D * T
  let U := (1 + A) * B
  let d := c ^ 3 / 20
  have hA : 3 ≤ A := by dsimp [A]; linarith [mul_nonneg hD hT]
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨ε, q, hε, hq, hinv⟩ := rough_chart_uniform_invertibility (B := U) hd
  let K := 4 * (Λ : ℝ) + D * B
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let h := ε / (1 + K)
  have hh : 0 < h := by dsimp [h]; positivity
  let n := ⌊T / h⌋₊ + 1
  let κ := (1 + A ^ 2)⁻¹
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hn : 0 < n := Nat.succ_pos _
  refine ⟨n * 3 * (2 / (q * κ)), by positivity, ?_⟩
  intro a b δ hab hlength hδ M P R hMlip hPlip hnorm hMt hPt hWr hGram hR
  let x (i : Fin n) := min b (a + (i : ℝ) * h)
  let y (i : Fin n) := min b (x i + h)
  have hx (i : Fin n) : x i ∈ Icc a b :=
    ⟨le_min hab (le_add_of_nonneg_right (by positivity)), min_le_left ..⟩
  have hxy (i : Fin n) : x i ≤ y i := le_min (hx i).2 (le_add_of_nonneg_right hh.le)
  have hy (i : Fin n) : y i ∈ Icc a b :=
    ⟨(hx i).1.trans (hxy i), min_le_left ..⟩
  have hsub (i : Fin n) : Icc (x i) (y i) ⊆ Icc a b := Icc_subset_Icc (hx i).1 (hy i).2
  have hcover : Icc a b ⊆ ⋃ i, Icc (x i) (y i) := by
    intro t ht
    let j := ⌊(t - a) / h⌋₊
    have hj : j < n := Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
      ((sub_le_sub_right ht.2 a).trans hlength) hh.le))
    let i : Fin n := ⟨j, hj⟩
    have hleft : a + (j : ℝ) * h ≤ t := by
      have hj' := (le_div_iff₀ hh).1 (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hh.le))
      linarith
    have hright : t ≤ a + (j : ℝ) * h + h := by
      have hj' := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one ((t - a) / h))
      change t - a < ((j : ℝ) + 1) * h at hj'
      linarith
    have hex : x i = a + (j : ℝ) * h := min_eq_right (hleft.trans ht.2)
    exact mem_iUnion.mpr ⟨i, hex.symm ▸ hleft, le_min ht.2 (hex.symm ▸ hright)⟩
  let E (i : Fin n) := {t ∈ Icc (x i) (y i) | ∃ v : Vec3, v ≠ 0 ∧
    ‖Matrix.toEuclideanLin (M t) v‖ ≤ δ * ‖v‖}
  have hvol (i : Fin n) : volume (E i) ≤ 3 * ENNReal.ofReal (2 * (δ / q) / κ) := by
    let s := x i
    obtain ⟨j, hj⟩ := rough_riccati_choose_chart (M s) (P s) hc (hWr _ (hx i)) (hGram _ (hx i))
    let α (t : ℝ) := (j : ℝ) - D * (t - s)
    let Q (t : ℝ) := P t + α t • M t
    have hj3 : (j : ℝ) ≤ 3 := by
      exact_mod_cast (show j.val ≤ 3 by have := j.isLt; omega)
    have hjn : 0 ≤ (j : ℝ) := by positivity
    have hα (t : ℝ) (ht : t ∈ Icc (x i) (y i)) : |α t| ≤ A := by
      have ht' := hsub i ht
      have hs := hx i
      have htt : 0 ≤ t - s := sub_nonneg.mpr ht.1
      have hdt : t - s ≤ T := by dsimp [s]; linarith only [ht'.2, hs.1, hlength]
      have hDt := mul_le_mul_of_nonneg_left hdt hD
      have hDs := mul_nonneg hD htt
      exact abs_le.2 ⟨by dsimp [α, A]; linarith, by dsimp [α, A]; linarith [mul_nonneg hD hT]⟩
    have hQnorm (t : ℝ) (ht : t ∈ Icc (x i) (y i)) : ‖Q t‖ ≤ U := by
      obtain ⟨hm, hp⟩ := hnorm t (hsub i ht)
      have habs := hα t ht
      refine (norm_add_le ..).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have hmul := mul_le_mul habs hm (norm_nonneg _) (by linarith : 0 ≤ A)
      dsimp [U]
      linarith only [hp, hmul, show (1 + A) * B = B + A * B by ring]
    have hleft : s ∈ Icc (x i) (y i) := ⟨le_rfl, hxy i⟩
    have hQs : Q s = P s + (j : ℝ) • M s := by simp [Q, α]
    have hQstep (t : ℝ) (ht : t ∈ Icc (x i) (y i)) : ‖Q t - Q s‖ < ε := by
      have htt : 0 ≤ t - s := sub_nonneg.mpr ht.1
      have hth : t - s ≤ h := by
        have hyh : y i ≤ s + h := min_le_right .. 
        linarith [ht.2]
      have hm := hMlip.dist_le_mul t (hsub i ht) s (hx i)
      have hp := hPlip.dist_le_mul t (hsub i ht) s (hx i)
      rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg htt] at hm hp
      have he : Q t - Q s = (P t - P s) + (j : ℝ) • (M t - M s) +
          (-(D * (t - s))) • M t := by
        rw [hQs]
        dsimp [Q, α]
        simp only [sub_smul, smul_sub, neg_smul]
        abel
      rw [he]
      have hnrm := (norm_add_le ((P t - P s) + (j : ℝ) • (M t - M s))
          ((-(D * (t - s))) • M t)).trans
        (add_le_add_left (norm_add_le (P t - P s) ((j : ℝ) • (M t - M s))) _)
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hjn, abs_neg,
        abs_of_nonneg (mul_nonneg hD htt)] at hnrm
      have hjm := mul_le_mul hj3 hm (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
      have hbm := mul_le_mul_of_nonneg_left (hnorm t (hsub i ht)).1 (mul_nonneg hD htt)
      have hstep : K * h < ε := by
        dsimp [h]
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 1 + K)]
        nlinarith only [hε]
      have htK := mul_le_mul_of_nonneg_left hth hK
      dsimp [K] at htK
      have jEq : (4 * (Λ : ℝ) + D * B) * (t - s) =
          Λ * (t - s) + 3 * (Λ * (t - s)) + (D * (t - s)) * B := by ring
      rw [jEq] at htK
      linarith only [hnrm, hp, hjm, hbm, htK, hstep]
    have hunit (t : ℝ) (ht : t ∈ Icc (x i) (y i)) :=
      hinv (Q s) (Q t) (hQnorm s hleft) (hQnorm t ht) (by rw [hQs]; exact hj) (hQstep t ht)
    refine rough_riccati_chart_bad_time M P R α hκ hδ hq
      (hMlip.continuousOn.mono (hsub i)) (hPlip.continuousOn.mono (hsub i)) ?_
      (fun t ht => hMt t (interior_mono (hsub i) ht))
      (fun t ht => hPt t (interior_mono (hsub i) ht)) ?_
      (fun t ht => hWr t (hsub i ht)) (fun t ht => hR t (hsub i ht)) ?_
      (fun t ht => (hunit t ht).1) (fun t ht => (hunit t ht).2)
    · dsimp [α]
      fun_prop
    · intro t _
      have hw := (hasDerivAt_const t D).mul ((hasDerivAt_id t).sub (hasDerivAt_const t s))
      have hv := (hasDerivAt_const t (j : ℝ)).sub hw
      convert hv using 1
      · rfl
      · simp
    · intro t ht
      change (1 + A ^ 2)⁻¹ ≤ (1 + α t ^ 2)⁻¹
      have hh' : α t ^ 2 ≤ A ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hα t ht) 2
      exact inv_anti₀ (by positivity) (by linarith only [hh'])
  have hset : {t ∈ Icc a b | ∃ x : Vec3, x ≠ 0 ∧
      ‖Matrix.toEuclideanLin (M t) x‖ ≤ δ * ‖x‖} ⊆ ⋃ i, E i := by
    rintro t ⟨ht, hx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ht)
    exact mem_iUnion.mpr ⟨i, hi, hx⟩
  refine ((measure_mono hset).trans (measure_iUnion_fintype_le volume E)).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, (3 : ℝ≥0∞) * ENNReal.ofReal (2 * (δ / q) / κ) :=
      Finset.sum_le_sum fun i _ => hvol i
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat, ← mul_assoc,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- The variational Wronskian is preserved on each smooth time leg.
At fixed translations the two variational matrices themselves agree,
so the same identity propagates across the pin. -/
theorem rough_variational_wronskian {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (M P R : ℝ → Mat3)
    (hM : ∀ t ∈ Icc a b, HasDerivWithinAt M (P t) (Icc a b) t)
    (hP : ∀ t ∈ Icc a b, HasDerivWithinAt P (R t * M t) (Icc a b) t)
    (hR : ∀ t ∈ Icc a b, (R t)ᵀ = R t)
    (hW₀ : (M t₀)ᵀ * P t₀ = (P t₀)ᵀ * M t₀) :
    ∀ t ∈ Icc a b, (M t)ᵀ * P t = (P t)ᵀ * M t := by
  intro t ht
  by_cases hab : a < b
  · let W (s : ℝ) := (M s)ᵀ * P s - (P s)ᵀ * M s
    let tr : Mat3 →L[ℝ] Mat3 :=
      LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap
    have htr (A : Mat3) : tr A = Aᵀ := rfl
    have hder (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt W 0 (Icc a b) s := by
      have hMd := tr.hasFDerivAt.comp_hasDerivWithinAt s (hM s hs)
      have hPd := tr.hasFDerivAt.comp_hasDerivWithinAt s (hP s hs)
      have hMd' : HasDerivWithinAt (fun u => (M u)ᵀ) (P s)ᵀ (Icc a b) s := by
        simpa only [Function.comp_def, htr] using hMd
      have hPd' : HasDerivWithinAt (fun u => (P u)ᵀ) (R s * M s)ᵀ (Icc a b) s := by
        simpa only [Function.comp_def, htr] using hPd
      have hh := (hMd'.mul (hP s hs)).sub (hPd'.mul (hM s hs))
      convert hh using 1
      rw [Matrix.transpose_mul, hR s hs, mul_assoc]
      abel
    have he := (convex_Icc a b).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hder s hs).differentiableWithinAt)
      (fun s hs => by rw [(hder s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab _ hs),
        ContinuousLinearMap.toSpanSingleton_zero]) ht ht₀
    have he₀ : W t₀ = 0 := sub_eq_zero.mpr hW₀
    exact sub_eq_zero.mp (he.trans he₀)
  · have h : t = t₀ := by linarith [ht.1, ht.2, ht₀.1, ht₀.2]
    simpa only [h] using hW₀

set_option maxHeartbeats 2600000 in
/-- The square norm of the two variational coordinates stays comparable
to its initial value, including when the observation time precedes the pin. -/
theorem rough_variational_energy {a b t₀ C : ℝ} (hC : 0 ≤ C) (ht₀ : t₀ ∈ Icc a b)
    (M P R : ℝ → Mat3)
    (hM : ContinuousOn M (Icc a b)) (hP : ContinuousOn P (Icc a b))
    (hMt : ∀ t ∈ interior (Icc a b), HasDerivAt M (P t) t)
    (hPt : ∀ t ∈ interior (Icc a b), HasDerivAt P (R t * M t) t)
    (hR : ∀ t ∈ Icc a b, ∀ x : Vec3, ‖Matrix.toEuclideanLin (R t) x‖ ≤ C * ‖x‖)
    (M₀ : M t₀ = 0) (P₀ : P t₀ = 1)
    (t : ℝ) (ht : t ∈ Icc a b) (x : Vec3) :
    Real.exp (-(1 + C) * |t - t₀|) * ‖x‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin (M t) x‖ ^ 2 + ‖Matrix.toEuclideanLin (P t) x‖ ^ 2 ∧
    ‖Matrix.toEuclideanLin (M t) x‖ ^ 2 + ‖Matrix.toEuclideanLin (P t) x‖ ^ 2 ≤
      Real.exp ((1 + C) * |t - t₀|) * ‖x‖ ^ 2 := by
  let F (s : ℝ) := Matrix.toEuclideanLin (M s) x
  let G (s : ℝ) := Matrix.toEuclideanLin (P s) x
  let e (s : ℝ) := ‖F s‖ ^ 2 + ‖G s‖ ^ 2
  let L := 1 + C
  let ev : Mat3 →L[ℝ] Vec3 := LinearMap.toContinuousLinearMap
    { toFun := fun A => Matrix.toEuclideanLin A x
      map_add' := fun _ _ => by rw [map_add, LinearMap.add_apply]
      map_smul' := fun _ _ => by rw [map_smul, LinearMap.smul_apply]; rfl }
  have hFc : ContinuousOn F (Icc a b) := ev.continuous.comp_continuousOn hM
  have hGc : ContinuousOn G (Icc a b) := ev.continuous.comp_continuousOn hP
  have hec : ContinuousOn e (Icc a b) := (hFc.norm.pow 2).add (hGc.norm.pow 2)
  have he₀ : e t₀ = ‖x‖ ^ 2 := by
    dsimp [e, F, G]
    rw [M₀, P₀]
    change ‖Matrix.toLpLin 2 2 (0 : Mat3) x‖ ^ 2 + ‖Matrix.toLpLin 2 2 (1 : Mat3) x‖ ^ 2 = _
    simp only [Matrix.toLpLin_apply, Matrix.zero_mulVec, one_mulVec, WithLp.toLp_zero,
      WithLp.toLp_ofLp, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  let J (s : ℝ) := Matrix.toEuclideanLin (R s) (F s)
  let ed (s : ℝ) := 2 * ⟪F s, G s⟫_ℝ + 2 * ⟪G s, J s⟫_ℝ
  have hed (s : ℝ) (hs : s ∈ interior (Icc a b)) : HasDerivAt e (ed s) s := by
    have hm : HasDerivAt F (G s) s := ev.hasFDerivAt.comp_hasDerivAt s (hMt s hs)
    have hp : HasDerivAt G (J s) s := by
      have hh := ev.hasFDerivAt.comp_hasDerivAt s (hPt s hs)
      change HasDerivAt G (Matrix.toLpLin 2 2 (R s * M s) x) s at hh
      rw [Matrix.toLpLin_mul, LinearMap.comp_apply] at hh
      change HasDerivAt G ((Matrix.toLpLin 2 2 (R s)) ((Matrix.toLpLin 2 2 (M s)) x)) s
      exact hh
    convert hm.norm_sq.add hp.norm_sq using 1 <;> simp [ed, real_inner_comm]
  have hedb (s : ℝ) (hs : s ∈ interior (Icc a b)) : |ed s| ≤ L * e s := by
    have h₁ := abs_real_inner_le_norm (F s) (G s)
    have h₂ := abs_real_inner_le_norm (G s) (J s)
    have hj : ‖J s‖ ≤ C * ‖F s‖ := hR s (interior_subset hs) (F s)
    have hmul := mul_le_mul_of_nonneg_left hj (norm_nonneg (G s))
    have hsquare := sq_nonneg (‖F s‖ - ‖G s‖)
    have hscaled := mul_nonneg hC hsquare
    dsimp [ed, L, e]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith only [h₁, h₂, hmul, hsquare, hscaled]
  let f (s : ℝ) := Real.exp (L * s) * e s
  let g (s : ℝ) := Real.exp (-L * s) * e s
  have fd (s : ℝ) (hs : s ∈ interior (Icc a b)) :
      HasDerivAt f (Real.exp (L * s) * (L * e s + ed s)) s := by
    have hh := (((hasDerivAt_id s).const_mul L).exp).mul (hed s hs)
    convert hh using 1
    · rfl
    · simp only [id_eq]; ring
  have gd (s : ℝ) (hs : s ∈ interior (Icc a b)) :
      HasDerivAt g (Real.exp (-L * s) * (-L * e s + ed s)) s := by
    have hh := (((hasDerivAt_id s).const_mul (-L)).exp).mul (hed s hs)
    convert hh using 1
    · rfl
    · simp only [id_eq]; ring
  have hfmono : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hec)
      (fun s hs => (fd s hs).differentiableAt.differentiableWithinAt)
    intro s hs
    change 0 ≤ deriv f s
    rw [(fd s hs).deriv]
    exact mul_nonneg (Real.exp_nonneg _) (by linarith only [(abs_le.mp (hedb s hs)).1])
  have hgmono : AntitoneOn g (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hec)
      (fun s hs => (gd s hs).differentiableAt.differentiableWithinAt)
    intro s hs
    change deriv g s ≤ 0
    rw [(gd s hs).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
      (by linarith only [(abs_le.mp (hedb s hs)).2])
  change Real.exp (-L * |t - t₀|) * ‖x‖ ^ 2 ≤ e t ∧ e t ≤ Real.exp (L * |t - t₀|) * ‖x‖ ^ 2
  rw [← he₀]
  rcases le_total t₀ t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    constructor
    · have hf := hfmono ht₀ ht h
      change Real.exp (L * t₀) * e t₀ ≤ Real.exp (L * t) * e t at hf
      apply le_of_mul_le_mul_left _ (Real.exp_pos (L * t))
      rw [← mul_assoc, ← Real.exp_add, show L * t + -L * (t - t₀) = L * t₀ by ring]
      exact hf
    · have hg := hgmono ht₀ ht h
      change Real.exp (-L * t) * e t ≤ Real.exp (-L * t₀) * e t₀ at hg
      apply le_of_mul_le_mul_left _ (Real.exp_pos (-L * t))
      rw [← mul_assoc, ← Real.exp_add, show -L * t + L * (t - t₀) = -L * t₀ by ring]
      exact hg
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    constructor
    · have hg := hgmono ht ht₀ h
      change Real.exp (-L * t₀) * e t₀ ≤ Real.exp (-L * t) * e t at hg
      apply le_of_mul_le_mul_left _ (Real.exp_pos (-L * t))
      rw [← mul_assoc, ← Real.exp_add, show -L * t + -L * (t₀ - t) = -L * t₀ by ring]
      exact hg
    · have hf := hfmono ht ht₀ h
      change Real.exp (L * t) * e t ≤ Real.exp (L * t₀) * e t₀ at hf
      apply le_of_mul_le_mul_left _ (Real.exp_pos (L * t))
      rw [← mul_assoc, ← Real.exp_add, show L * t + L * (t₀ - t) = L * t₀ by ring]
      exact hf

private theorem roughGram_quad (A : Mat3) (x : Vec3) :
    roughQuad x (Aᵀ * A) = ‖Matrix.toEuclideanLin A x‖ ^ 2 := by
  change ⟪x, Matrix.toLpLin 2 2 (Aᵀ * A) x⟫_ℝ = _
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, star_trivial]
  rw [dotProduct_comm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Lower energy for the first-order system is exactly the Gram
lower bound needed to choose the Riccati charts. -/
theorem rough_variational_gram_of_energy (M P : Mat3) {c : ℝ}
    (henergy : ∀ x : Vec3, c ^ 2 * ‖x‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin M x‖ ^ 2 + ‖Matrix.toEuclideanLin P x‖ ^ 2) :
    (Pᵀ * P + Mᵀ * M - c ^ 2 • (1 : Mat3)).PosSemidef := by
  let A := Pᵀ * P + Mᵀ * M - c ^ 2 • (1 : Mat3)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · change Aᴴ = A
    simp [A, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  · intro v
    let x : Vec3 := WithLp.toLp 2 v
    have he : roughQuad x A = ‖Matrix.toEuclideanLin M x‖ ^ 2 +
        ‖Matrix.toEuclideanLin P x‖ ^ 2 - c ^ 2 * ‖x‖ ^ 2 := by
      dsimp only [A]
      rw [map_sub, map_add, map_smul, roughQuad_one, roughGram_quad, roughGram_quad, smul_eq_mul,
        add_comm]
    have hp : 0 ≤ roughQuad x A := he.symm ▸ sub_nonneg.mpr (henergy x)
    change 0 ≤ ⟪x, Matrix.toEuclideanLin A x⟫_ℝ at hp
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hp
    exact hp

set_option maxHeartbeats 1900000 in
/-- Bad-time estimate for the initial-value variational system on a
smooth segment. The Gram and Wronskian conditions are consequences
of the equations and the normalized initial data. -/
theorem rough_variational_bad_time_of_ode {T B C : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (Λ : NNReal) :
    ∃ H : ℝ, 0 < H ∧ ∀ {a b t₀ δ : ℝ}, a ≤ b → b - a ≤ T → t₀ ∈ Icc a b → 0 ≤ δ →
      ∀ (M P R : ℝ → Mat3),
      LipschitzOnWith Λ M (Icc a b) → LipschitzOnWith Λ P (Icc a b) →
      (∀ t ∈ Icc a b, ‖M t‖ ≤ B ∧ ‖P t‖ ≤ B) →
      (∀ t ∈ Icc a b, HasDerivWithinAt M (P t) (Icc a b) t) →
      (∀ t ∈ Icc a b, HasDerivWithinAt P (R t * M t) (Icc a b) t) →
      (∀ t ∈ Icc a b, (R t)ᵀ = R t ∧
        ∀ x : Vec3, ‖Matrix.toEuclideanLin (R t) x‖ ≤ C * ‖x‖) →
      M t₀ = 0 → P t₀ = 1 →
      volume {t ∈ Icc a b | ∃ x : Vec3, x ≠ 0 ∧
        ‖Matrix.toEuclideanLin (M t) x‖ ≤ δ * ‖x‖} ≤ ENNReal.ofReal (H * δ) := by
  let c := Real.exp (-(1 + C) * T / 2)
  have hc : 0 < c := Real.exp_pos _
  have hc₂ : c ^ 2 = Real.exp (-(1 + C) * T) := by
    dsimp [c]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  obtain ⟨H, hH, huse⟩ := rough_variational_bad_time_uniform hT hB hc
    (show 0 ≤ 1 + C by positivity) Λ
  refine ⟨H, hH, ?_⟩
  intro a b t₀ δ hab hlen ht₀ hδ M P R hM hP hbnd hMw hPw hR hM₀ hP₀
  have hMt (t : ℝ) (ht : t ∈ interior (Icc a b)) : HasDerivAt M (P t) t :=
    (hMw t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  have hPt (t : ℝ) (ht : t ∈ interior (Icc a b)) : HasDerivAt P (R t * M t) t :=
    (hPw t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  have hWr := rough_variational_wronskian ht₀ M P R hMw hPw (fun t ht => (hR t ht).1)
    (by rw [hM₀, Matrix.transpose_zero, zero_mul, mul_zero])
  refine huse hab hlen hδ M P R hM hP hbnd hMt hPt hWr ?_ ?_
  · intro t ht
    apply rough_variational_gram_of_energy
    intro x
    have henergy := (rough_variational_energy hC ht₀ M P R hM.continuousOn hP.continuousOn hMt hPt
      (fun t ht => (hR t ht).2) hM₀ hP₀ t ht x).1
    have hdist : |t - t₀| ≤ T := abs_le.mpr ⟨
      by linarith only [ht.1, ht₀.2, hlen], by linarith only [ht.2, ht₀.1, hlen]⟩
    rw [hc₂]
    exact (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hdist (show
        0 ≤ 1 + C by positivity)])) (sq_nonneg _)).trans henergy
  · intro t ht
    rw [add_sub_cancel_left]
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · change (C • (1 : Mat3) - R t)ᴴ = _
      rw [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_smul,
        Matrix.transpose_one, (hR t ht).1]
    · intro v
      let x : Vec3 := WithLp.toLp 2 v
      have hh := (real_inner_le_norm x (Matrix.toEuclideanLin (R t) x)).trans
        (mul_le_mul_of_nonneg_left ((hR t ht).2 x) (norm_nonneg _))
      have he : roughQuad x (C • (1 : Mat3) - R t) =
          C * ‖x‖ ^ 2 - ⟪x, Matrix.toEuclideanLin (R t) x⟫_ℝ := by
        rw [map_sub, map_smul, roughQuad_one, smul_eq_mul]
        rfl
      have hp : 0 ≤ roughQuad x (C • (1 : Mat3) - R t) := by
        rw [he]
        nlinarith only [hh]
      change 0 ≤ ⟪x, Matrix.toEuclideanLin (C • (1 : Mat3) - R t) x⟫_ℝ at hp
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hp
      exact hp

end CoulombR3.Section2
