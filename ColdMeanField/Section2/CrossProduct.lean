import Mathlib

/-!
# Section 2: Auxiliary Lemma (Cross-Product Identity)

Formalizes the unnumbered auxiliary lemma in Section 2:
For the standard basis `e₁, e₂, e₃` of `ℝ³` and `J_ℓ v = e_ℓ × v`, every real symmetric `3 × 3`
matrix `M` satisfies
`∑_{ℓ=1}^3 J_ℓᵀ M J_ℓ = (tr M) I - M`.

Also provides the block-diagonal lift to `Fin N × Fin 3` used to prove the Hessian upper bound
`H_N ≤ 3 R⁻³ I` in Lemma 2.1.
-/

open scoped BigOperators Matrix

namespace ColdMeanField

/-- The skew-symmetric cross-product matrices `J_ℓ` (`ℓ : Fin 3`) representing `v ↦ e_ℓ × v`. -/
def crossMat : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => ![![0, 0, 0], ![0, 0, -1], ![0, 1, 0]]
  | 1 => ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]]
  | 2 => ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]

/-- Each `J_ℓ` is skew-symmetric: `J_ℓᵀ = -J_ℓ`. -/
lemma crossMat_transpose (ℓ : Fin 3) : (crossMat ℓ)ᵀ = -crossMat ℓ := by
  ext i j
  change crossMat ℓ j i = -crossMat ℓ i j
  fin_cases ℓ <;> fin_cases i <;> fin_cases j <;> simp [crossMat]

/-- **Auxiliary Lemma (Cross-product identity)**:
For every real symmetric `3 × 3` matrix `M`,
`∑_{ℓ=0}^2 J_ℓᵀ M J_ℓ = (tr M) I - M`. -/
lemma cross_product_identity (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsSymm) :
    ∑ ℓ : Fin 3, (crossMat ℓ)ᵀ * M * crossMat ℓ =
      (Matrix.trace M) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M := by
  have hsym : ∀ i j : Fin 3, M j i = M i j := fun i j => by
    have := congrFun (congrFun hM i) j
    simpa [Matrix.transpose_apply] using this
  ext i j
  simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.trace, Matrix.diag, smul_eq_mul,
    Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [crossMat, hsym 1 0, hsym 2 0, hsym 2 1] <;> ring

/-- Block-diagonal lift `𝕁_ℓ` acting by `J_ℓ` on each particle's `ℝ³` block. -/
def blockCrossMat (N : ℕ) (ℓ : Fin 3) : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ :=
  Matrix.of fun p q => if p.1 = q.1 then crossMat ℓ p.2 q.2 else 0

lemma blockCrossMat_transpose (N : ℕ) (ℓ : Fin 3) :
    (blockCrossMat N ℓ)ᵀ = -blockCrossMat N ℓ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.transpose_apply, Matrix.neg_apply, blockCrossMat, Matrix.of_apply]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte]
    have := congrFun (congrFun (crossMat_transpose ℓ) a) b
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

/-- Blockwise cross-product identity for a symmetric `3N × 3N` block matrix `H` whose `(i, j)`
block is `M_{ij}` with `M_{ij}ᵀ = M_{ij}`:
the `(i, j)` block of `∑_ℓ 𝕁_ℓᵀ H 𝕁_ℓ` is `(tr M_{ij}) I - M_{ij}`. -/
lemma block_cross_product_identity {N : ℕ}
    (H : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ)
    (hblockSym : ∀ i j : Fin N, ∀ a b : Fin 3, H (i, b) (j, a) = H (i, a) (j, b)) :
    ∑ ℓ : Fin 3, (blockCrossMat N ℓ)ᵀ * H * blockCrossMat N ℓ =
      Matrix.of fun p q =>
        (if p.2 = q.2 then ∑ c : Fin 3, H (p.1, c) (q.1, c) else 0) - H p q := by
  ext ⟨i, a⟩ ⟨j, b⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun u v => H (i, u) (j, v)
  have hMsym : M.IsSymm := by
    ext u v
    simpa [M, Matrix.transpose_apply] using hblockSym i j u v
  have h3 := congrFun (congrFun (cross_product_identity M hMsym) a) b
  simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.trace, Matrix.diag, smul_eq_mul, mul_ite, mul_one, mul_zero, M, Matrix.of_apply] at h3
  change (∑ ℓ : Fin 3, ((blockCrossMat N ℓ)ᵀ * H * blockCrossMat N ℓ) (i, a) (j, b)) =
    (if a = b then ∑ c : Fin 3, H (i, c) (j, c) else 0) - H (i, a) (j, b)
  rw [← h3]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockCrossMat, Matrix.of_apply,
    Fintype.sum_prod_type]
  have hinner : ∀ k : Fin N, ∀ c : Fin 3,
      (∑ x : Fin N, ∑ d : Fin 3,
          (if x = i then crossMat ℓ d a else 0) * H (x, d) (k, c)) =
        ∑ d : Fin 3, crossMat ℓ d a * H (i, d) (k, c) := by
    intro k c
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hxi
      simp [hxi]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hinner]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

end ColdMeanField
