import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Proposition `p:rough`, the variational cut

Across four outward edges the phase-space Jacobian is `|det M|`, where the
blocks `(M, P)` solve `M' = P`, `P' = R M` with `R = ∇E` symmetric. The
Wronskian `Mᵀ P - Pᵀ M` is therefore constant. On a short time interval the
symmetric Riccati matrix `S = M Q⁻¹` satisfies
`S' ≥ (I - α S)² + S² ≥ (1 + α²)⁻¹ I`, which is the eigenvalue speed used to
bound the times at which `σ_min(M) ≤ δ`.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace CoulombR3
namespace Section2

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Formal derivative of `Mᵀ P - Pᵀ M` when `M' = P`, `P' = R M` and `Rᵀ = R`. -/
theorem wronskian_deriv_zero (M P R : Matrix n n ℝ) (hR : Rᵀ = R) :
    Pᵀ * P + Mᵀ * (R * M) - ((R * M)ᵀ * M + Pᵀ * P) = 0 := by
  rw [transpose_mul, hR, mul_assoc]
  exact sub_eq_zero.mpr (add_comm _ _)

lemma hermitian_sq_form (B : Matrix n n ℝ) (hB : B.IsHermitian) (x : n → ℝ) :
    x ⬝ᵥ (B *ᵥ (B *ᵥ x)) = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
  have hT : Bᵀ = B := by
    rw [← conjTranspose_eq_transpose_of_trivial B, hB.eq]
  rw [dotProduct_mulVec, (mulVec_transpose B x).symm, hT]

/-- For a real symmetric matrix `S`,
`(I - α S)² + S² ≥ (1 + α²)⁻¹ I` in the Loewner order. -/
theorem riccati_square_lower (S : Matrix n n ℝ) (α : ℝ) (hS : S.IsHermitian) :
    ((1 - α • S) ^ 2 + S ^ 2 - (1 + α ^ 2)⁻¹ • (1 : Matrix n n ℝ)).PosSemidef := by
  let B : Matrix n n ℝ := 1 - α • S
  have hα : IsSelfAdjoint α := star_trivial α
  have hinv : IsSelfAdjoint ((1 + α ^ 2)⁻¹) := star_trivial _
  have hB : B.IsHermitian := (isHermitian_one.sub (hS.smul hα))
  have hH : (B ^ 2 + S ^ 2 - (1 + α ^ 2)⁻¹ • (1 : Matrix n n ℝ)).IsHermitian :=
    ((hB.pow 2).add (hS.pow 2)).sub (isHermitian_one.smul hinv)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  have hBy : B *ᵥ x = x - α • (S *ᵥ x) := by
    simp [B, sub_mulVec, smul_mulVec, one_mulVec]
  have hform : x ⬝ᵥ ((B ^ 2 + S ^ 2) *ᵥ x) =
      (B *ᵥ x) ⬝ᵥ (B *ᵥ x) + (S *ᵥ x) ⬝ᵥ (S *ᵥ x) := by
    rw [add_mulVec, dotProduct_add, pow_two, (mulVec_mulVec x B B).symm,
      hermitian_sq_form B hB, pow_two, (mulVec_mulVec x S S).symm, hermitian_sq_form S hS]
  let y : n → ℝ := S *ᵥ x
  let β : ℝ := 1 + α ^ 2
  have hBnorm : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) =
      x ⬝ᵥ x - 2 * α * (x ⬝ᵥ y) + α ^ 2 * (y ⬝ᵥ y) := by
    rw [hBy]
    simp only [y, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (α • (S *ᵥ x)) x]
    ring
  have hgap : β * (x ⬝ᵥ ((B ^ 2 + S ^ 2) *ᵥ x)) - x ⬝ᵥ x =
      (α • x - β • y) ⬝ᵥ (α • x - β • y) := by
    rw [hform, hBnorm]
    simp only [y, β, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (S *ᵥ x) x]
    ring
  have hsq : 0 ≤ (α • x - β • y) ⬝ᵥ (α • x - β • y) := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hβ : 0 < β := by
    unfold β
    nlinarith
  have hlower : (1 + α ^ 2)⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((B ^ 2 + S ^ 2) *ᵥ x) := by
    have hnonneg : 0 ≤ β * (x ⬝ᵥ ((B ^ 2 + S ^ 2) *ᵥ x)) - x ⬝ᵥ x := by
      rw [hgap]
      exact hsq
    have hmul : x ⬝ᵥ x ≤ β * (x ⬝ᵥ ((B ^ 2 + S ^ 2) *ᵥ x)) := by
      linarith
    have hmul' : x ⬝ᵥ x ≤ x ⬝ᵥ ((B ^ 2 + S ^ 2) *ᵥ x) * β := by
      rw [mul_comm]
      exact hmul
    have hdiv : (x ⬝ᵥ x) / β ≤ x ⬝ᵥ ((B ^ 2 + S ^ 2) *ᵥ x) :=
      (div_le_iff₀ hβ).mpr hmul'
    simpa [β, div_eq_mul_inv, mul_comm] using hdiv
  have hdiff : x ⬝ᵥ ((B ^ 2 + S ^ 2 - (1 + α ^ 2)⁻¹ • 1) *ᵥ x) =
      x ⬝ᵥ ((B ^ 2 + S ^ 2) *ᵥ x) - (1 + α ^ 2)⁻¹ * (x ⬝ᵥ x) := by
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have hgoal : 0 ≤ x ⬝ᵥ ((B ^ 2 + S ^ 2 - (1 + α ^ 2)⁻¹ • 1) *ᵥ x) := by
    rw [hdiff]
    linarith
  simpa [star_trivial, B] using hgoal

/-- If `R ≤ (D - 1) I`, a symmetric congruence preserves the gap
`S (D I - R) S ≥ S²`. -/
theorem riccati_field_gap {D : ℝ} {R S : Matrix n n ℝ}
    (hR : ((D - 1) • (1 : Matrix n n ℝ) - R).PosSemidef) (hS : S.IsHermitian) :
    (S * ((D • 1) - R) * S - S * S).PosSemidef := by
  let C : Matrix n n ℝ := (D - 1) • 1 - R
  have hcoef : (1 : ℝ) + (D - 1) = D := by ring
  have hone : (1 : ℝ) • (1 : Matrix n n ℝ) + (D - 1) • 1 = D • 1 := by
    rw [← add_smul, hcoef]
  have hI : (1 : Matrix n n ℝ) = (1 : ℝ) • (1 : Matrix n n ℝ) := (one_smul ℝ _).symm
  have hsplit : (D • (1 : Matrix n n ℝ)) - R = 1 + C := by
    unfold C
    calc
      D • (1 : Matrix n n ℝ) - R
          = ((1 : ℝ) • 1 + (D - 1) • 1) - R := by rw [← hone]
      _ = (1 : Matrix n n ℝ) + (D - 1) • 1 - R := by rw [← hI]
      _ = (1 : Matrix n n ℝ) + ((D - 1) • 1 - R) := by rw [add_sub_assoc]
  have hre : S * ((D • 1) - R) * S - S * S = S * C * S := by
    rw [hsplit, mul_add, mul_one, add_mul]
    exact add_sub_cancel_left _ _
  have hcong : (Sᴴ * C * S).PosSemidef := hR.conjTranspose_mul_mul_same S
  rw [hS.eq] at hcong
  simpa [hre] using hcong

end Section2
end CoulombR3
