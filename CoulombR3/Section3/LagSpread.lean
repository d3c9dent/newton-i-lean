import Mathlib
import CoulombR3.Section3.Velocity

/-!
# Sections 3.14–3.15: Cycle Lag Integral and Two Large Weights (`s:lag`, `s:spread`)

Formalizes Lemma 3.18 (`l:lag`) and Proposition 3.19 (`p:twolarge`)
(`Coulomb_R3_readable.tex`, lines 4272–4388):
- `lag_step1_factor_identity`: exact algebraic identity from Step 1 of Lemma `l:lag`:
  `((max q_i q_{i+1} / Q)^3 * (q_i * q_{i+1})⁻¹) / d_i^3 = (q_i^2 * q_{i+1}^2) / (Q^3 * (d_i * min q_i q_{i+1})^3)`.
- `lag_step2_time_integral`: Step 2 of Lemma `l:lag` — for `D₁, u, v > 0`, the upper bound
  on the truncated/improper integral `u^2 * v * ∫_0^R (D₁ u + d v)^{-3} dd ≤ 1 / (2 D₁^2)`.
- `proposition_3_19_twolarge_rank1` & `proposition_3_19_twolarge_rank2` (`p:twolarge`):
  combining `(eq:spreadtwo)` with Step 1 `Λ_A` in both rank-one (`N^{-M - b'}`) and
  two-large-weights (`N^{-M - μ₁ + δ_A}`) regimes satisfies `(eq:targetcost)`.
-/

open scoped BigOperators Classical

namespace CoulombR3
namespace Section3

/-! ### Part 1: Lemma `l:lag` (Section 3.14) -/

/-- Step 1 of Lemma `l:lag`:
for positive speeds `q₁, q₂, Q > 0` and positive time gap `d > 0`,
`((max q₁ q₂ / Q)^3 / (q₁ * q₂ * d^3)) * (q₁ * q₂)^2` cancels to
`(q₁^2 * q₂^2) / (Q^3 * (d * min q₁ q₂)^3)` via `min q₁ q₂ * max q₁ q₂ = q₁ * q₂`. -/
theorem lag_step1_factor_identity {q₁ q₂ Q d : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hQ : 0 < Q) (hd : 0 < d) :
    (max q₁ q₂ / Q) ^ 3 / (q₁ * q₂ * d ^ 3) =
      (q₁ ^ 2 * q₂ ^ 2) / (Q ^ 3 * (d * min q₁ q₂) ^ 3) := by
  have hmin_pos : 0 < min q₁ q₂ := lt_min hq₁ hq₂
  have hminmax : min q₁ q₂ * max q₁ q₂ = q₁ * q₂ := min_mul_max q₁ q₂
  have hcube : (min q₁ q₂) ^ 3 * (max q₁ q₂) ^ 3 = q₁ ^ 3 * q₂ ^ 3 := by
    calc (min q₁ q₂) ^ 3 * (max q₁ q₂) ^ 3
        = (min q₁ q₂ * max q₁ q₂) ^ 3 := (mul_pow _ _ 3).symm
      _ = (q₁ * q₂) ^ 3 := by rw [hminmax]
      _ = q₁ ^ 3 * q₂ ^ 3 := mul_pow _ _ 3
  field_simp [ne_of_gt hq₁, ne_of_gt hq₂, ne_of_gt hQ, ne_of_gt hd, ne_of_gt hmin_pos]
  nlinarith [hcube]

/-- Step 2 of Lemma `l:lag`:
for `D₁, u, v > 0` and any `R ≥ 0`, the exact antiderivative
`-(1 / (2 v)) * (D₁ u + d v)^{-2}` gives
`u^2 * v * ∫ d in (0 : ℝ)..R, (D₁ * u + d * v) ^ (-3 : ℝ) ≤ 1 / (2 * D₁ ^ 2)`. -/
theorem lag_step2_time_integral {D₁ u v R : ℝ}
    (hD : 0 < D₁) (hu : 0 < u) (hv : 0 < v) (hR : 0 ≤ R) :
    u ^ 2 * v * (∫ d in (0 : ℝ)..R, (D₁ * u + d * v) ^ (-3 : ℤ)) ≤ 1 / (2 * D₁ ^ 2) := by
  let F : ℝ → ℝ := fun d => -1 / (2 * v * (D₁ * u + d * v) ^ 2)
  have hpos : ∀ d ∈ Set.uIcc (0 : ℝ) R, 0 < D₁ * u + d * v := by
    intro d hd
    rw [Set.uIcc_of_le hR] at hd
    have hdu : 0 < D₁ * u := mul_pos hD hu
    have hdv : 0 ≤ d * v := mul_nonneg hd.1 (le_of_lt hv)
    linarith
  have hderiv : ∀ d ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt F ((D₁ * u + d * v) ^ (-3 : ℤ)) d := by
    intro d hd
    have hne : D₁ * u + d * v ≠ 0 := ne_of_gt (hpos d hd)
    have hinner : HasDerivAt (fun x => D₁ * u + x * v) v d := by
      simpa using ((hasDerivAt_id d).mul_const v).const_add (D₁ * u)
    have hsq : HasDerivAt (fun x => (D₁ * u + x * v) ^ 2) (2 * (D₁ * u + d * v) * v) d := by
      have h := hinner.pow 2
      convert h using 1; ring
    have hden : HasDerivAt (fun x => 2 * v * (D₁ * u + x * v) ^ 2)
        (2 * v * (2 * (D₁ * u + d * v) * v)) d := hsq.const_mul (2 * v)
    have hden_ne : 2 * v * (D₁ * u + d * v) ^ 2 ≠ 0 := by positivity
    have hinv := hden.inv hden_ne
    have hF : HasDerivAt (fun x => (-1 : ℝ) * (2 * v * (D₁ * u + x * v) ^ 2)⁻¹)
        ((-1 : ℝ) * (-(2 * v * (2 * (D₁ * u + d * v) * v)) / (2 * v * (D₁ * u + d * v) ^ 2) ^ 2)) d :=
      hinv.const_mul (-1 : ℝ)
    convert hF using 1
    · ext x; simp only [F, div_eq_mul_inv]
    · rw [zpow_neg, zpow_ofNat]
      field_simp [ne_of_gt hv, hne]
  have hint : IntervalIntegrable (fun d => (D₁ * u + d * v) ^ (-3 : ℤ)) MeasureTheory.volume 0 R := by
    refine ContinuousOn.intervalIntegrable ?_
    intro d hd
    have hne : D₁ * u + d * v ≠ 0 := ne_of_gt (hpos d hd)
    exact ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).zpow₀ (-3)
      (Or.inl hne)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hFR : F R ≤ 0 := by
    simp only [F]
    have hposR : 0 < 2 * v * (D₁ * u + R * v) ^ 2 := by
      have : 0 < D₁ * u + R * v := hpos R (by rw [Set.uIcc_of_le hR]; exact ⟨hR, le_rfl⟩)
      positivity
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hposR)
  have hF0 : -F 0 = 1 / (2 * v * (D₁ * u) ^ 2) := by
    simp only [F, zero_mul, add_zero, neg_div, neg_neg]
  have hsub : F R - F 0 ≤ 1 / (2 * v * (D₁ * u) ^ 2) := by linarith
  calc u ^ 2 * v * (F R - F 0)
      ≤ u ^ 2 * v * (1 / (2 * v * (D₁ * u) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = 1 / (2 * D₁ ^ 2) := by field_simp [ne_of_gt hD, ne_of_gt hu, ne_of_gt hv]

/-! ### Part 2: Proposition `p:twolarge` (Section 3.15) -/

/-- Proposition `p:twolarge`(a) (cycle rank one, `n_A = 0`):
combining `(eq:spreadtwo)` (`I_sp ≤ C N^{-1 + M + 2 a' + 2 τ_*}`) with `Λ_A ≤ N^{-M - b'}`
satisfies `(eq:targetcost)` (`≤ C N^{-1 - 10 τ_*}`) once `2 a' + 12 τ_* ≤ b'`. -/
theorem proposition_3_19_twolarge_rank1
    {N M a' τ_star b' C I_sp Λ_A : ℝ}
    (hN : 1 ≤ N) (hC : 0 ≤ C) (hΛ_nn : 0 ≤ Λ_A)
    (hI : I_sp ≤ C * N ^ (-1 + M + 2 * a' + 2 * τ_star))
    (hΛ : Λ_A ≤ N ^ (-M - b'))
    (hmargin : 2 * a' + 12 * τ_star ≤ b') :
    I_sp * Λ_A ≤ C * N ^ (-1 - 10 * τ_star) := by
  have hN_pos : 0 < N := by linarith
  have hprod : I_sp * Λ_A ≤ C * N ^ (-1 + 2 * a' + 2 * τ_star - b') := by
    have h1 := mul_le_mul hI hΛ hΛ_nn (mul_nonneg hC (Real.rpow_nonneg (le_of_lt hN_pos) _))
    have h2 : C * N ^ (-1 + M + 2 * a' + 2 * τ_star) * N ^ (-M - b') =
        C * N ^ (-1 + 2 * a' + 2 * τ_star - b') := by
      rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
    linarith
  have hexp : -1 + 2 * a' + 2 * τ_star - b' ≤ -1 - 10 * τ_star := by linarith
  exact le_trans hprod (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexp) hC)

/-- Proposition `p:twolarge`(b) (at least two edges of weight `≥ N^{μ₁}`, rank `≥ 2`):
combining `(eq:spreadtwo)` (`I_sp ≤ C N^{-1 + M + 2 a' + 2 τ_*}`) with `Λ_A ≤ N^{-M - μ₁ + δ_A}`
satisfies `(eq:targetcost)` (`≤ C N^{-1 - 10 τ_* - 12 d n_A}`) once
`δ_A + 2 a' + 12 τ_* + 12 d G ≤ μ₁` and `n_A ≤ G`. -/
theorem proposition_3_19_twolarge_rank2
    {N M a' τ_star μ₁ δ_A d C I_sp Λ_A : ℝ} {n_A G : ℕ}
    (hN : 1 ≤ N) (hC : 0 ≤ C) (hd : 0 ≤ d) (hΛ_nn : 0 ≤ Λ_A)
    (hnG : n_A ≤ G)
    (hI : I_sp ≤ C * N ^ (-1 + M + 2 * a' + 2 * τ_star))
    (hΛ : Λ_A ≤ N ^ (-M - μ₁ + δ_A))
    (hmargin : δ_A + 2 * a' + 12 * τ_star + 12 * d * (G : ℝ) ≤ μ₁) :
    I_sp * Λ_A ≤ C * N ^ (-1 - 10 * τ_star - 12 * d * (n_A : ℝ)) := by
  have hN_pos : 0 < N := by linarith
  have hprod : I_sp * Λ_A ≤ C * N ^ (-1 + 2 * a' + 2 * τ_star - μ₁ + δ_A) := by
    have h1 := mul_le_mul hI hΛ hΛ_nn (mul_nonneg hC (Real.rpow_nonneg (le_of_lt hN_pos) _))
    have h2 : C * N ^ (-1 + M + 2 * a' + 2 * τ_star) * N ^ (-M - μ₁ + δ_A) =
        C * N ^ (-1 + 2 * a' + 2 * τ_star - μ₁ + δ_A) := by
      rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
    linarith
  have hn' : (n_A : ℝ) ≤ (G : ℝ) := Nat.cast_le.mpr hnG
  have hd_le : 12 * d * (n_A : ℝ) ≤ 12 * d * (G : ℝ) :=
    mul_le_mul_of_nonneg_left hn' (by linarith)
  have hexp : -1 + 2 * a' + 2 * τ_star - μ₁ + δ_A ≤ -1 - 10 * τ_star - 12 * d * (n_A : ℝ) := by
    linarith
  exact le_trans hprod (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexp) hC)

end Section3
end CoulombR3
