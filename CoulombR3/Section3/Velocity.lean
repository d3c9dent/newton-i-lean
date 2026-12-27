import Mathlib
import CoulombR3.Section3.Specified

/-!
# Section 3.13: Three Velocity Tests and a Repeated Approach (`s:velocity`)

Formalizes Propositions 3.16 (`p:velocitytests`) and 3.17 (`p:repeatloc`)
(`Coulomb_R3_readable.tex`, lines 4194–4271):
- `velocity_gain_identity` (`eq:velocitygain`): for `S = N^{-1/2} * N^{(M + ϱ)/2}`,
  `S^2 * N^{15 ν_1} = N^{-1 + M + ϱ + 15 ν_1}`.
- `proposition_3_16_velocitytests` (`p:velocitytests`): unified Step 2–3 exponent check
  across `(eq:Wtestloc)`, `(eq:Dtestloc)`, and `(eq:Ptestloc)` — multiplying
  `Λ_A ≤ N^{-M - h + δ_A}` by `N^{-1 + M + ϱ + 15 ν_1}` gives
  `≤ N^{-1 - 10 τ_* - 12 b_+ n_A}`, meeting `(eq:targetcost)`.
- `proposition_3_17_repeatloc_cyclic` & `proposition_3_17_repeatloc_tree` (`p:repeatloc`):
  in both the cyclic case (using Section 3.12(c) `N^{13 ν_1 G - d_0}`) and the tree case
  (using the hitting-time bound `N^{-1/10} / Δ_0 = N^{-7/100}`), multiplying by
  `Λ_A ≤ N^{-1 + 3σ + a + δ_A}` meets `(eq:targetcost)`.
-/

open scoped BigOperators Classical

namespace CoulombR3
namespace Section3

/-! ### Part 1: Proposition `p:velocitytests` (`eq:Wtestloc`, `eq:Dtestloc`, `eq:Ptestloc`) -/

/-- Identity `(eq:velocitygain)` in Step 2 of Proposition `p:velocitytests`:
with `S = N^{-1/2} * N^{(M + ϱ)/2}`, we have `S^2 * N^{15 ν_1} = N^{-1 + M + ϱ + 15 ν_1}`. -/
theorem velocity_gain_identity {N M ϱ ν₁ : ℝ} (hN : 0 < N) :
    (N ^ (-(1 / 2 : ℝ)) * N ^ ((M + ϱ) / 2)) ^ 2 * N ^ (15 * ν₁) =
      N ^ (-1 + M + ϱ + 15 * ν₁) := by
  have h1 : (N ^ (-(1 / 2 : ℝ)) * N ^ ((M + ϱ) / 2)) ^ (2 : ℕ) = N ^ (-1 + M + ϱ) := by
    rw [← Real.rpow_add hN, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hN)]
    push_cast; congr 1; ring
  rw [h1, ← Real.rpow_add hN]

/-- Proposition `p:velocitytests` (unified across `(eq:Wtestloc)`, `(eq:Dtestloc)`, `(eq:Ptestloc)`):
Combining `Λ_A ≤ N^{-M - h + δ_A}` with the velocity-perturbation gain
`I_vel ≤ C * N^{-1 + M + ϱ + 15 ν_1}` yields
`I_vel * Λ_A ≤ C * N^{-1 - 10 τ_* - 12 b_+ n_A}` (satisfying `(eq:targetcost)`)
whenever `12 b_+ G + 10 τ_* + 15 ν_1 + δ_A ≤ h - ϱ` and `n_A ≤ G`. -/
theorem proposition_3_16_velocitytests
    {N M h ϱ δ_A ν₁ τ_star b_plus C I_vel Λ_A : ℝ} {n_A G : ℕ}
    (hN : 1 ≤ N) (hC : 0 ≤ C) (hb : 0 ≤ b_plus) (hΛ_nn : 0 ≤ Λ_A)
    (hnG : n_A ≤ G)
    (hI : I_vel ≤ C * N ^ (-1 + M + ϱ + 15 * ν₁))
    (hΛ : Λ_A ≤ N ^ (-M - h + δ_A))
    (hmargin : 12 * b_plus * (G : ℝ) + 10 * τ_star + 15 * ν₁ + δ_A ≤ h - ϱ) :
    I_vel * Λ_A ≤ C * N ^ (-1 - 10 * τ_star - 12 * b_plus * (n_A : ℝ)) := by
  have hN_pos : 0 < N := by linarith
  have hprod : I_vel * Λ_A ≤ C * N ^ (-1 - (h - ϱ) + δ_A + 15 * ν₁) := by
    have h1 := mul_le_mul hI hΛ hΛ_nn (mul_nonneg hC (Real.rpow_nonneg (le_of_lt hN_pos) _))
    have h2 : C * N ^ (-1 + M + ϱ + 15 * ν₁) * N ^ (-M - h + δ_A) =
        C * N ^ (-1 - (h - ϱ) + δ_A + 15 * ν₁) := by
      rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
    linarith
  have hn' : (n_A : ℝ) ≤ (G : ℝ) := Nat.cast_le.mpr hnG
  have hb_le : 12 * b_plus * (n_A : ℝ) ≤ 12 * b_plus * (G : ℝ) :=
    mul_le_mul_of_nonneg_left hn' (by linarith)
  have hexp : -1 - (h - ϱ) + δ_A + 15 * ν₁ ≤ -1 - 10 * τ_star - 12 * b_plus * (n_A : ℝ) := by
    linarith
  exact le_trans hprod (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexp) hC)

/-! ### Part 2: Proposition `p:repeatloc` (`eq:Rtestloc`) -/

/-- Proposition `p:repeatloc`, cyclic case (Step 1):
If `A` contains a cycle, Section 3.12(c) gives `I_cyc ≤ C * N^{13 ν_1 G - d_0}`, and
multiplying by `Λ_A ≤ N^{-1 + 3σ + a + δ_A}` meets `(eq:targetcost)` once
`3σ + a + δ_A + 13 ν_1 G + 10 τ_* + 12 b_+ G ≤ d_0`. -/
theorem proposition_3_17_repeatloc_cyclic
    {N σ a δ_A ν₁ d₀ τ_star b_plus C I_cyc Λ_A : ℝ} {n_A G : ℕ}
    (hN : 1 ≤ N) (hC : 0 ≤ C) (hb : 0 ≤ b_plus) (hΛ_nn : 0 ≤ Λ_A)
    (hnG : n_A ≤ G)
    (hI : I_cyc ≤ C * N ^ (13 * ν₁ * (G : ℝ) - d₀))
    (hΛ : Λ_A ≤ N ^ (-1 + 3 * σ + a + δ_A))
    (hmargin : 3 * σ + a + δ_A + 13 * ν₁ * (G : ℝ) + 10 * τ_star + 12 * b_plus * (G : ℝ) ≤ d₀) :
    I_cyc * Λ_A ≤ C * N ^ (-1 - 10 * τ_star - 12 * b_plus * (n_A : ℝ)) := by
  have hN_pos : 0 < N := by linarith
  have hprod : I_cyc * Λ_A ≤ C * N ^ (-1 + 3 * σ + a + δ_A + 13 * ν₁ * (G : ℝ) - d₀) := by
    have h1 := mul_le_mul hI hΛ hΛ_nn (mul_nonneg hC (Real.rpow_nonneg (le_of_lt hN_pos) _))
    have h2 : C * N ^ (13 * ν₁ * (G : ℝ) - d₀) * N ^ (-1 + 3 * σ + a + δ_A) =
        C * N ^ (-1 + 3 * σ + a + δ_A + 13 * ν₁ * (G : ℝ) - d₀) := by
      rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
    linarith
  have hn' : (n_A : ℝ) ≤ (G : ℝ) := Nat.cast_le.mpr hnG
  have hb_le : 12 * b_plus * (n_A : ℝ) ≤ 12 * b_plus * (G : ℝ) :=
    mul_le_mul_of_nonneg_left hn' (by linarith)
  have hexp : -1 + 3 * σ + a + δ_A + 13 * ν₁ * (G : ℝ) - d₀ ≤
      -1 - 10 * τ_star - 12 * b_plus * (n_A : ℝ) := by linarith
  exact le_trans hprod (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexp) hC)

/-- Proposition `p:repeatloc`, tree case (Steps 2–3, `n_A = 0`):
With hitting-time gain `I_hit ≤ C * (N^{-1/10} / N^{-3/100}) = C * N^{-7/100}` and
`Λ_A ≤ N^{-1 + 3σ + a + δ_A}`, we obtain `I_hit * Λ_A ≤ C * N^{-1 - 10 τ_*}`
once `3σ + a + δ_A + 10 τ_* ≤ 7 / 100`. -/
theorem proposition_3_17_repeatloc_tree
    {N σ a δ_A τ_star C I_hit Λ_A : ℝ}
    (hN : 1 ≤ N) (hC : 0 ≤ C) (hΛ_nn : 0 ≤ Λ_A)
    (hI : I_hit ≤ C * (N ^ (-(1 / 10 : ℝ)) / N ^ (-(3 / 100 : ℝ))))
    (hΛ : Λ_A ≤ N ^ (-1 + 3 * σ + a + δ_A))
    (hmargin : 3 * σ + a + δ_A + 10 * τ_star ≤ 7 / 100) :
    I_hit * Λ_A ≤ C * N ^ (-1 - 10 * τ_star) := by
  have hN_pos : 0 < N := by linarith
  have hdiv : N ^ (-(1 / 10 : ℝ)) / N ^ (-(3 / 100 : ℝ)) = N ^ (-(7 / 100 : ℝ)) := by
    rw [← Real.rpow_sub hN_pos]; congr 1; norm_num
  rw [hdiv] at hI
  have hprod : I_hit * Λ_A ≤ C * N ^ (-1 + 3 * σ + a + δ_A - 7 / 100) := by
    have h1 := mul_le_mul hI hΛ hΛ_nn (mul_nonneg hC (Real.rpow_nonneg (le_of_lt hN_pos) _))
    have h2 : C * N ^ (-(7 / 100 : ℝ)) * N ^ (-1 + 3 * σ + a + δ_A) =
        C * N ^ (-1 + 3 * σ + a + δ_A - 7 / 100) := by
      rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
    linarith
  have hexp : -1 + 3 * σ + a + δ_A - 7 / 100 ≤ -1 - 10 * τ_star := by linarith
  exact le_trans hprod (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexp) hC)

end Section3
end CoulombR3
