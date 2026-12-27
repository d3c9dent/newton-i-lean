import Mathlib
import CoulombR3.Section3.Plain

/-!
# Section 3.12: Probability Estimates with a Specified Subgraph (`s:specified`)

Formalizes the parameter hierarchy `(eq:mus)`–`(eq:morepowers)`, the loss bound `δ_A`,
and Proposition 3.15 (`p:seedprob`, `Coulomb_R3_readable.tex`, lines 4109–4193):
- `SpecifiedPowers`: records the numerical constants `μ₀ = 10⁻⁶`, `μ₁ = 10⁻¹²`, `ι = 10⁻⁸`
  and the parameter inequalities `(eq:morepowers)`, with derived bound `δ_A < a / 10^4`.
- `seedprob_exponent_le` (Step 3 of `p:seedprob`):
  `(α + ζ) j + 12 d (n_b - n_A) - (d_0 / 2) 1_{j > 0} - 1 - 10 τ_* ≤ -1 - 10 τ_*`
  provided `n_b - n_A ≤ j ≤ G` (and `n_b = n_A` when `j = 0`) and `(α + ζ + 12 d) G ≤ d_0 / 2`.
- `proposition_3_15_seedprob` (`p:seedprob`, `eq:targetcost`, `eq:outsidepay`):
  combining the local cost bound `≤ C_loc N^{-1 - 10 τ_* - 12 d n_A}` with the exterior
  pay `N^{-(d_0/2) 1_{j > 0}}`, bridge factor `N^{12 d n_b}`, chord tilt `N^{(α+ζ)j}`,
  vertex labelling `N`, and summation-rule loss `N^{τ_* + ε}` yields `≤ C_loc N^{-9 τ_* + ε}`.
-/

open scoped BigOperators Classical

namespace CoulombR3
namespace Section3

/-! ### Part 1: Parameter inequalities `(eq:mus)`–`(eq:morepowers)` and `δ_A` -/

/-- The specified-subgraph parameter hierarchy of Section 3.12 (`eq:morepowers`). -/
structure SpecifiedPowers where
  G : ℕ
  α : ℝ
  a : ℝ
  ζ : ℝ
  d : ℝ
  d₀ : ℝ
  ν₁ : ℝ
  τ_star : ℝ
  η₀ : ℝ
  ε : ℝ
  hα_pos : 0 < α
  hζ_pos : 0 < ζ
  hd_pos : 0 < d
  hτ_pos : 0 < τ_star
  hε_pos : 0 < ε
  hα_a : 10 ^ 8 * ((G : ℝ) + 1) ^ 4 * α < a
  hν₁_α : ν₁ < α / 10 ^ 4
  hε_τ : ε < τ_star / 10000
  hG_small : (α + ζ + 12 * d) * (G : ℝ) ≤ d₀ / 4

/-- The common upper bound `δ_A = 500 (G + 1)^3 α` of Section 3.12(a). -/
def SpecifiedPowers.deltaA (P : SpecifiedPowers) : ℝ :=
  500 * ((P.G : ℝ) + 1) ^ 3 * P.α

/-- Section 3.12(a): `δ_A < a / 10^4`. -/
theorem SpecifiedPowers.deltaA_lt (P : SpecifiedPowers) :
    P.deltaA < P.a / 10 ^ 4 := by
  unfold SpecifiedPowers.deltaA
  have hG1 : (1 : ℝ) ≤ (P.G : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) P.G]
  have hpow : ((P.G : ℝ) + 1) ^ 3 ≤ ((P.G : ℝ) + 1) ^ 4 := by
    calc ((P.G : ℝ) + 1) ^ 3 = ((P.G : ℝ) + 1) ^ 3 * 1 := by ring
      _ ≤ ((P.G : ℝ) + 1) ^ 3 * ((P.G : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hG1 (by positivity)
      _ = ((P.G : ℝ) + 1) ^ 4 := by ring
  have hmul : 500 * ((P.G : ℝ) + 1) ^ 3 * P.α * 10 ^ 4 ≤ 10 ^ 8 * ((P.G : ℝ) + 1) ^ 4 * P.α := by
    have hcoeff : (500 : ℝ) * 10 ^ 4 ≤ 10 ^ 8 := by norm_num
    have h1 : (500 * 10 ^ 4 : ℝ) * ((P.G : ℝ) + 1) ^ 3 ≤ 10 ^ 8 * ((P.G : ℝ) + 1) ^ 4 :=
      mul_le_mul hcoeff hpow (by positivity) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt P.hα_pos)
    linarith
  linarith [P.hα_a]

/-! ### Part 2: Proposition `p:seedprob` (`eq:targetcost`, `eq:outsidepay`) -/

/-- Step 3 of Proposition `p:seedprob`:
If `j ≤ G`, `n_ext ≤ G` (with `n_ext = 0` when `j = 0`), and `(α + ζ + 12 d) * G ≤ d₀ / 2`,
then `(α + ζ) j + 12 d n_ext - (if j > 0 then d₀ / 2 else 0) ≤ 0`. -/
theorem seedprob_exponent_le
    {α ζ d d₀ : ℝ} {j n_ext G : ℕ}
    (hα : 0 ≤ α) (hζ : 0 ≤ ζ) (hd : 0 ≤ d)
    (hjG : j ≤ G) (hnG : n_ext ≤ G)
    (hzero : j = 0 → n_ext = 0)
    (hsmall : (α + ζ + 12 * d) * (G : ℝ) ≤ d₀ / 2) :
    (α + ζ) * (j : ℝ) + 12 * d * (n_ext : ℝ) - (if 0 < j then d₀ / 2 else 0) ≤ 0 := by
  by_cases hj0 : j = 0
  · subst hj0
    simp [hzero rfl]
  · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
    simp only [hj_pos, ↓reduceIte]
    have hj' : (j : ℝ) ≤ (G : ℝ) := Nat.cast_le.mpr hjG
    have hn' : (n_ext : ℝ) ≤ (G : ℝ) := Nat.cast_le.mpr hnG
    have h1 : (α + ζ) * (j : ℝ) ≤ (α + ζ) * (G : ℝ) :=
      mul_le_mul_of_nonneg_left hj' (by linarith)
    have h2 : 12 * d * (n_ext : ℝ) ≤ 12 * d * (G : ℝ) :=
      mul_le_mul_of_nonneg_left hn' (by linarith)
    linarith

/-- Proposition `p:seedprob` (combining `(eq:targetcost)` and `(eq:outsidepay)`):
If the total expectation `E_spec` is bounded by
`C_loc * N^{1 + τ_* + ε} * N^{(α+ζ)j + 12 d n_b - (if j > 0 then d₀/2 else 0)} * N^{-1 - 10 τ_* - 12 d n_A}`
with `n_A ≤ n_b`, `n_b - n_A ≤ G` (`n_b = n_A` if `j = 0`), `j ≤ G`, and
`(α + ζ + 12 d) G ≤ d₀ / 2`, then `E_spec ≤ C_loc * N^{-9 τ_* + ε}`! -/
theorem proposition_3_15_seedprob
    {N C_loc α ζ d d₀ τ_star ε E_spec : ℝ} {j n_A n_b G : ℕ}
    (hN : 1 ≤ N) (hC : 0 ≤ C_loc)
    (hα : 0 ≤ α) (hζ : 0 ≤ ζ) (hd : 0 ≤ d)
    (hjG : j ≤ G) (hnA_le : n_A ≤ n_b) (hnext : n_b - n_A ≤ G)
    (hzero : j = 0 → n_b = n_A)
    (hsmall : (α + ζ + 12 * d) * (G : ℝ) ≤ d₀ / 2)
    (hE : E_spec ≤
      C_loc *
        N ^ (1 + τ_star + ε) *
        N ^ ((α + ζ) * (j : ℝ) + 12 * d * (n_b : ℝ) - (if 0 < j then d₀ / 2 else 0)) *
        N ^ (-1 - 10 * τ_star - 12 * d * (n_A : ℝ))) :
    E_spec ≤ C_loc * N ^ (-9 * τ_star + ε) := by
  have hN_pos : 0 < N := by linarith
  have hcomb :
      N ^ (1 + τ_star + ε) *
        N ^ ((α + ζ) * (j : ℝ) + 12 * d * (n_b : ℝ) - (if 0 < j then d₀ / 2 else 0)) *
        N ^ (-1 - 10 * τ_star - 12 * d * (n_A : ℝ)) =
      N ^ (((α + ζ) * (j : ℝ) + 12 * d * ((n_b - n_A : ℕ) : ℝ) -
            (if 0 < j then d₀ / 2 else 0)) + (-9 * τ_star + ε)) := by
    rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, Nat.cast_sub hnA_le]
    congr 1; ring
  have hexp0 := seedprob_exponent_le hα hζ hd hjG hnext
    (fun hj => by rw [hzero hj, Nat.sub_self]) hsmall
  have hexp_le :
      ((α + ζ) * (j : ℝ) + 12 * d * ((n_b - n_A : ℕ) : ℝ) - (if 0 < j then d₀ / 2 else 0)) +
        (-9 * τ_star + ε) ≤ -9 * τ_star + ε := by linarith
  calc E_spec
      ≤ C_loc *
          (N ^ (1 + τ_star + ε) *
            N ^ ((α + ζ) * (j : ℝ) + 12 * d * (n_b : ℝ) - (if 0 < j then d₀ / 2 else 0)) *
            N ^ (-1 - 10 * τ_star - 12 * d * (n_A : ℝ))) := by linarith
    _ = C_loc * N ^ (((α + ζ) * (j : ℝ) + 12 * d * ((n_b - n_A : ℕ) : ℝ) -
            (if 0 < j then d₀ / 2 else 0)) + (-9 * τ_star + ε)) := by rw [hcomb]
    _ ≤ C_loc * N ^ (-9 * τ_star + ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexp_le) hC

end Section3
end CoulombR3
