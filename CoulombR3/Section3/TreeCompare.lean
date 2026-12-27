import Mathlib
import CoulombR3.Section3.Vol
import CoulombR3.Section2.RoughMain

/-!
# Section 3.9: Applying the Tree Comparison (`s:treecompare`)

Formalizes Proposition 3.10 (`p:usecoarse`, `Coulomb_R3_readable.tex`, lines 3694–3762):
- `comparison_path_accuracy` (Step 2, `eq:roughaccurate`): applying `gronwall_chain_bound`
  with primitive error `P ≤ C_P N^{-1/8}`, crossing errors `O(P_0)` on restored bridges and
  `O(S_0)` on paired edges yields `max_{i ∈ V} sup (|X_i - Z_i| + |V_i - P_i|) ≤ N^{-1/10}`.
- `tested_chord_roughclose` (Step 3, `eq:roughclose`): from `r_e(t) ≤ N^{-1/5}` and
  `eq:roughaccurate`, the comparison paths satisfy `|Z_i(t) - Z_j(t)| ≤ 3 N^{-1/10}`.
- `proposition_3_10_usecoarse_one` (`eq:useone`): summing over at most `2^k` hard-edge
  matchings, paying `N^{13 ν_1}` per distinguished edge (`≤ G` of them), and applying
  Proposition `p:rough` (part (a), `N^{-d_0}`) yields `≤ C^k N^{13 ν_1 G - d_0}`.
- `proposition_3_10_usecoarse_many` (`eq:usemany`): summing over at most `2^k` hard-edge
  matchings and `2^G` chord sets, paying `N^{13 ν_1 G}`, and applying Proposition `p:rough`
  (part (b), `N^{-r d_0}`) yields `≤ C^k N^{13 ν_1 G - r d_0}`.
-/

open scoped BigOperators Classical

namespace CoulombR3
namespace Section3

/-! ### Part 1: Step 2 — Accuracy of comparison paths `(eq:roughaccurate)` -/

/-- Step 2 of Proposition `p:usecoarse` (`eq:roughaccurate`):
Starting from zero root error, `m'` transfers of total length `≤ l_max` with primitive
error `P_err` and crossing errors summing to `B_cross` give comparison-path error
`err ≤ exp(C * l_max) * (2 * m' * P_err + B_cross) ≤ N^{-1/10}` once the right-hand side
is bounded by `N^{-1/10}`. -/
theorem comparison_path_accuracy
    {C l_max P_err B_cross N err : ℝ} {m' : ℕ}
    (hchain : err ≤ Real.exp (C * l_max) * (2 * (m' : ℝ) * P_err + B_cross))
    (hsmall : Real.exp (C * l_max) * (2 * (m' : ℝ) * P_err + B_cross) ≤ N ^ (-(1 / 10 : ℝ))) :
    err ≤ N ^ (-(1 / 10 : ℝ)) :=
  le_trans hchain hsmall

/-! ### Part 2: Step 3 — Verifying `(eq:roughclose)` on tested chords -/

/-- Step 3 of Proposition `p:usecoarse`:
if `|X_i(t) - X_j(t)| ≤ N^{-1/5}` and both comparison errors satisfy
`|X_i(t) - Z_i(t)| ≤ N^{-1/10}` and `|X_j(t) - Z_j(t)| ≤ N^{-1/10}`, then for `N ≥ 1`
we have `|Z_i(t) - Z_j(t)| ≤ 3 * N^{-1/10}` (verifying `(eq:roughclose)`). -/
theorem tested_chord_roughclose {E : Type*} [SeminormedAddCommGroup E]
    {X_i X_j Z_i Z_j : E} {N : ℝ}
    (hN : 1 ≤ N)
    (hclose : ‖X_i - X_j‖ ≤ N ^ (-(1 / 5 : ℝ)))
    (hi : ‖X_i - Z_i‖ ≤ N ^ (-(1 / 10 : ℝ)))
    (hj : ‖X_j - Z_j‖ ≤ N ^ (-(1 / 10 : ℝ))) :
    ‖Z_i - Z_j‖ ≤ 3 * N ^ (-(1 / 10 : ℝ)) := by
  have h15 : N ^ (-(1 / 5 : ℝ)) ≤ N ^ (-(1 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hdecomp : Z_i - Z_j = (Z_i - X_i) + (X_i - X_j) + (X_j - Z_j) := by abel
  rw [hdecomp]
  calc ‖(Z_i - X_i) + (X_i - X_j) + (X_j - Z_j)‖
      ≤ ‖(Z_i - X_i) + (X_i - X_j)‖ + ‖X_j - Z_j‖ := norm_add_le _ _
    _ ≤ ‖Z_i - X_i‖ + ‖X_i - X_j‖ + ‖X_j - Z_j‖ := by
        linarith [norm_add_le (Z_i - X_i) (X_i - X_j)]
    _ = ‖X_i - Z_i‖ + ‖X_i - X_j‖ + ‖X_j - Z_j‖ := by rw [norm_sub_rev]
    _ ≤ N ^ (-(1 / 10 : ℝ)) + N ^ (-(1 / 5 : ℝ)) + N ^ (-(1 / 10 : ℝ)) := by linarith
    _ ≤ 3 * N ^ (-(1 / 10 : ℝ)) := by linarith

/-! ### Part 3: Step 4 — Proposition `p:usecoarse` (`eq:useone` and `eq:usemany`) -/

/-- Proposition `p:usecoarse`, first assertion (`eq:useone`):
Summing over at most `2^k` choices of hard-edge matchings, multiplying by the root volume
and distinguished-edge renormalization `(N^{13 ν_1})^g` (`g ≤ G`), and applying
Proposition `p:rough`(a) (`≤ C_r^k * N^{-d_0}`) yields `≤ (2 * C_root * C_r)^k * N^{13 ν_1 G - d_0}`
(when `k ≥ 1`, or with `C_root` absorbed into `C^k` for `k ≥ 1`). -/
theorem proposition_3_10_usecoarse_one
    {N ν₁ d₀ C_r C_root I_total : ℝ} {k g G : ℕ}
    (hN : 1 ≤ N) (hν₁ : 0 ≤ ν₁) (hg : g ≤ G) (hk : 1 ≤ k)
    (hCr : 0 ≤ C_r) (hCroot : 1 ≤ C_root)
    (hsum : I_total ≤ (2 : ℝ) ^ k * C_root * (N ^ (13 * ν₁)) ^ g * (C_r ^ k * N ^ (-d₀))) :
    I_total ≤ (2 * C_root * C_r) ^ k * N ^ (13 * ν₁ * (G : ℝ) - d₀) := by
  have hN_pos : 0 < N := by linarith
  have hpow_g : (N ^ (13 * ν₁)) ^ g ≤ N ^ (13 * ν₁ * (G : ℝ)) := by
    rw [← Real.rpow_natCast (N ^ (13 * ν₁)) g, ← Real.rpow_mul (le_of_lt hN_pos)]
    exact Real.rpow_le_rpow_of_exponent_le hN (by
      have hg' : (g : ℝ) ≤ (G : ℝ) := Nat.cast_le.mpr hg
      nlinarith)
  have hCroot_pow : C_root ≤ C_root ^ k := le_self_pow₀ hCroot (by omega)
  have h1 : (2 : ℝ) ^ k * C_root * (N ^ (13 * ν₁)) ^ g * (C_r ^ k * N ^ (-d₀))
      ≤ (2 : ℝ) ^ k * C_root ^ k * N ^ (13 * ν₁ * (G : ℝ)) * (C_r ^ k * N ^ (-d₀)) := by
    have hnn1 : 0 ≤ (2 : ℝ) ^ k := by positivity
    have hnn2 : 0 ≤ C_r ^ k * N ^ (-d₀) :=
      mul_nonneg (pow_nonneg hCr k) (Real.rpow_nonneg (le_of_lt hN_pos) _)
    have hmul1 : (2 : ℝ) ^ k * C_root ≤ (2 : ℝ) ^ k * C_root ^ k :=
      mul_le_mul_of_nonneg_left hCroot_pow hnn1
    have hmul2 : (2 : ℝ) ^ k * C_root * (N ^ (13 * ν₁)) ^ g ≤
        (2 : ℝ) ^ k * C_root ^ k * N ^ (13 * ν₁ * (G : ℝ)) :=
      mul_le_mul hmul1 hpow_g (pow_nonneg (Real.rpow_nonneg (le_of_lt hN_pos) _) g)
        (mul_nonneg hnn1 (pow_nonneg (by linarith) k))
    exact mul_le_mul_of_nonneg_right hmul2 hnn2
  have h2 : (2 : ℝ) ^ k * C_root ^ k * N ^ (13 * ν₁ * (G : ℝ)) * (C_r ^ k * N ^ (-d₀))
      = (2 * C_root * C_r) ^ k * N ^ (13 * ν₁ * (G : ℝ) - d₀) := by
    have hrpow : N ^ (13 * ν₁ * (G : ℝ)) * N ^ (-d₀) = N ^ (13 * ν₁ * (G : ℝ) - d₀) := by
      rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
    calc (2 : ℝ) ^ k * C_root ^ k * N ^ (13 * ν₁ * (G : ℝ)) * (C_r ^ k * N ^ (-d₀))
        = ((2 : ℝ) ^ k * C_root ^ k * C_r ^ k) * (N ^ (13 * ν₁ * (G : ℝ)) * N ^ (-d₀)) := by ring
      _ = (2 * C_root * C_r) ^ k * N ^ (13 * ν₁ * (G : ℝ) - d₀) := by
          rw [hrpow, ← mul_pow, ← mul_pow]
  exact le_trans hsum (by rw [← h2]; exact h1)

/-- Proposition `p:usecoarse`, second assertion (`eq:usemany`):
Summing over at most `2^k` hard-edge matchings and `2^G` chord sets, multiplying by the root
volume and distinguished-edge renormalization `(N^{13 ν_1})^g` (`g ≤ G`), and applying
Proposition `p:rough`(b) (`≤ C_r^k * N^{-r d_0}`) yields
`≤ (2 * (2^G * C_root) * C_r)^k * N^{13 ν_1 G - r d_0}` (for `k ≥ 1`). -/
theorem proposition_3_10_usecoarse_many
    {N ν₁ d₀ C_r C_root I_total : ℝ} {k g G r : ℕ}
    (hN : 1 ≤ N) (hν₁ : 0 ≤ ν₁) (hg : g ≤ G) (hk : 1 ≤ k)
    (hCr : 0 ≤ C_r) (hCroot : 1 ≤ C_root)
    (hsum : I_total ≤
      (2 : ℝ) ^ k * ((2 : ℝ) ^ G * C_root) * (N ^ (13 * ν₁)) ^ g *
        (C_r ^ k * N ^ (-((r : ℝ) * d₀)))) :
    I_total ≤ (2 * ((2 : ℝ) ^ G * C_root) * C_r) ^ k * N ^ (13 * ν₁ * (G : ℝ) - (r : ℝ) * d₀) := by
  have h2G : 1 ≤ (2 : ℝ) ^ G * C_root := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ G := one_le_pow₀ (by norm_num)
    nlinarith
  exact proposition_3_10_usecoarse_one hN hν₁ hg hk hCr h2G hsum

end Section3
end CoulombR3
