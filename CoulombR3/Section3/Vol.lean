import Mathlib
import CoulombR3.Section3.Restore

/-!
# Section 3.8: Integration in Tree Variables (`s:vol`)

Formalizes Proposition 3.9 (`p:vol`, `Coulomb_R3_readable.tex`, lines 3540–3693):
- `bridge_scale_cube_ratio` (`eq:bridgepin`, `eq:bridgealternative`):
  from `P_0 = N^{-1/2 + 3d}` and `p ≥ N^{-1/2 - d}` (via `b_+ ≤ d`), we have
  `((p + P_0) / p)^3 ≤ 8 N^{12 d}`, accounting for the extra factor `C_T L^C N^{12 d}`
  per restored bridge.
- `slowpin_mass_bound` (`eq:slowpin`): the distinguished-edge pin density
  `N^{4/3 + 8 ν_1}` on `{|x| + |u| ≤ C_{13} S_0}` (with `S_0 = N^{-1/3 + ν_1}` in `ℝ^6`,
  integrated over time `[-\bar T, T]`) has total mass at most `C N^{-2/3 + 14 ν_1} ≤ N^{-2/3 + 15 ν_1}`.
- `bridge_cube_averaging_bound` (Step 2 of `p:vol`): spreading each surplus-root set `U_Q`
  of volume `|U_Q| ≤ C_G P_0^{6 n_b} = C_G |Q|` uniformly over the disjoint bridge product
  cube `Q` multiplies the density by at most `C_G`.
- `proposition_3_9_vol` (`eq:vol`): combining Step 1 (Jacobian `≥ 1/2` and initial density
  `max(1, ‖f_0‖_∞)^{k+1}`) and Step 2 (surplus-root cube averaging and pin density bounds
  with `N^{-#E(D)}` and `(C_T L^C N^{12d})^{n_b}`) yields `(eq:vol)`.
-/

open scoped BigOperators Classical

namespace CoulombR3
namespace Section3

/-! ### Part 1: Bridge density comparison `(eq:bridgepin)` & `(eq:bridgealternative)` -/

/-- Bridge cube scale comparison in Section 3.8 (`eq:bridgealternative`):
if `P_0 = N^{3d - 1/2}` and `p ≥ N^{-1/2 - d}` with `N ≥ 1` and `d ≥ 0`, then
`p + P_0 ≤ 2 N^{4d} p`, and hence `(p + P_0)^3 / p^3 ≤ 8 N^{12 d}`. -/
theorem bridge_scale_cube_ratio {N d p : ℝ}
    (hN : 1 ≤ N) (hd : 0 ≤ d) (hp : N ^ (-(1 / 2 : ℝ) - d) ≤ p) :
    (p + boxScaleP0 N d) ^ 3 / p ^ 3 ≤ 8 * N ^ (12 * d) := by
  have hN_pos : 0 < N := by linarith
  have hp_pos : 0 < p := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hp
  have hP0_eq : boxScaleP0 N d = N ^ (4 * d) * N ^ (-(1 / 2 : ℝ) - d) := by
    rw [boxScaleP0_eq_rpow hN_pos, ← Real.rpow_add hN_pos]
    congr 1; ring
  have hP0_le : boxScaleP0 N d ≤ N ^ (4 * d) * p := by
    rw [hP0_eq]
    exact mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg (le_of_lt hN_pos) _)
  have hN4d_ge1 : 1 ≤ N ^ (4 * d) := Real.one_le_rpow hN (by linarith)
  have hsum : p + boxScaleP0 N d ≤ 2 * N ^ (4 * d) * p := by
    nlinarith
  have hsum_nn : 0 ≤ p + boxScaleP0 N d := by
    linarith [boxScaleP0_pos (d := d) hN_pos]
  have hcube : (p + boxScaleP0 N d) ^ 3 ≤ (2 * N ^ (4 * d) * p) ^ 3 :=
    pow_le_pow_left₀ hsum_nn hsum 3
  have hrpow3 : (N ^ (4 * d)) ^ (3 : ℕ) = N ^ (12 * d) := by
    rw [← Real.rpow_natCast (N ^ (4 * d)) 3, ← Real.rpow_mul (le_of_lt hN_pos)]
    push_cast; congr 1; ring
  rw [div_le_iff₀ (pow_pos hp_pos 3)]
  calc (p + boxScaleP0 N d) ^ 3
      ≤ (2 * N ^ (4 * d) * p) ^ 3 := hcube
    _ = 8 * (N ^ (4 * d)) ^ 3 * p ^ 3 := by ring
    _ = 8 * N ^ (12 * d) * p ^ 3 := by rw [hrpow3]

/-! ### Part 2: Distinguished / paired edge pin mass `(eq:slowpin)` -/

/-- Mass bound for the distinguished-edge pin density `(eq:slowpin)`:
with `S_0 = N^{-1/3 + ν_1}`, the 6D ball volume `C_vol * S_0^6` times density `N^{4/3 + 8 ν_1}`
gives `C_vol * N^{-2/3 + 14 ν_1} ≤ N^{-2/3 + 15 ν_1}` once `C_vol ≤ N^{ν_1}`. -/
theorem slowpin_mass_bound {N ν₁ C_vol : ℝ}
    (hN : 0 < N) (hC : C_vol ≤ N ^ ν₁) :
    C_vol * (N ^ (-(1 / 3 : ℝ) + ν₁)) ^ 6 * N ^ ((4 / 3 : ℝ) + 8 * ν₁) ≤
      N ^ (-(2 / 3 : ℝ) + 15 * ν₁) := by
  have hS6 : (N ^ (-(1 / 3 : ℝ) + ν₁)) ^ (6 : ℕ) = N ^ (-2 + 6 * ν₁) := by
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (le_of_lt hN)]
    push_cast; congr 1; ring
  rw [hS6]
  have hnn : 0 ≤ N ^ (-2 + 6 * ν₁) * N ^ ((4 / 3 : ℝ) + 8 * ν₁) :=
    mul_nonneg (Real.rpow_nonneg (le_of_lt hN) _) (Real.rpow_nonneg (le_of_lt hN) _)
  calc C_vol * N ^ (-2 + 6 * ν₁) * N ^ ((4 / 3 : ℝ) + 8 * ν₁)
      = C_vol * (N ^ (-2 + 6 * ν₁) * N ^ ((4 / 3 : ℝ) + 8 * ν₁)) := by ring
    _ ≤ N ^ ν₁ * (N ^ (-2 + 6 * ν₁) * N ^ ((4 / 3 : ℝ) + 8 * ν₁)) :=
        mul_le_mul_of_nonneg_right hC hnn
    _ = N ^ (ν₁ + (-2 + 6 * ν₁) + ((4 / 3 : ℝ) + 8 * ν₁)) := by
        rw [← mul_assoc, ← Real.rpow_add hN, ← Real.rpow_add hN]
    _ = N ^ (-(2 / 3 : ℝ) + 15 * ν₁) := by congr 1; ring

/-! ### Part 3: Step 2 — Bridge cube averaging & Proposition `p:vol` (`eq:vol`) -/

/-- Step 2 of Proposition `p:vol`:
For a finite family of disjoint bridge cube lists `Q ∈ Cubes`, if each surplus-root fibre
has volume `volU Q ≤ C_G * volQ Q`, and on each cube `Q` the integrand satisfies
`valF Q ≤ barF Q` (with `barF Q ≥ 0`), then
`∑_Q volU Q * valF Q ≤ C_G * ∑_Q volQ Q * barF Q`. -/
theorem bridge_cube_averaging_bound {ι : Type*} (Cubes : Finset ι)
    {C_G : ℝ} (volU volQ valF barF : ι → ℝ)
    (hvolU_nn : ∀ Q ∈ Cubes, 0 ≤ volU Q)
    (hbar_nn : ∀ Q ∈ Cubes, 0 ≤ barF Q)
    (hU_le : ∀ Q ∈ Cubes, volU Q ≤ C_G * volQ Q)
    (hF_le : ∀ Q ∈ Cubes, valF Q ≤ barF Q) :
    (∑ Q ∈ Cubes, volU Q * valF Q) ≤ C_G * (∑ Q ∈ Cubes, volQ Q * barF Q) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Q hQ => ?_
  calc volU Q * valF Q
      ≤ volU Q * barF Q := mul_le_mul_of_nonneg_left (hF_le Q hQ) (hvolU_nn Q hQ)
    _ ≤ (C_G * volQ Q) * barF Q := mul_le_mul_of_nonneg_right (hU_le Q hQ) (hbar_nn Q hQ)
    _ = C_G * (volQ Q * barF Q) := by ring

/-- Proposition `p:vol` (`eq:vol`):
Combining Step 1 (measurement coordinate density `≤ 2 * C_{14}^{k+1}` from `|det J| ≥ 1/2`)
and Step 2 (surplus-root cube averaging factor `C_G`, per-edge time-to-pin factor `N^{-1}`
for `#E(D)` tree edges, and bridge factor `B_bridge = C_T L^C N^{12 d}` for `n_b` restored
bridges) yields the tree-variable integration bound `(eq:vol)`. -/
theorem proposition_3_9_vol
    {I_lhs I_meas I_rhs C_G C₁₄ N B_bridge : ℝ} {k eD n_b : ℕ}
    (hC₁₄ : 0 ≤ C₁₄)
    (hstep1 : I_lhs ≤ 2 * C₁₄ ^ (k + 1) * I_meas)
    (hstep2 : I_meas ≤ C_G * N ^ (-(eD : ℝ)) * B_bridge ^ n_b * I_rhs) :
    I_lhs ≤ (2 * C_G) * C₁₄ ^ (k + 1) * N ^ (-(eD : ℝ)) * B_bridge ^ n_b * I_rhs := by
  have h1 : 0 ≤ 2 * C₁₄ ^ (k + 1) := by positivity
  calc I_lhs
      ≤ 2 * C₁₄ ^ (k + 1) * I_meas := hstep1
    _ ≤ 2 * C₁₄ ^ (k + 1) * (C_G * N ^ (-(eD : ℝ)) * B_bridge ^ n_b * I_rhs) :=
        mul_le_mul_of_nonneg_left hstep2 h1
    _ = (2 * C_G) * C₁₄ ^ (k + 1) * N ^ (-(eD : ℝ)) * B_bridge ^ n_b * I_rhs := by ring

end Section3
end CoulombR3
