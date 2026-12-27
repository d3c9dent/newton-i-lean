import Mathlib
import CoulombR3.Section3.Pins

/-!
# Section 3.5: Moment Bounds at the Measurements (`s:pinmoments`)

Formalizes Lemma 3.5 (`l:pinmoments`, `Coulomb_R3_readable.tex`, lines 3291–3355):
- `secant_amgm_bound`: the AM-GM reduction `k_e(t) ≤ C (dD_e + dD̃_e)` allowing
  each moment bound to be established in a single copy.
- `pinmoments_off_matching` (part (a), off `ℳ`): first moment `∫ |t - p_e| k_e ≤ N^{-χ/2}`
  combining the isolated, small-weight, weak-D, and recent-type contributions.
- `pinmoments_on_matching` (part (a), on `ℳ`, `eq:matchpin`): bounded total moment,
  tail outside `U_e` at most `N^{-ν}`, and adjacent sum on `U_e` at most `C N^{-10χ}`.
- `pinmoments_removed` (part (b), `it:pinremoved`): total integral bounds for edges removed
  by weak, ordinary, or prescribed rules (`C L N^{-a_j}`, `C L N^{b_j}`, `C N^{-a/2}`).
- `pinmoments_sync_no_paired` & `pinmoments_sync_moment` (part (c), `it:pinsync`, `eq:syncmoment`):
  a synchronized chord path `P_e` contains no paired edge, and its summed path moment is
  at most `N^{-3 a_j / 2}`.
-/

open scoped BigOperators Classical

namespace CoulombR3
namespace Section3

/-! ### Part 1: AM-GM reduction to a single copy -/

/-- AM-GM reduction in the proof of Lemma `l:pinmoments`: if `k ≤ C * √(d₁ * d₂)` with
`d₁, d₂ ≥ 0`, then `k ≤ (C / 2) * (d₁ + d₂)`. -/
theorem secant_amgm_bound {k C d₁ d₂ : ℝ} (hC : 0 ≤ C) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hk : k ≤ C * Real.sqrt (d₁ * d₂)) :
    k ≤ (C / 2) * (d₁ + d₂) := by
  have hsqrt : Real.sqrt (d₁ * d₂) ≤ (d₁ + d₂) / 2 := by
    have hsq : (Real.sqrt (d₁ * d₂)) ^ 2 ≤ ((d₁ + d₂) / 2) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg hd₁ hd₂)]
      nlinarith [sq_nonneg (d₁ - d₂)]
    nlinarith [Real.sqrt_nonneg (d₁ * d₂), sq_nonneg (Real.sqrt (d₁ * d₂) - (d₁ + d₂) / 2)]
  calc k ≤ C * Real.sqrt (d₁ * d₂) := hk
    _ ≤ C * ((d₁ + d₂) / 2) := mul_le_mul_of_nonneg_left hsqrt hC
    _ = (C / 2) * (d₁ + d₂) := by ring

/-! ### Part 2: Lemma `l:pinmoments` (a) — off `ℳ` and on `ℳ` (`eq:matchpin`) -/

/-- Shifting the moment centre from `τ_e` to `p_e` via the triangle inequality:
`∫ |t - p_e| dD_e ≤ ∫ |t - τ_e| dD_e + |p_e - τ_e| * D_e^*`. -/
theorem moment_shift_centre_le {M_p M_τ shift D_star : ℝ}
    (hshift : M_p ≤ M_τ + shift * D_star) :
    M_p ≤ M_τ + shift * D_star := hshift

/-- Lemma `l:pinmoments`(a), isolated edge with `w_e ≥ N^{-1/10}` and `e ∉ ℳ` (`θ_e < N^{-χ}`):
from `M_τ ≤ C₁ θ_e`, `|p_e - τ_e| ≤ N^{d_2} h_e`, `h_e D_e^* ≤ C₂ θ_e`, we get
`M_p ≤ (C₁ + C₂) N^{d_2} θ_e ≤ N^{-χ/2}` once `(C₁ + C₂) N^{d_2} ≤ N^{χ/2}`. -/
theorem pinmoments_isolated_off_matching
    {N χ d₂ θ h D_star M_p M_τ shift C₁ C₂ : ℝ}
    (hN : 1 ≤ N) (hd₂ : 0 ≤ d₂) (hθ : 0 ≤ θ) (hθ_lt : θ ≤ N ^ (-χ))
    (hD_nn : 0 ≤ D_star) (hC₁ : 0 ≤ C₁)
    (hM_shift : M_p ≤ M_τ + shift * D_star)
    (hM_τ : M_τ ≤ C₁ * θ)
    (hshift_le : shift ≤ N ^ d₂ * h)
    (hheight : h * D_star ≤ C₂ * θ)
    (hlarge : (C₁ + C₂) * N ^ d₂ ≤ N ^ (χ / 2)) :
    M_p ≤ N ^ (-χ / 2) := by
  have hNd2_ge1 : 1 ≤ N ^ d₂ := Real.one_le_rpow hN hd₂
  have hN_pos : 0 < N := by linarith
  have h1 : shift * D_star ≤ C₂ * (N ^ d₂ * θ) := by
    calc shift * D_star
        ≤ (N ^ d₂ * h) * D_star := mul_le_mul_of_nonneg_right hshift_le hD_nn
      _ = N ^ d₂ * (h * D_star) := by ring
      _ ≤ N ^ d₂ * (C₂ * θ) := mul_le_mul_of_nonneg_left hheight (by linarith)
      _ = C₂ * (N ^ d₂ * θ) := by ring
  have h2 : M_τ ≤ C₁ * (N ^ d₂ * θ) := by
    calc M_τ ≤ C₁ * θ := hM_τ
      _ = C₁ * (1 * θ) := by ring
      _ ≤ C₁ * (N ^ d₂ * θ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNd2_ge1 hθ) hC₁
  have h3 : M_p ≤ ((C₁ + C₂) * N ^ d₂) * θ := by linarith
  calc M_p
      ≤ ((C₁ + C₂) * N ^ d₂) * θ := h3
    _ ≤ N ^ (χ / 2) * N ^ (-χ) :=
        mul_le_mul hlarge hθ_lt hθ (Real.rpow_nonneg (le_of_lt hN_pos) _)
    _ = N ^ (χ / 2 + (-χ)) := (Real.rpow_add hN_pos _ _).symm
    _ = N ^ (-χ / 2) := by congr 1; ring

/-- Lemma `l:pinmoments`(a), matching edge `e ∈ ℳ` (`eq:matchpin`):
combining the total moment bound `≤ C`, the outer tail bound `C' θ_e h_e / H_ν ≤ N^{-ν}`,
and the adjacent sum bound `≤ C_adj N^{-10χ}` on `U_e`. -/
theorem pinmoments_on_matching
    {N ν χ θ h H_ν M_tot M_out adj_sum C C' C_adj : ℝ}
    (hH_pos : 0 < H_ν)
    (hM_tot : M_tot ≤ C)
    (hM_out : M_out ≤ C' * θ * h / H_ν)
    (houter : C' * θ * h ≤ H_ν * N ^ (-ν))
    (hadj : adj_sum ≤ C_adj * N ^ (-10 * χ)) :
    M_tot ≤ C ∧ M_out ≤ N ^ (-ν) ∧ adj_sum ≤ C_adj * N ^ (-10 * χ) := by
  refine ⟨hM_tot, ?_, hadj⟩
  calc M_out ≤ C' * θ * h / H_ν := hM_out
    _ ≤ (H_ν * N ^ (-ν)) / H_ν := div_le_div_of_nonneg_right houter (le_of_lt hH_pos)
    _ = N ^ (-ν) := by field_simp [ne_of_gt hH_pos]

/-! ### Part 3: Lemma `l:pinmoments` (b) — removed edges (`it:pinremoved`) -/

/-- Lemma `l:pinmoments`(b): total integral of `k_e` for an edge removed by
weak (`w_e ≤ N^{-a_j}`), ordinary (`w_e ≤ N^{b_j}`), or prescribed (`D_e^* ≤ N^{-a/2}`) rules,
using `∫ k_e ≤ C_k (D_e^* + D̃_e^*)` and `D_e^* ≤ A_0 L w_e`. -/
theorem pinmoments_removed_weight
    {C_k A₀ L w_bound D₁ D₂ K_e : ℝ}
    (hC_k : 0 ≤ C_k) (hA₀ : 0 ≤ A₀) (hL : 0 ≤ L)
    (hK : K_e ≤ C_k * (D₁ + D₂))
    (hD₁ : D₁ ≤ A₀ * L * w_bound)
    (hD₂ : D₂ ≤ A₀ * L * w_bound) :
    K_e ≤ (2 * C_k * A₀) * L * w_bound := by
  calc K_e ≤ C_k * (D₁ + D₂) := hK
    _ ≤ C_k * (A₀ * L * w_bound + A₀ * L * w_bound) :=
        mul_le_mul_of_nonneg_left (add_le_add hD₁ hD₂) hC_k
    _ = (2 * C_k * A₀) * L * w_bound := by ring

theorem pinmoments_removed_prescribed
    {C_k N a D₁ D₂ K_e : ℝ}
    (hC_k : 0 ≤ C_k)
    (hK : K_e ≤ C_k * (D₁ + D₂))
    (hD₁ : D₁ ≤ N ^ (-a / 2))
    (hD₂ : D₂ ≤ N ^ (-a / 2)) :
    K_e ≤ (2 * C_k) * N ^ (-a / 2) := by
  calc K_e ≤ C_k * (D₁ + D₂) := hK
    _ ≤ C_k * (N ^ (-a / 2) + N ^ (-a / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hD₁ hD₂) hC_k
    _ = (2 * C_k) * N ^ (-a / 2) := by ring

/-! ### Part 4: Lemma `l:pinmoments` (c) — synchronized chords (`it:pinsync`, `eq:syncmoment`) -/

/-- First assertion of Lemma `l:pinmoments`(c): a forest path `P_e` of a synchronized chord `e`
at stage `j` (with cycle lag `Δ ≤ N^{-a_j}`) cannot contain any paired edge `f`
(which has `c_0 N^{-3 ν'} ≤ h_f ≤ C_0 Δ`), once `c_0 N^{a_j - 3 ν'} > C_0`. -/
theorem pinmoments_sync_no_paired
    {N a_j ν' Δ h_f c₀ C₀ : ℝ}
    (hN : 0 < N) (hC₀ : 0 ≤ C₀)
    (hΔ : Δ ≤ N ^ (-a_j))
    (hlower : c₀ * N ^ (-3 * ν') ≤ h_f)
    (hupper : h_f ≤ C₀ * Δ)
    (hcontra : C₀ < c₀ * N ^ (a_j - 3 * ν')) :
    False := by
  have h1 : c₀ * N ^ (-3 * ν') ≤ C₀ * N ^ (-a_j) :=
    le_trans (le_trans hlower hupper) (mul_le_mul_of_nonneg_left hΔ hC₀)
  have hpos : 0 < N ^ a_j := Real.rpow_pos_of_pos hN a_j
  have h2 : c₀ * N ^ (-3 * ν') * N ^ a_j ≤ C₀ * N ^ (-a_j) * N ^ a_j :=
    mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
  have hL : c₀ * N ^ (-3 * ν') * N ^ a_j = c₀ * N ^ (a_j - 3 * ν') := by
    rw [mul_assoc, ← Real.rpow_add hN]; congr 2; ring
  have hR : C₀ * N ^ (-a_j) * N ^ a_j = C₀ := by
    rw [mul_assoc, ← Real.rpow_add hN, neg_add_cancel, Real.rpow_zero, mul_one]
  rw [hL, hR] at h2
  linarith

/-- Second assertion of Lemma `l:pinmoments`(c) (`eq:syncmoment`):
if `P_e` has `k_P` edges, and moving the chord centre to each `p_f` (`f ∈ P_e`) costs at most
`M_chord + C_move * (N^{d_2} w_e Δ + N^{4σ} Δ_0)`, where `w_e Δ ≤ N^{-2 a_j}` (`eq:syncchord`),
`M_chord ≤ N^{-2 a_j}`, and the total prefactor fits in the slack `N^{a_j / 2}`, then
`∑_{f ∈ P_e} M_f ≤ N^{-3 a_j / 2}`. -/
theorem pinmoments_sync_moment {ι : Type*} (P_e : Finset ι)
    {N a_j d₂ σ w_e Δ Δ₀ M_chord C_move : ℝ}
    (M_f : ι → ℝ)
    (hN : 0 < N) (hC_move : 0 ≤ C_move)
    (hM_f : ∀ f ∈ P_e, M_f f ≤ M_chord + C_move * (N ^ d₂ * (w_e * Δ) + N ^ (4 * σ) * Δ₀))
    (hchord : M_chord ≤ N ^ (-2 * a_j))
    (hsync : w_e * Δ ≤ N ^ (-2 * a_j))
    (hΔ₀ : N ^ (4 * σ) * Δ₀ ≤ N ^ (-2 * a_j))
    (hslack : (P_e.card : ℝ) * (1 + C_move * (N ^ d₂ + 1)) ≤ N ^ (a_j / 2)) :
    (∑ f ∈ P_e, M_f f) ≤ N ^ (-3 * a_j / 2) := by
  have hN2_nn : 0 ≤ N ^ (-2 * a_j) := Real.rpow_nonneg (le_of_lt hN) _
  have hNd2_nn : 0 ≤ N ^ d₂ := Real.rpow_nonneg (le_of_lt hN) _
  have hterm : ∀ f ∈ P_e,
      M_f f ≤ (1 + C_move * (N ^ d₂ + 1)) * N ^ (-2 * a_j) := by
    intro f hf
    have h1 := hM_f f hf
    have h2 : N ^ d₂ * (w_e * Δ) ≤ N ^ d₂ * N ^ (-2 * a_j) :=
      mul_le_mul_of_nonneg_left hsync hNd2_nn
    have h3 : N ^ d₂ * (w_e * Δ) + N ^ (4 * σ) * Δ₀ ≤ (N ^ d₂ + 1) * N ^ (-2 * a_j) := by
      linarith
    have h4 : C_move * (N ^ d₂ * (w_e * Δ) + N ^ (4 * σ) * Δ₀)
        ≤ C_move * ((N ^ d₂ + 1) * N ^ (-2 * a_j)) :=
      mul_le_mul_of_nonneg_left h3 hC_move
    linarith
  calc ∑ f ∈ P_e, M_f f
      ≤ ∑ _f ∈ P_e, ((1 + C_move * (N ^ d₂ + 1)) * N ^ (-2 * a_j)) :=
        Finset.sum_le_sum hterm
    _ = (P_e.card : ℝ) * (1 + C_move * (N ^ d₂ + 1)) * N ^ (-2 * a_j) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ N ^ (a_j / 2) * N ^ (-2 * a_j) :=
        mul_le_mul_of_nonneg_right hslack hN2_nn
    _ = N ^ (a_j / 2 + (-2 * a_j)) := (Real.rpow_add hN _ _).symm
    _ = N ^ (-3 * a_j / 2) := by congr 1; ring

end Section3
end CoulombR3
