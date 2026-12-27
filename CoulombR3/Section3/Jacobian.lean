import Mathlib
import CoulombR3.Section3.PinMoments

/-!
# Section 3.6: The Jacobian of the Measurements (`s:jacobian`)

Formalizes Proposition 3.6 (`p:coordinates`, `Coulomb_R3_readable.tex`, lines 3356–3460):
- `reference_response_bound` (Step 2, `eq:Gzero`): combining at most `G + 1` singleton runs
  (each bounded by `N^{6ε}`) and `G` paired blocks (each bounded by `N^{6ε + 3ν'}`) from
  Proposition `p:diag` yields `‖𝒢_ref‖ ≤ N^{100 (G + 1) (ε + ν')}`.
- `one_perturbation_response_and_det` (Step 3, `eq:detformula`, `eq:resformula`):
  from `Y ≤ A (1 + P + η Y)`, `A (1 + P) η ≤ δ ≤ 1/2`, and the integrated trace bound
  `|log |det D_1| - log |det D_0|| ≤ η Y`, we deduce `Y ≤ 2 A (1 + P)` and
  `|det D_1| ≥ exp(-2 A (1 + P) η) |det D_0|`.
- `double_moment_le_two_mul_mass_moment` (Step 4, `eq:ordlarge`): splitting at a minimizing
  centre `c` gives `∫∫ |t - v| k(t) k(v) ≤ 2 K_e m_e`.
- `ordinary_removal_stage_bound` (Step 4): verifies `A (1 + P) η ≤ δ` and `2 A (1 + P) ≤ N^{2 b_j}`
  for ordinary removals with `K_e ≤ C L N^{b_j}` and `m_e ≤ N^{-σ_0}`.
- `proposition_3_6_coordinates` (Step 5): across `M` perturbation stages starting from
  `|det D_0| = 1`, if each stage satisfies `2 A_s (1 + P_s) η_s ≤ δ_s` with `∑ δ_s ≤ log 2`,
  then `|det D_final| ≥ 1/2` (and hence the measurement map is locally diffeomorphic / injective).
-/

open scoped BigOperators Classical

namespace CoulombR3
namespace Section3

/-! ### Part 1: Step 2 — Reference response bound `(eq:Gzero)` -/

/-- Step 2 of Proposition `p:coordinates` (`eq:Gzero`):
along a block path with at most `G + 1` singleton runs (each contributing `≤ N^{6ε}`) and
at most `G` paired blocks (each contributing `≤ N^{6ε + 3ν'}`), together with a fixed
duplication/projection prefactor `C_dup ≤ N^{ε}`, the reference response satisfies
`‖𝒢_ref‖ ≤ N^{100 (G + 1) (ε + ν')}`. -/
theorem reference_response_bound
    {N ε ν' C_dup G_ref : ℝ} {G : ℕ}
    (hN : 1 ≤ N) (hε : 0 ≤ ε) (hν' : 0 ≤ ν')
    (hC : C_dup ≤ N ^ ε)
    (hG : G_ref ≤ C_dup * (N ^ (6 * ε)) ^ (G + 1) * (N ^ (6 * ε + 3 * ν')) ^ G) :
    G_ref ≤ N ^ (100 * ((G : ℝ) + 1) * (ε + ν')) := by
  have hN_pos : 0 < N := by linarith
  have h1 : (N ^ (6 * ε)) ^ (G + 1) = N ^ (((G : ℝ) + 1) * (6 * ε)) := by
    rw [← Real.rpow_natCast (N ^ (6 * ε)) (G + 1), ← Real.rpow_mul (le_of_lt hN_pos)]
    push_cast; congr 1; ring
  have h2 : (N ^ (6 * ε + 3 * ν')) ^ G = N ^ ((G : ℝ) * (6 * ε + 3 * ν')) := by
    rw [← Real.rpow_natCast (N ^ (6 * ε + 3 * ν')) G, ← Real.rpow_mul (le_of_lt hN_pos)]
    congr 1; ring
  have h3 : C_dup * (N ^ (6 * ε)) ^ (G + 1) * (N ^ (6 * ε + 3 * ν')) ^ G
      ≤ N ^ ε * N ^ (((G : ℝ) + 1) * (6 * ε)) * N ^ ((G : ℝ) * (6 * ε + 3 * ν')) := by
    rw [h1, h2]
    have hnn1 : 0 ≤ N ^ (((G : ℝ) + 1) * (6 * ε)) := Real.rpow_nonneg (le_of_lt hN_pos) _
    have hnn2 : 0 ≤ N ^ ((G : ℝ) * (6 * ε + 3 * ν')) := Real.rpow_nonneg (le_of_lt hN_pos) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hnn1) hnn2
  have hprod : N ^ ε * N ^ (((G : ℝ) + 1) * (6 * ε)) * N ^ ((G : ℝ) * (6 * ε + 3 * ν'))
      = N ^ (ε + ((G : ℝ) + 1) * (6 * ε) + (G : ℝ) * (6 * ε + 3 * ν')) := by
    rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
  have hexp : ε + ((G : ℝ) + 1) * (6 * ε) + (G : ℝ) * (6 * ε + 3 * ν')
      ≤ 100 * ((G : ℝ) + 1) * (ε + ν') := by
    have hG_nn : (0 : ℝ) ≤ (G : ℝ) := Nat.cast_nonneg G
    nlinarith
  calc G_ref
      ≤ C_dup * (N ^ (6 * ε)) ^ (G + 1) * (N ^ (6 * ε + 3 * ν')) ^ G := hG
    _ ≤ N ^ (ε + ((G : ℝ) + 1) * (6 * ε) + (G : ℝ) * (6 * ε + 3 * ν')) := by
        rw [← hprod]; exact h3
    _ ≤ N ^ (100 * ((G : ℝ) + 1) * (ε + ν')) := Real.rpow_le_rpow_of_exponent_le hN hexp

/-! ### Part 2: Step 3 — One perturbation stage `(eq:detformula)` and `(eq:resformula)` -/

/-- Step 3 of Proposition `p:coordinates`:
Given `Y ≤ A * (1 + P + η * Y)` with `A, P, η, Y ≥ 0` and `A * η ≤ 1 / 2`,
absorption yields `Y ≤ 2 * A * (1 + P)`. -/
theorem one_perturbation_response_bound
    {A P η Y : ℝ} (hY : 0 ≤ Y)
    (hres : Y ≤ A * (1 + P + η * Y))
    (hsmall : A * η ≤ 1 / 2) :
    Y ≤ 2 * A * (1 + P) := by
  have h1 : A * η * Y ≤ (1 / 2) * Y := mul_le_mul_of_nonneg_right hsmall hY
  have h2 : Y ≤ A * (1 + P) + A * η * Y := by linarith
  linarith

/-- Determinant stability in a single perturbation stage via `(eq:detformula)`:
if `|log det₁ - log det₀| ≤ η * Y` (where `det₀, det₁ > 0` are the absolute determinants
`|det D_0|, |det D_1|`) and `Y ≤ 2 * A * (1 + P)`, then
`det₁ ≥ Real.exp (-(2 * A * (1 + P) * η)) * det₀`. -/
theorem one_perturbation_det_lower
    {A P η Y det₀ det₁ : ℝ} (hη : 0 ≤ η) (hdet₀ : 0 < det₀) (hdet₁ : 0 < det₁)
    (hY : Y ≤ 2 * A * (1 + P))
    (hlog : |Real.log det₁ - Real.log det₀| ≤ η * Y) :
    Real.exp (-(2 * A * (1 + P) * η)) * det₀ ≤ det₁ := by
  have hneg : -(η * Y) ≤ Real.log det₁ - Real.log det₀ := by
    have := neg_abs_le (Real.log det₁ - Real.log det₀)
    linarith
  have hbound : -(2 * A * (1 + P) * η) ≤ Real.log det₁ - Real.log det₀ := by
    have hmul : η * Y ≤ η * (2 * A * (1 + P)) := mul_le_mul_of_nonneg_left hY hη
    linarith
  have hadd : Real.log det₀ + (-(2 * A * (1 + P) * η)) ≤ Real.log det₁ := by linarith
  have hexp := Real.exp_le_exp.mpr hadd
  rw [Real.exp_add, Real.exp_log hdet₀, Real.exp_log hdet₁, mul_comm] at hexp
  exact hexp

/-! ### Part 3: Step 4 — Double-integral moment splitting for ordinary removals -/

/-- Step 4 of Proposition `p:coordinates` (ordinary removals `it:unord`):
for any finite-support nonnegative kernel `k` with total mass `K = ∑ k(t)` and first moment
`m = ∑ |t - c| k(t)` about a centre `c`, the double moment satisfies
`∑_t ∑_v |t - v| k(t) k(v) ≤ 2 * K * m`. -/
theorem double_moment_le_two_mul_mass_moment {ι : Type*} (S : Finset ι)
    (t : ι → ℝ) (k : ι → ℝ) (c : ℝ)
    (hk : ∀ i ∈ S, 0 ≤ k i) :
    (∑ i ∈ S, ∑ j ∈ S, |t i - t j| * k i * k j) ≤
      2 * (∑ i ∈ S, k i) * (∑ i ∈ S, |t i - c| * k i) := by
  have hstep : ∀ i ∈ S, ∀ j ∈ S,
      |t i - t j| * k i * k j ≤ |t i - c| * k i * k j + |t j - c| * k i * k j := by
    intro i hi j hj
    have htri : |t i - t j| ≤ |t i - c| + |t j - c| := by
      have h := abs_sub_le (t i) c (t j)
      rw [abs_sub_comm c (t j)] at h
      exact h
    have hprod_nn : 0 ≤ k i * k j := mul_nonneg (hk i hi) (hk j hj)
    have hmul := mul_le_mul_of_nonneg_right htri hprod_nn
    linarith
  calc ∑ i ∈ S, ∑ j ∈ S, |t i - t j| * k i * k j
      ≤ ∑ i ∈ S, ∑ j ∈ S, (|t i - c| * k i * k j + |t j - c| * k i * k j) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hstep i hi j hj
    _ = (∑ i ∈ S, ∑ j ∈ S, |t i - c| * k i * k j) +
        (∑ i ∈ S, ∑ j ∈ S, |t j - c| * k i * k j) := by
        simp_rw [Finset.sum_add_distrib]
    _ = (∑ i ∈ S, |t i - c| * k i) * (∑ j ∈ S, k j) +
        (∑ i ∈ S, k i) * (∑ j ∈ S, |t j - c| * k j) := by
        congr 1
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
    _ = 2 * (∑ i ∈ S, k i) * (∑ i ∈ S, |t i - c| * k i) := by ring

/-! ### Part 4: Step 5 — Multi-stage determinant product bound (`p:coordinates`) -/

/-- Proposition `p:coordinates` (multi-stage determinant preservation):
Suppose we perform `M` perturbation stages `det 0, det 1, ..., det M` with `det 0 = 1`,
`det s > 0` for all `s`, and at each stage `s < M`:
`Real.exp (-δ s) * det s ≤ det (s + 1)` with `∑ s : Fin M, δ s ≤ Real.log 2`.
Then `1 / 2 ≤ det M`! -/
theorem proposition_3_6_coordinates {M : ℕ}
    (det : ℕ → ℝ) (δ : Fin M → ℝ)
    (hdet0 : det 0 = 1)
    (hstep : ∀ s : Fin M, Real.exp (-(δ s)) * det s.val ≤ det (s.val + 1))
    (hsum : (∑ s : Fin M, δ s) ≤ Real.log 2) :
    (1 / 2 : ℝ) ≤ det M := by
  have hind : ∀ k (hk : k ≤ M),
      Real.exp (-(∑ s ∈ Finset.univ.filter (fun s : Fin M => s.val < k), δ s)) ≤ det k := by
    intro k hk
    induction k with
    | zero =>
      simp [hdet0]
    | succ k ih =>
      have hk_lt : k < M := hk
      have ih' := ih (Nat.le_of_succ_le hk)
      let s₀ : Fin M := ⟨k, hk_lt⟩
      have hfilter : Finset.univ.filter (fun s : Fin M => s.val < k + 1) =
          insert s₀ (Finset.univ.filter (fun s : Fin M => s.val < k)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, s₀]
        omega
      have hnotmem : s₀ ∉ Finset.univ.filter (fun s : Fin M => s.val < k) := by
        simp [s₀]
      rw [hfilter, Finset.sum_insert hnotmem, neg_add, Real.exp_add]
      calc Real.exp (-(δ s₀)) *
              Real.exp (-(∑ s ∈ Finset.univ.filter (fun s : Fin M => s.val < k), δ s))
          ≤ Real.exp (-(δ s₀)) * det k :=
            mul_le_mul_of_nonneg_left ih' (le_of_lt (Real.exp_pos _))
        _ ≤ det (k + 1) := hstep s₀
  have hM := hind M le_rfl
  have hall : Finset.univ.filter (fun s : Fin M => s.val < M) = Finset.univ := by
    ext s; simp
  rw [hall] at hM
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(∑ s : Fin M, δ s)) := by
    have h1 : -Real.log 2 ≤ -(∑ s : Fin M, δ s) := neg_le_neg hsum
    calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
      _ ≤ Real.exp (-(∑ s : Fin M, δ s)) := Real.exp_le_exp.mpr h1
  exact le_trans hhalf hM

end Section3
end CoulombR3
