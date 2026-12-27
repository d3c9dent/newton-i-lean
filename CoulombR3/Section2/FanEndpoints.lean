import CoulombR3.Section1.NetCorollary
import CoulombR3.Section1.TimeGrid

/-!
# Deterministic endpoint budget for Proposition `p:fan`

Lemma `l:poly` supplies at most `N^{C₂}` representatives of a test group.
The time grid of step `N^{-20}` has at most `N^{21}` points in `[0, 1]`.
The product is at most `N^{C₄}` pairs, with `C₄` depending only on the test-group bounds.
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section2

open Section1

set_option autoImplicit false

/-- Grid times in `[0, 1]`, squared net size, and the resulting `N^{C₄}` pair budget. -/
theorem fan_endpoint_pair_budget {k_star : ℕ} (E : ℝ → R3 → R3) (L₀ C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax)
    (hE_bound : ∀ t x, ‖E t x‖ ≤ Emax)
    (hE_lip : ∀ t x y, ‖E t x - E t y‖ ≤ L₀ * ‖x - y‖) :
    ∃ (C : ℝ) (C4 : ℕ), 0 < C ∧ ∀ (k : ℕ), k ≤ k_star →
      ∀ (N : ℕ), 3 ≤ N →
        ∀ b : ℝ, (N : ℝ)⁻¹ ≤ b → b ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) →
          ∀ s : ℝ, 0 < s → s ≤ 1 →
            ∃ (M : ℕ) (reps : Fin M → TestGroup k),
              ((Nat.floor ((N : ℝ) ^ (20 : ℕ)) + 1 : ℕ) : ℝ) * ((M : ℝ) * (M : ℝ)) ≤
                (N : ℝ) ^ (C4 : ℝ) ∧
              (∀ r, IsNetGroup E L₀ C₀ Emax b (N : ℝ) s (reps r).cls (reps r)) ∧
              ∀ (cls : Fin k → ℕ) (TG : TestGroup k),
                IsNetGroup E L₀ C₀ Emax b (N : ℝ) s cls TG →
                ∃ r : Fin M,
                  (∀ i j, (reps r).cls i = (reps r).cls j ↔ TG.cls i = TG.cls j) ∧
                  (∀ i, ∀ t ∈ Icc 0 s, ‖TG.x i t - (reps r).x i t‖ ≤ C * b) ∧
                  (∀ i, ∀ t ∈ Icc 0 s, ‖TG.v i t - (reps r).v i t‖ ≤ C * b) := by
  obtain ⟨C, C₂, hC, hC₂, hnet⟩ :=
    lemma_1_5_net (k_star := k_star) E L₀ C₀ Emax hL₀ hC₀ hEmax hE_bound hE_lip
  refine ⟨C, Nat.ceil (21 + 2 * C₂), hC, ?_⟩
  intro k hk N hN3 b hb1 hb2 s hs hs1
  obtain ⟨M, reps, hM, hrep, hcov⟩ :=
    hnet k hk (N : ℝ) s b (by exact_mod_cast hN3) hs hs1 hb1 hb2
  refine ⟨M, reps, ?_, hrep, hcov⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hpow21 : (N : ℝ) ^ (20 : ℕ) + 1 ≤ (N : ℝ) ^ (21 : ℕ) := by
    have hge : (1 : ℝ) ≤ (N : ℝ) ^ (20 : ℕ) := one_le_pow₀ hN1
    calc (N : ℝ) ^ (20 : ℕ) + 1 ≤ (N : ℝ) ^ (20 : ℕ) + (N : ℝ) ^ (20 : ℕ) := by linarith
      _ = 2 * (N : ℝ) ^ (20 : ℕ) := by ring
      _ ≤ (N : ℝ) * (N : ℝ) ^ (20 : ℕ) :=
          mul_le_mul_of_nonneg_right hN2 (pow_nonneg hNpos.le 20)
      _ = (N : ℝ) ^ (21 : ℕ) := by
          rw [pow_succ]
          ring
  have hfloor : ((Nat.floor ((N : ℝ) ^ (20 : ℕ)) : ℕ) : ℝ) ≤ (N : ℝ) ^ (20 : ℕ) :=
    Nat.floor_le (pow_nonneg hNpos.le 20)
  have hcard : ((Nat.floor ((N : ℝ) ^ (20 : ℕ)) + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (21 : ℕ) := by
    have hcast : ((Nat.floor ((N : ℝ) ^ (20 : ℕ)) + 1 : ℕ) : ℝ) =
        ((Nat.floor ((N : ℝ) ^ (20 : ℕ)) : ℕ) : ℝ) + 1 := by
      norm_cast
    linarith
  have hsq : (M : ℝ) * (M : ℝ) ≤ (N : ℝ) ^ (2 * C₂) := by
    have hmul := mul_le_mul hM hM (by positivity) (Real.rpow_nonneg hNpos.le C₂)
    have hre : (N : ℝ) ^ C₂ * (N : ℝ) ^ C₂ = (N : ℝ) ^ (2 * C₂) := by
      rw [← Real.rpow_add hNpos]
      congr 1
      ring
    exact hmul.trans_eq hre
  have hprod : ((Nat.floor ((N : ℝ) ^ (20 : ℕ)) + 1 : ℕ) : ℝ) * ((M : ℝ) * (M : ℝ)) ≤
      (N : ℝ) ^ (21 + 2 * C₂) := by
    have hstep := mul_le_mul hcard hsq (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg hNpos.le 21)
    have hre : (N : ℝ) ^ (21 : ℕ) * (N : ℝ) ^ (2 * C₂) = (N : ℝ) ^ (21 + 2 * C₂) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hNpos]
      congr 1
    exact hstep.trans_eq hre
  have hceil : 21 + 2 * C₂ ≤ (Nat.ceil (21 + 2 * C₂) : ℝ) := Nat.le_ceil _
  exact hprod.trans (Real.rpow_le_rpow_of_exponent_le hN1 hceil)

end Section2
end CoulombR3
