import CoulombR3.Section1.NetAllClasses

/-!
# The polynomial net corollary (`l:poly`)

The scale-dependent theorem `net_cover_strong` / `net_cover_all_classes_le` contains the
paper's polynomial net bound as the special case `δ = 1`.  This file records that corollary.
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section1

/-- **Lemma `l:poly` (polynomial net form).**  For fixed `s` and `b`, all test groups in a
fixed field class with at most `k_star` particles admit at most `N^{C₂}` representatives
with position and velocity error `C b`. -/
theorem lemma_1_5_net {k_star : ℕ} (E : ℝ → R3 → R3) (L₀ C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax)
    (hE_bound : ∀ t x, ‖E t x‖ ≤ Emax)
    (hE_lip : ∀ t x y, ‖E t x - E t y‖ ≤ L₀ * ‖x - y‖) :
    ∃ C C₂ : ℝ, 0 < C ∧ 0 < C₂ ∧
      ∀ (k : ℕ), k ≤ k_star →
        ∀ (N s b : ℝ), 3 ≤ N → 0 < s → s ≤ 1 →
          N⁻¹ ≤ b → b ≤ N ^ (-(1 / 3 : ℝ)) →
            ∃ (M : ℕ) (reps : Fin M → TestGroup k),
              (M : ℝ) ≤ (N : ℝ) ^ C₂ ∧
              (∀ r, IsNetGroup E L₀ C₀ Emax b N s (reps r).cls (reps r)) ∧
              ∀ (cls : Fin k → ℕ) (TG : TestGroup k),
                IsNetGroup E L₀ C₀ Emax b N s cls TG →
                ∃ r : Fin M,
                  (∀ i j, (reps r).cls i = (reps r).cls j ↔ TG.cls i = TG.cls j) ∧
                  (∀ i, ∀ t ∈ Icc 0 s, ‖TG.x i t - (reps r).x i t‖ ≤ C * b) ∧
                  (∀ i, ∀ t ∈ Icc 0 s, ‖TG.v i t - (reps r).v i t‖ ≤ C * b) := by
  obtain ⟨C, Cexp, hC, hCexp, hnet⟩ :=
    net_cover_all_classes_le (k_star := k_star) E L₀ C₀ Emax hL₀ hC₀ hEmax hE_bound hE_lip
  refine ⟨C, 2 * Cexp, hC, by positivity, ?_⟩
  intro k hk N s b hN hs hs1 hb1 hb2
  obtain ⟨M, reps, hM, hrep, hcov⟩ :=
    hnet k hk N s b hN hs hs1 hb1 hb2 1 (by
      have : (0 : ℝ) < N := by linarith
      simpa using inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ N)) le_rfl
  refine ⟨M, reps, ?_, hrep, ?_⟩
  · have hNpos : (0 : ℝ) < N := by linarith
    have hExp1 : Real.exp 1 < (N : ℝ) :=
      (Real.exp_one_lt_three).trans_le hN
    have hlog1 : (1 : ℝ) ≤ Real.log N := by
      exact le_of_lt ((Real.lt_log_iff_exp_lt hNpos).mpr hExp1)
    have hM' : (M : ℝ) ≤ Real.exp (Cexp * (Real.log N + 1)) := by simpa using hM
    have hstep : Cexp * (Real.log N + 1) ≤ Cexp * (2 * Real.log N) := by
      refine mul_le_mul_of_nonneg_left ?_ hCexp.le
      linarith
    calc (M : ℝ) ≤ Real.exp (Cexp * (Real.log N + 1)) := hM'
      _ ≤ Real.exp (Cexp * (2 * Real.log N)) := Real.exp_le_exp.mpr hstep
      _ = (N : ℝ) ^ (2 * Cexp) := by
          rw [Real.rpow_def_of_pos hNpos]
          congr 1
          ring
  · intro cls TG hTG
    obtain ⟨r, hcls, hx, hv⟩ := hcov cls TG hTG
    refine ⟨r, hcls, ?_, ?_⟩
    · simpa using hx
    · simpa using hv

end Section1
end CoulombR3
