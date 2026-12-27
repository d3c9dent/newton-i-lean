import Mathlib

/-!
# The `N⁻²⁰` time grid used in the proof of Proposition `p:test`

This file provides elementary facts about the grid of step `N⁻²⁰`: rounding a time down,
rounding an interval outwards, and the number of grid points in a bounded interval.
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section1

/-- The time-grid step `N⁻²⁰`. -/
noncomputable def timeGridStep (N : ℕ) : ℝ := ((N : ℝ) ^ 20)⁻¹

/-- The `k`-th grid point `k N⁻²⁰`. -/
noncomputable def timeGridPoint (N k : ℕ) : ℝ := (k : ℝ) * timeGridStep N

lemma timeGridStep_pos {N : ℕ} (hN : 1 ≤ N) : 0 < timeGridStep N := by
  unfold timeGridStep
  refine inv_pos.mpr ?_
  exact pow_pos (by exact_mod_cast hN) 20

lemma timeGridPoint_zero (N : ℕ) : timeGridPoint N 0 = 0 := by
  simp [timeGridPoint]

/-- A grid point can be chosen at or below any nonnegative time, with error less than one
grid step. -/
lemma exists_timeGridPoint_le (N : ℕ) (hN : 1 ≤ N) {s : ℝ} (hs : 0 ≤ s) :
    ∃ k : ℕ, timeGridPoint N k ≤ s ∧ s - timeGridPoint N k < timeGridStep N := by
  have hstep : 0 < timeGridStep N := timeGridStep_pos hN
  let k : ℕ := Nat.floor (s / timeGridStep N)
  refine ⟨k, ?_, ?_⟩
  · have hk : (k : ℝ) ≤ s / timeGridStep N := Nat.floor_le (div_nonneg hs hstep.le)
    calc timeGridPoint N k = (k : ℝ) * timeGridStep N := rfl
      _ ≤ (s / timeGridStep N) * timeGridStep N :=
        mul_le_mul_of_nonneg_right hk hstep.le
      _ = s := div_mul_cancel₀ s (ne_of_gt hstep)
  · have hlt : s / timeGridStep N < (k : ℝ) + 1 := by
      simpa [k] using Nat.lt_floor_add_one (s / timeGridStep N)
    have hle : s < ((k : ℝ) + 1) * timeGridStep N := by
      calc s = (s / timeGridStep N) * timeGridStep N := by
            rw [div_mul_cancel₀ s (ne_of_gt hstep)]
        _ < ((k : ℝ) + 1) * timeGridStep N :=
            mul_lt_mul_of_pos_right hlt hstep
    have hk' : timeGridPoint N k + timeGridStep N = ((k : ℝ) + 1) * timeGridStep N := by
      unfold timeGridPoint; ring
    linarith

/-- A grid point can be chosen at or above any time, with error at most one grid step. -/
lemma exists_timeGridPoint_ge (N : ℕ) (hN : 1 ≤ N) {s : ℝ} (hs : 0 ≤ s) :
    ∃ k : ℕ, s ≤ timeGridPoint N k ∧ timeGridPoint N k - s ≤ timeGridStep N := by
  have hstep : 0 < timeGridStep N := timeGridStep_pos hN
  let k : ℕ := Nat.ceil (s / timeGridStep N)
  refine ⟨k, ?_, ?_⟩
  · have hk : s / timeGridStep N ≤ (k : ℝ) := Nat.le_ceil (s / timeGridStep N)
    calc s = (s / timeGridStep N) * timeGridStep N := by
          rw [div_mul_cancel₀ s (ne_of_gt hstep)]
      _ ≤ (k : ℝ) * timeGridStep N := mul_le_mul_of_nonneg_right hk hstep.le
      _ = timeGridPoint N k := rfl
  · have hlt : (k : ℝ) < s / timeGridStep N + 1 := by
      simpa [k] using Nat.ceil_lt_add_one (div_nonneg hs hstep.le)
    have hle : (k : ℝ) * timeGridStep N < (s / timeGridStep N + 1) * timeGridStep N :=
      mul_lt_mul_of_pos_right hlt hstep
    have heq : (s / timeGridStep N + 1) * timeGridStep N = s + timeGridStep N := by
      rw [add_mul, div_mul_cancel₀ s (ne_of_gt hstep), one_mul]
    have : timeGridPoint N k < s + timeGridStep N := by
      unfold timeGridPoint; rw [heq] at hle; exact hle
    linarith

/-- Rounding an interval outwards to grid points increases its length by at most two grid
steps. -/
lemma exists_timeGridInterval (N : ℕ) (hN : 1 ≤ N) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ ka kb : ℕ, timeGridPoint N ka ≤ a ∧ b ≤ timeGridPoint N kb ∧
      timeGridPoint N kb - timeGridPoint N ka ≤ (b - a) + 2 * timeGridStep N := by
  have hstep : 0 < timeGridStep N := timeGridStep_pos hN
  obtain ⟨ka, hka_le, hka_err⟩ := exists_timeGridPoint_le N hN ha
  obtain ⟨kb, hkb_ge, hkb_err⟩ := exists_timeGridPoint_ge N hN (ha.trans hab)
  refine ⟨ka, kb, hka_le, hkb_ge, ?_⟩
  linarith

end Section1
end CoulombR3
