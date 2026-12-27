import CoulombR3.Section2.Rough
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped ENNReal

namespace CoulombR3.Section2

set_option maxHeartbeats 1000000 in
/-- Fixed polylogarithmic losses from the long-cut density bounds are
absorbed by the polynomial slack in the two branch costs. -/
theorem rough_long_cost_with_logs (A D q s : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∀ᶠ N : ℝ in atTop,
      let δ := roughDelta N
      let η := δ ^ (150 : ℝ)
      A * Real.log N ^ q * δ ≤ δ ^ (1 / 2 : ℝ) ∧
      D * Real.log N ^ s * (η ^ 2 * δ ^ (-40 : ℝ)) ≤ δ ^ (1 / 2 : ℝ) := by
  have hb := (isLittleO_log_rpow_rpow_atTop (s := 1 / 6000) q
    (by norm_num)).const_mul_left A
  have hg := (isLittleO_log_rpow_rpow_atTop (s := 173 / 2000) s
    (by norm_num)).const_mul_left D
  filter_upwards [hb.bound (show (0 : ℝ) < 1 by norm_num),
    hg.bound (show (0 : ℝ) < 1 by norm_num),
    eventually_ge_atTop (1 : ℝ)] with N hb hg hN
  intro δ η
  have hN₀ : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN
  norm_num [Real.norm_of_nonneg (Real.rpow_nonneg hN₀.le _), Real.norm_of_nonneg
    (mul_nonneg hA (Real.rpow_nonneg hlog _))] at hb
  norm_num [Real.norm_of_nonneg (Real.rpow_nonneg hN₀.le _), Real.norm_of_nonneg
    (mul_nonneg hD (Real.rpow_nonneg hlog _))] at hg
  have hδ : 0 < δ := Real.rpow_pos_of_pos hN₀ _
  have hnorm : δ ^ (1 / 2 : ℝ) = N ^ (-(1 / 6000) : ℝ) := by
    dsimp only [δ,roughDelta]
    rw [← Real.rpow_mul hN₀.le]
    congr 1
    norm_num
  have he : η ^ 2 * δ ^ (-40 : ℝ) = N ^ (-(260 / 3000) : ℝ) := by
    rw [← Real.rpow_natCast, show ↑(2 : ℕ) = (2 : ℝ) by norm_num]
    dsimp only [η]
    rw [← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]
    dsimp only [δ,roughDelta]
    rw [← Real.rpow_mul hN₀.le]
    congr 1
    norm_num
  rw [hnorm,he]
  constructor
  · calc
      _ ≤ N ^ (1 / 6000 : ℝ) * δ := mul_le_mul_of_nonneg_right hb hδ.le
      _ = _ := by
        dsimp only [δ,roughDelta]
        rw [← Real.rpow_add hN₀]
        congr 1
        norm_num
  · calc
      _ ≤ N ^ (173 / 2000 : ℝ) * N ^ (-(260 / 3000) : ℝ) :=
        mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg hN₀.le _)
      _ = _ := by
        rw [← Real.rpow_add hN₀]
        congr 1
        norm_num

end CoulombR3.Section2
