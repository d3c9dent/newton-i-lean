import CoulombR3.Section1.Probe

/-!
# Probe-cutoff geometry for the Step 4 transfer

A small deterministic comparison between the cutoffs `b_j` at scales `R` and `4R` when the
probe velocities differ by at most `√R`.
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section1

/-- If two probe velocities differ by at most `σ ≤ √R`, then the scale-`4R` cutoff of the
first is at most twice the scale-`R` cutoff of the second. -/
lemma probeB_four_le_two_mul_of_perturb {R σ : ℝ} (hR : 0 ≤ R) (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ Real.sqrt R) {v₁ v₂ U : ℝ → R3} {t : ℝ}
    (hvel : ‖v₁ t - v₂ t‖ ≤ σ) :
    probeB (4 * R) v₁ U t ≤ 2 * probeB R v₂ U t := by
  have hsqrt : Real.sqrt (4 * R) = 2 * Real.sqrt R := by
    rw [show (4 : ℝ) * R = 2 ^ 2 * R by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  set M : ℝ := max (Real.sqrt R) ‖v₂ t - U t‖ with hMdef
  have hMnn : 0 ≤ M := le_trans (Real.sqrt_nonneg R) (le_max_left _ _)
  have hM1 : Real.sqrt R ≤ M := le_max_left _ _
  have hM2 : ‖v₂ t - U t‖ ≤ M := le_max_right _ _
  have hvel' : ‖v₁ t - U t‖ ≤ ‖v₂ t - U t‖ + σ := by
    have hsplit : v₁ t - U t = (v₁ t - v₂ t) + (v₂ t - U t) := by abel
    rw [hsplit]
    calc ‖(v₁ t - v₂ t) + (v₂ t - U t)‖
        ≤ ‖v₁ t - v₂ t‖ + ‖v₂ t - U t‖ := norm_add_le _ _
      _ ≤ σ + ‖v₂ t - U t‖ := by gcongr
      _ = ‖v₂ t - U t‖ + σ := by ring
  have hmax : max (Real.sqrt (4 * R)) ‖v₁ t - U t‖ ≤ 2 * M := by
    rw [hsqrt]
    refine max_le ?_ ?_
    · nlinarith [hM1]
    · have hσ_le : σ ≤ M := hσ.trans hM1
      nlinarith [hM2, hσ_le]
  have hmin : min 1 (max (Real.sqrt (4 * R)) ‖v₁ t - U t‖) ≤ 2 * min 1 M := by
    have h1 : min 1 (max (Real.sqrt (4 * R)) ‖v₁ t - U t‖) ≤ min 1 (2 * M) :=
      min_le_min_left 1 hmax
    have h2 : min 1 (2 * M) ≤ 2 * min 1 M := by
      by_cases hM : M ≤ 1
      · have hminM : min 1 M = M := min_eq_right hM
        rw [hminM]
        exact (min_le_right 1 (2 * M)).trans_eq (by ring)
      · have hMge : 1 ≤ M := le_of_not_ge hM
        have hminM : min 1 M = 1 := min_eq_left hMge
        rw [hminM]
        have hle1 : min 1 (2 * M) ≤ 1 := min_le_left _ _
        nlinarith
    exact h1.trans h2
  unfold probeB
  simpa [hMdef] using hmin

/-- The corresponding scale-`4R` cutoff gives the reciprocal comparison for `d`. -/
lemma probeD_scale_four_ge_two_mul_of_perturb {R σ : ℝ} (hR : 0 < R) (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ Real.sqrt R) {v₁ v₂ U : ℝ → R3} {t : ℝ}
    (hvel : ‖v₁ t - v₂ t‖ ≤ σ) :
    2 * probeD R v₂ U t ≤ probeD (4 * R) v₁ U t := by
  have hb := probeB_four_le_two_mul_of_perturb (U := U) hR.le hσ0 hσ hvel
  have hb1 : 0 < probeB R v₂ U t := probeB_pos hR v₂ U t
  have hb2 : 0 < probeB (4 * R) v₁ U t := probeB_pos (by positivity) v₁ U t
  unfold probeD
  have h2 : 2 * (R / probeB R v₂ U t) = (2 * R) / probeB R v₂ U t := by ring
  rw [h2, div_le_div_iff₀ hb1 hb2]
  nlinarith [hb, hR]

end Section1
end CoulombR3
