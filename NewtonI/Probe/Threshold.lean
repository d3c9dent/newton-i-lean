import NewtonI.Probe.Member
 
/-! Newton-I, §3.2. Adapted from CoulombR3.Section1.ProbeSingle.
The characteristics follow the attractive field. -/
open scoped BigOperators Classical ENNReal
open MeasureTheory ProbabilityTheory Set
open CoulombR3.Section1
namespace NewtonI
universe u
set_option maxHeartbeats 1500000

/-- On a shell where `b > Q/2` with `Q > 2√R`, the velocity difference is at least `Q/2`. -/
lemma pull_half_le_norm_of_probeB_gt {R Q : ℝ}
    (hQ : 2 * Real.sqrt R < Q) {X' U : ℝ → R3} {t : ℝ}
    (h : Q / 2 < probeB R X' U t) :
    Q / 2 ≤ ‖X' t - U t‖ := by
  unfold probeB at h
  have hsqrt : Real.sqrt R < Q / 2 := by linarith
  by_contra hlt
  push Not at hlt
  have hmax : max (Real.sqrt R) ‖X' t - U t‖ ≤ Q / 2 := max_le hsqrt.le hlt.le
  have hmin : min 1 (max (Real.sqrt R) ‖X' t - U t‖) ≤ max (Real.sqrt R) ‖X' t - U t‖ :=
    min_le_right _ _
  linarith

/-- For `N ≥ 256`, `R ≥ N^{-1/2}` implies `4 ≤ N R √R`. -/
lemma pull_four_le_NmulRsqrt {N R : ℝ} (hN : (256 : ℝ) ≤ N)
    (hR0 : 0 < R) (hR : N ^ (-(1 / 2 : ℝ)) ≤ R) :
    4 ≤ N * R * Real.sqrt R := by
  have hNpos : 0 < N := by linarith
  have hsqrt_ge : N ^ (-(1 / 4 : ℝ)) ≤ Real.sqrt R := by
    have h2 : N ^ (-(1 / 4 : ℝ)) = Real.sqrt (N ^ (-(1 / 2 : ℝ))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
      norm_num
    rw [h2]
    exact Real.sqrt_le_sqrt hR
  have hprod : N ^ (-(1 / 2 : ℝ)) * N ^ (-(1 / 4 : ℝ)) ≤ R * Real.sqrt R :=
    mul_le_mul hR hsqrt_ge (Real.rpow_nonneg hNpos.le _) hR0.le
  have hfirst : N * N ^ (-(1 / 2 : ℝ)) = N ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_add hNpos (1 : ℝ) (-(1 / 2 : ℝ))
    rw [show (1 : ℝ) + -(1 / 2) = (1 / 2) by norm_num] at h
    simpa [Real.rpow_one] using h.symm
  have hsecond : N ^ (1 / 2 : ℝ) * N ^ (-(1 / 4 : ℝ)) = N ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_add hNpos (1 / 2 : ℝ) (-(1 / 4 : ℝ))
    rw [show (1 / 2 : ℝ) + -(1 / 4) = (1 / 4) by norm_num] at h
    exact h.symm
  have hNprod : N * (N ^ (-(1 / 2 : ℝ)) * N ^ (-(1 / 4 : ℝ))) = N ^ (1 / 4 : ℝ) := by
    rw [← mul_assoc, hfirst, hsecond]
  have hNprod_le : N * (N ^ (-(1 / 2 : ℝ)) * N ^ (-(1 / 4 : ℝ))) ≤
      N * (R * Real.sqrt R) :=
    mul_le_mul_of_nonneg_left hprod hNpos.le
  have hNmul : N * (R * Real.sqrt R) = N * R * Real.sqrt R := by ring
  rw [hNmul] at hNprod_le
  rw [hNprod] at hNprod_le
  have h4 : (4 : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
    have hNpow : (4 : ℝ) ^ 4 ≤ N := by
      norm_num
      exact_mod_cast hN
    have hrpow : (N ^ (1 / 4 : ℝ)) ^ 4 = N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      norm_num
    have hpow_le : (4 : ℝ) ^ 4 ≤ (N ^ (1 / 4 : ℝ)) ^ 4 := by rwa [hrpow]
    have hnonneg1 : (0 : ℝ) ≤ 4 := by norm_num
    have hnonneg2 : (0 : ℝ) ≤ N ^ (1 / 4 : ℝ) := Real.rpow_nonneg hNpos.le _
    exact (pow_le_pow_iff_left₀ hnonneg1 hnonneg2 (by norm_num : (4 : ℕ) ≠ 0)).mp hpow_le
  exact h4.trans hNprod_le

end NewtonI
