import NewtonI.Pins.SpikeRatio
import NewtonI.Pins.Admissible

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

open Trial Prefix

/-- `K = 288 b^{13 power}` is a fixed power of `b`, not an absolute constant. -/
lemma point_K_power {A : Cover.Family} (R : Trial A) :
    R.K = 288 * A.b ^ (13 * Settings.power (profilePower A)) :=
  R.K_power

/-- Once `K ≤ N^{d₂}`, the point-scale failure ratio is at most `N^{-d₂}`. -/
lemma pointBad_small {A : Cover.Family} (R : Trial A) (s : R.Stopped)
    (a : R.weightSize) (e : Edge A.n) {d₂ : ℝ} (hd : 0 < d₂)
    (hK : R.K ≤ R.N ^ d₂) :
    (R.G.μ e).real (R.pointBad e d₂) / R.G.w e ≤ R.N ^ (-d₂) := by
  have h := R.pointBad_ratio s a e hd
  have hN : 0 < R.N := R.nn
  have hpow : R.N ^ (-2 * d₂) * R.N ^ d₂ = R.N ^ (-d₂) := by
    rw [← Real.rpow_add hN]
    ring_nf
  refine h.trans ?_
  calc
    R.K * R.N ^ (-2 * d₂) ≤ R.N ^ d₂ * R.N ^ (-2 * d₂) :=
      mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hN.le _)
    _ = R.N ^ (-d₂) := by rw [mul_comm, hpow]

/-- Logarithmic factors are absorbed by any positive power. -/
lemma log_absorb {p : ℝ} (hp : 0 < p) :
    ∀ᶠ N : ℝ in atTop,
      (1 + Real.log N) ^ 2 * Real.sqrt (Real.log N) ≤ N ^ p := by
  have hlog : (fun N : ℝ => Real.log N) =o[atTop] fun N => N ^ (p / 6) :=
    isLittleO_log_rpow_atTop (by positivity)
  have hfour : ∀ᶠ N : ℝ in atTop, (4 : ℝ) ≤ N ^ (p / 6) :=
    (tendsto_rpow_atTop (by positivity : 0 < p / 6)).eventually_ge_atTop 4
  filter_upwards [hlog.bound (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop (3 : ℝ), hfour] with N hbound hN h4
  have hNpos : 0 < N := by linarith
  have hL : Real.log N ≤ N ^ (p / 6) := by
    have hpos : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
    have hr : 0 ≤ N ^ (p / 6) := Real.rpow_nonneg hNpos.le _
    simpa [Real.norm_eq_abs, abs_of_nonneg hpos, abs_of_nonneg hr] using hbound
  have h1 : 1 + Real.log N ≤ 2 * N ^ (p / 6) := by
    have : 1 ≤ N ^ (p / 6) := Real.one_le_rpow (by linarith) (by positivity)
    linarith
  have hsq : (1 + Real.log N) ^ 2 ≤ 4 * N ^ (p / 3) := by
    have hnn : 0 ≤ 1 + Real.log N := by
      have : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
      linarith
    have := pow_le_pow_left₀ hnn h1 2
    refine this.trans_eq ?_
    rw [mul_pow]
    have : (N ^ (p / 6)) ^ 2 = N ^ (p / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      ring_nf
    rw [this]
    norm_num
  have hsqrt : Real.sqrt (Real.log N) ≤ N ^ (p / 12) := by
    have := Real.sqrt_le_sqrt hL
    refine this.trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
    ring_nf
  calc
    (1 + Real.log N) ^ 2 * Real.sqrt (Real.log N)
        ≤ (4 * N ^ (p / 3)) * N ^ (p / 12) :=
          mul_le_mul hsq hsqrt (Real.sqrt_nonneg _) (by positivity)
    _ = 4 * N ^ (p / 3 + p / 12) := by
          rw [mul_assoc, ← Real.rpow_add hNpos]
    _ ≤ N ^ (p / 6) * N ^ (p / 3 + p / 12) :=
          mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hNpos.le _)
    _ = N ^ (p / 6 + (p / 3 + p / 12)) := by rw [← Real.rpow_add hNpos]
    _ ≤ N ^ p := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          ring_nf
          linarith

end
end NewtonI.Physical
