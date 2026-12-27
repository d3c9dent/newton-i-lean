import NewtonI.Pins.SpikeAbsorb
import NewtonI.Parameters.Choice
import NewtonI.Occupation.Cut

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2

lemma spikePow_eq (A : Cover.Family) :
    spikePow (A := A) = 309 + 2 * profilePower A := by
  unfold spikePow
  omega

lemma blockPow_eq (A : Cover.Family) :
    blockPow (A := A) = 247 + 4 * profilePower A := by
  unfold blockPow Settings.power
  omega

lemma spikePow_le (A : Cover.Family) :
    spikePow (A := A) ≤ 13 * Settings.power (profilePower A) := by
  rw [spikePow_eq]
  unfold Settings.power
  omega

lemma blockPow_le (A : Cover.Family) :
    blockPow (A := A) ≤ 13 * Settings.power (profilePower A) := by
  rw [blockPow_eq]
  unfold Settings.power
  omega

variable {A : Cover.Family} (R : Trial A)

lemma profile_eq_bg {bg : Background} (hT : A.T = bg.T) (hH : A.H = bg.H) :
    profilePower A = bg.p := by
  unfold profilePower Background.p
  rw [hT, hH]

/-- The spike and block exponents both sit under the unified `κ` budget. -/
lemma pow_budget {bg : Background} {err : ℝ} (herr : 0 < err)
    (hT : A.T = bg.T) (hH : A.H = bg.H) (hb : A.b = R.N ^ kappa bg err) :
    A.b ^ spikePow (A := A) ≤ R.N ^ (d2 bg / 4) ∧
      A.b ^ blockPow (A := A) ≤ R.N ^ (d2 bg / 4) := by
  have hκ := kappa_pos bg herr
  have hbud := kappa_pin_budget bg herr
  have hp : profilePower A = bg.p := profile_eq_bg (A := A) hT hH
  have hsp : (spikePow (A := A) : ℝ) * kappa bg err ≤ d2 bg / 4 := by
    have hle : (spikePow (A := A) : ℝ) ≤
        13 * (Settings.power bg.p : ℝ) := by
      have := spikePow_le A
      rw [hp] at this
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_right hle hκ.le
    linarith
  have hbp : (blockPow (A := A) : ℝ) * kappa bg err ≤ d2 bg / 4 := by
    have hle : (blockPow (A := A) : ℝ) ≤
        13 * (Settings.power bg.p : ℝ) := by
      have := blockPow_le A
      rw [hp] at this
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_right hle hκ.le
    linarith
  constructor
  · rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul R.nn.le]
    exact Real.rpow_le_rpow_of_exponent_le R.one (by linarith [hsp])
  · rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul R.nn.le]
    exact Real.rpow_le_rpow_of_exponent_le R.one (by linarith [hbp])

lemma pow_budget_num {bg : Background} {err : ℝ} (herr : 0 < err)
    (hT : A.T = bg.T) (hH : A.H = bg.H) (hb : A.b = R.N ^ kappa bg err)
    (p : ℕ) (hpA : profilePower A = p) :
    A.b ^ (309 + 2 * p) ≤ R.N ^ (d2 bg / 4) ∧
      A.b ^ (247 + 4 * p) ≤ R.N ^ (d2 bg / 4) := by
  obtain ⟨hsp, hbp⟩ := R.pow_budget herr hT hH hb
  constructor
  · have := hsp
    rw [spikePow_eq, hpA] at this
    exact this
  · have := hbp
    rw [blockPow_eq, hpA] at this
    exact this

lemma Z_le_log (e : Edge A.n) : (R.G.path e).Z ≤ Real.log R.N :=
  R.zLog e

lemma light_of_fits {p p₁ : ℕ} (h : R.q.Fits p p₁)
    (hl : Occupation.Light R.q A.n) : R.light := hl

end
end NewtonI.Physical.Trial
