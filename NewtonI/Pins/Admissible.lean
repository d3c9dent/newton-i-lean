import NewtonI.Pins.Spike
import NewtonI.Outreach.Estimate

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 2000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2

variable {A : Cover.Family} (R : Trial A) {e : Edge A.n} {d₂ : ℝ}

/-- Positive-prefix representative used by the point-scale test. -/
def clipTime (t : ℝ) : ℝ := max t 0

def pointBad (e : Edge A.n) (d₂ : ℝ) : Set ℝ :=
  (R.G.path e).out
    (R.N ^ (-(1 : ℝ) / 2 + d₂) * (R.G.w e) ^ (-(1 : ℝ) / 2))

lemma pointBad_meas (e : Edge A.n) (d₂ : ℝ) : MeasurableSet (R.pointBad e d₂) :=
  (R.G.path e).out_meas _

/-- Failure of `eq:pointscale` has mass `O(w_e N^{-2 d₂})`. -/
lemma pointBad_mass (s : R.Stopped) (a : R.weightSize) (e : Edge A.n)
    (hd : 0 < d₂) :
    (R.G.μ e).real (R.pointBad e d₂) ≤
      R.K / (R.N * (R.N ^ (-(1 : ℝ) / 2 + d₂) * (R.G.w e) ^ (-(1 : ℝ) / 2)) ^ 2) := by
  have hb : 0 < R.N ^ (-(1 : ℝ) / 2 + d₂) * (R.G.w e) ^ (-(1 : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos R.nn _)
      (Real.rpow_pos_of_pos (R.G.ww e) _)
  exact R.outreach s a e hb

lemma pointBad_ratio (s : R.Stopped) (a : R.weightSize) (e : Edge A.n)
    (hd : 0 < d₂) :
    (R.G.μ e).real (R.pointBad e d₂) / R.G.w e ≤
      R.K * R.N ^ (-2 * d₂) := by
  have hw := R.G.ww e
  have hmass := R.pointBad_mass s a e hd
  have hb :
      (R.N ^ (-(1 : ℝ) / 2 + d₂) * (R.G.w e) ^ (-(1 : ℝ) / 2)) ^ 2 =
        R.N ^ (-1 + 2 * d₂) * (R.G.w e)⁻¹ := by
    rw [mul_pow, ← Real.rpow_mul_natCast R.nn.le, ← Real.rpow_mul_natCast hw.le]
    norm_num
    rw [Real.rpow_neg hw.le, Real.rpow_one]
    ring_nf
  have hden : R.N * (R.N ^ (-(1 : ℝ) / 2 + d₂) *
      (R.G.w e) ^ (-(1 : ℝ) / 2)) ^ 2 =
      R.N ^ (2 * d₂) * (R.G.w e)⁻¹ := by
    rw [hb]
    have : R.N * R.N ^ (-1 + 2 * d₂) = R.N ^ (2 * d₂) := by
      nth_rw 1 [← Real.rpow_one R.N]
      rw [← Real.rpow_add R.nn]
      ring_nf
    rw [← mul_assoc, this]
  rw [div_le_iff₀ hw]
  refine hmass.trans_eq ?_
  rw [hden]
  field_simp [hw.ne']
  rw [Real.rpow_neg R.nn.le]
  field_simp

end
end NewtonI.Physical.Trial
