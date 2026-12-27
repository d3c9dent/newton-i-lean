import CoulombR3.Section3.ResidencePressure
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment

variable {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {i j z : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

namespace Residence

open Spread
variable {bM κ : ℝ} {f g : LocalEdge P}

/-- The three radii in the two-mark integral. -/
def base (μ N : ℝ) := N^(-(1/2:ℝ)-μ)
def thick (μ N : ℝ) := N^(-(1/2:ℝ)+3*μ)
def thin (μ N : ℝ) := N^(-(1/2:ℝ)-5*μ)
def reserve (μ N : ℝ) := N^(-(1/2:ℝ)-3*μ/4)

lemma reserve_power (pn : 0 < N) :
    N * reserve μ N ^ 2 = (N^(μ/2+μ))⁻¹ := by
  unfold reserve
  rw [← Real.rpow_mul_natCast pn.le]
  conv_lhs => lhs;rw [← Real.rpow_one N]
  rw [←Real.rpow_add pn,← Real.rpow_neg pn.le]
  congr 1;push_cast;ring

lemma reward (pn : 0 < N) (pp : 0 < p) (pq : 0 < q)
    (h : (N*p^2*q^2)⁻¹ ≤ N^(μ/2+μ)) : reserve μ N ≤ p*q := by
  have t := one_div_le_one_div_of_le (by positivity) h
  rw [one_div,one_div,inv_inv,← reserve_power pn,mul_assoc,←mul_pow] at t
  exact le_of_sq_le_sq ((mul_le_mul_iff_right₀ pn).mp t) (by positivity)

lemma trace_reward (pn : 0 < N) (pp : 0 < p)
    (h : (p⁻¹)^2 ≤ N*N^(μ/2+μ)) : reserve μ N ≤ p := by
  refine le_trans (reward pn pp (q:=1) one_pos ?_) (mul_one _).le
  rw [one_pow,mul_one,mul_inv,←inv_pow,←div_eq_inv_mul,div_le_iff₀' pn]
  exact h

lemma ample (pos : 0 < μ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*base μ n ≤ reserve μ n := by
  filter_upwards [negligible (c:=C)
    (show -(1/2:ℝ)-μ < -(1/2:ℝ)-3*μ/4 by linarith) one_pos] with n h
  simpa [base,reserve] using h

lemma ignore_log (pos : 0 < μ) (hc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, C * Real.log n ≤ (n:ℝ)^(μ/2) := by
  obtain ⟨m,z⟩ := bulk_exists_log_pow_le_rpow (half_pos pos) 1 C hc
  filter_upwards [eventually_ge_atTop m] with n hn
  simpa only [pow_one] using z n hn

end Residence

end
end CoulombR3.Section3.TwoChords
