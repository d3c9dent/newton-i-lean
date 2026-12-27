import CoulombR3.Section3.ResidenceBase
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

lemma equivalent_of_far (pp : 0 < P.r i j 0) (pq : 0 < P.qScale i j 0)
    (h : 4 ≤ P.N*P.r i j 0*(P.qScale i j 0)^2) : equivalent P i j := by
  have t := mul_pos P.hN pp
  have z : 2 ≤ Real.sqrt (P.N*P.r i j 0)*P.qScale i j 0 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt t.le]
    norm_num;exact h
  have u : 2*(Real.sqrt (P.N*P.r i j 0))⁻¹ ≤ P.qScale i j 0 := by
    rw [←div_eq_mul_inv,div_le_iff₀' (by positivity)]
    exact z
  have v : P.qScale i j 0 ≤
      P.r i j 0 + ‖P.vRel i j 0‖ + (Real.sqrt (P.N*P.r i j 0))⁻¹ := min_le_right .. 
  unfold equivalent
  linarith only [u,v]

lemma far (pn : 0 < N) (l : 4 ≤ N^(1/6-3*μ/4))
    (v : reserve μ N ≤ p*q) (x : N^(-(1/3:ℝ)) ≤ q) :
    4 ≤ N*p*q^2 := by
  have a := mul_le_mul_of_nonneg_left (mul_le_mul v x (Real.rpow_pos_of_pos pn _).le
    (le_trans (by unfold reserve;positivity) v)) pn.le
  unfold reserve at a
  rw [←Real.rpow_add pn] at a
  have c : N*N^(-(1/2:ℝ)-3*μ/4 + -(1/3:ℝ)) = N^(1/6-3*μ/4) := by
    rw [mul_comm,←Real.rpow_add_one pn.ne']
    congr 1;ring
  rw [c] at a
  exact (l.trans a).trans_eq (by ring)

lemma far_angle (pn : 0 < N) (pp : 0 < p) (pq : 0 < q)
    (l : 4 ≤ N^(2*iota₀))
    (x : 1/(N*p*q^2) ≤ N^(-(2*iota₀))) (s : p ≤ v) :
    4 ≤ N*v*q^2 := by
  rw [one_div,Real.rpow_neg pn.le] at x
  exact (l.trans ((inv_le_inv₀ (by positivity) (by positivity)).mp x)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s pn.le) (sq_nonneg _))

end Residence

end
end CoulombR3.Section3.TwoChords
