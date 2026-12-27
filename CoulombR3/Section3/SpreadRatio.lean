import CoulombR3.Section3.SpreadHit
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open TreeVolume Lag
variable {B : ExtendedBackground} {L : RoughSpatialField}
  {data : RoughFieldData B.Tbar B.T}
  {T R a A d b C r u s D₁ p q t W U Q : ℝ} {z : PhasePoint} {j : RoughPin} {K : ℝ≥0∞}

variable {E X : ℝ} {Z Z' : PhasePoint}

variable {H Y F D₂ m : ℝ} {i : PairBin N} {price : ℝ≥0∞}

def smallSide (N U d : ℝ) (i : PairBin N) := max (px i) (d*U)
def otherSide (N U : ℝ) (i : PairBin N) := qx i + U
def postage (H R F : ℝ) := 3*H*F + 8*(tall R + 1)^2
def charge (H R F Y U d : ℝ) := postage H R F * Y * U^2 * d

structure Risk (N U : ℝ) : Prop where
  low : N^(-(1/2:ℝ)) ≤ U
  hi : U ≤ 1

lemma Risk.pos (h : Risk N U) (n : 0 < N) : 0 < U :=
  (Real.rpow_pos_of_pos n _).trans_le h.low

lemma ratio (one : 1 ≤ N) (h : Risk N U) (qp : 0 < q) (l : N^(-(1/3:ℝ)) ≤ 2*q) :
    N⁻¹ * ((q+U)/q) ≤ 3*U^2 := by
  have p := zero_lt_one.trans_le one
  have hp := h.pos p
  have e : N⁻¹ ≤ U^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.low 2)
    rw [←Real.rpow_natCast,←Real.rpow_mul p.le]
    norm_num [Real.rpow_neg_one]
  have f : N⁻¹ ≤ U * (2*q) := by
    refine le_trans ?_ (mul_le_mul h.low l (by positivity) hp.le)
    rw [←Real.rpow_add p,←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  rw [←mul_div_assoc,div_le_iff₀ qp]
  nlinarith [mul_le_mul_of_nonneg_right e qp.le,mul_le_mul_of_nonneg_right f hp.le]

lemma postage_pos (h : 1 ≤ H) (g : 1 ≤ F) (R : ℝ) : 0 < postage H R F := by
  have hp := zero_lt_one.trans_le h
  have gp := zero_lt_one.trans_le g
  unfold postage; positivity

end
end CoulombR3.Section3.Spread
