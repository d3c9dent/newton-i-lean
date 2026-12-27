import NewtonI.Bulk.Near

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial.Slice
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Occupation Bulk
open scoped Classical
set_option maxRecDepth 3600
variable {A : Cover.Family} {R : Trial A} {G C D u t r p : ℝ} {i j : Fin A.n}
    {B T : Finset (Fin A.n)}
    (x : R.Slice G C D i u t r)
include x

lemma root_cost : R.ampShift*pathCost R.q.K G*Real.sqrt R.logN*R.logN ≤ span A.n r := by
  have hp := pathCost_nn R.q.K G
  have hg := R.gr_pos
  have hk : 0 ≤ (R.q.K:ℝ) := Nat.cast_nonneg _
  have hl := R.log_pos
  have hw := x.ctrl.size.wide
  rw [← R.scale] at hw
  have hm := (expense_major R.q.K A.D.B.hL0 G).2.1
  have hh : Real.sqrt R.logN ≤ R.logN := Real.sqrt_le_iff.mpr
    ⟨hl.le,le_self_pow₀ (R.log_one x.ctrl) (by decide : (2:ℕ) ≠ 0)⟩
  apply le_trans _ (hw.trans (span_mono A.n x.listed.1))
  have hd := one_le_pow₀ A.b1 (n:=100)
  have he : 0 ≤ expense R.q.K A.D.B.L0 G :=
    zero_le_one.trans (expense_major _ A.D.B.hL0 _).2.2.2
  have h₁ : 1 ≤ R.N^(R.q.β/2) := Real.one_le_rpow R.one (half_pos R.q.bp).le
  apply le_trans _ (le_mul_of_one_le_right
    (show 0 ≤ expense R.q.K A.D.B.L0 G * R.logN^2 * A.b^100 by positivity) h₁)
  rw [ampShift,show R.gr*R.q.K*A.b^100*pathCost R.q.K G*Real.sqrt R.logN*R.logN =
    R.gr*R.q.K*pathCost R.q.K G*(Real.sqrt R.logN*R.logN)*A.b^100 by ring,pow_two]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hm (mul_le_mul_of_nonneg_right hh hl.le)
    (by positivity) he) (pow_pos A.bp _).le

lemma absorption :
    8*R.ampShift*1*Real.sqrt (1*R.logN)*R.logN*R.N^(-(1+R.q.β)/2)*
      (pathCost R.q.K G*R.logN) ≤ 8*band A.n r := by
  have hn := R.nn
  have hl := R.log_pos
  have ha := R.ampShift_nn
  have hc := pathCost_nn R.q.K G
  have he : R.N^(-(1+R.q.β)/2) ≤ (Real.sqrt R.N)⁻¹ := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg hn.le]
    exact Real.rpow_le_rpow_of_exponent_le R.one (by linarith [R.q.bp])
  rw [one_mul,mul_one]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 8*R.ampShift*Real.sqrt R.logN*R.logN)) (mul_nonneg hc hl.le))
  rw [← span_band R.P.nn r]
  apply le_trans _ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right x.root_cost hl.le) (Real.sqrt_nonneg R.N))
    (by norm_num : (0:ℝ) ≤ 8))
  exact le_of_eq (by ring)


end
end NewtonI.Physical.Trial.Slice
