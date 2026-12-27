import CoulombR3.Section2.RoughPackedRecondition
import CoulombR3.Section2.RoughLongScales

open Filter MeasureTheory Set
open scoped ENNReal
namespace CoulombR3.Section2
open CoulombR3.Section1

set_option maxHeartbeats 1400000 in
theorem rough_uniform_costs (A q F P : ℝ) (hA : 1 ≤ A) (hq : 0 ≤ q)
    (hF : 1 ≤ F) (hP : 0 ≤ P) (Kb Q τ : ℝ≥0∞)
    (hb : Kb < ⊤) (hQ : Q < ⊤) (ht : τ < ⊤) :
    ∀ᶠ N : ℝ in atTop,
    let δ := roughDelta N
    let η := δ ^ (150 : ℝ)
    let D := A * Real.log N ^ q
    let w := ENNReal.ofReal (F * (D * D) * (δ ^ 8)⁻¹)
    5 * (ENNReal.ofReal D * ENNReal.ofReal D * Kb * ENNReal.ofReal δ) ≤
      ENNReal.ofReal (δ ^ (1/2 : ℝ)) ∧
    ENNReal.ofReal (P * η^2) * (max 1 w * max 1 Q * max 1 τ)^5 ≤
      ENNReal.ofReal (δ ^ (1/2 : ℝ)) := by
  let X := max 1 Q.toReal
  let Y := max 1 τ.toReal
  have hx : 0 ≤ X := le_trans zero_le_one (le_max_left ..)
  have hy : 0 ≤ Y := le_trans zero_le_one (le_max_left ..)
  let bad := 5 * (A * A * Kb.toReal)
  let good := P * (F * (A*A) * X * Y)^5
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hF0 : 0 ≤ F := zero_le_one.trans hF
  filter_upwards [rough_long_cost_with_logs bad good (q+q) ((q+q)*5)
    (by unfold bad; positivity) (by unfold good; positivity),
    eventually_ge_atTop (Real.exp 1)] with N h hN
  intro δ η D w
  have hlog : 1 ≤ Real.log N := Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hN) |>.mpr hN
  have hN1 : 1 ≤ N := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hN
  have hn : 0 < N := zero_lt_one.trans_le hN1
  have hd : 0 < δ := Real.rpow_pos_of_pos hn _
  have hd1 : δ ≤ 1 := by
    simpa [δ,roughDelta] using Real.rpow_le_rpow_of_exponent_le hN1
      (show -(1/3000 : ℝ) ≤ 0 by norm_num)
  have hl : 0 < Real.log N := zero_lt_one.trans_le hlog
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow hlog hq)
  have hD0 := zero_le_one.trans hD
  have hw : 1 ≤ w := by
    apply ENNReal.one_le_ofReal.mpr
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hF (one_le_mul_of_one_le_of_one_le hD hD))
      (one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ hd.le hd1))
  have eqX : max 1 Q = ENNReal.ofReal X := by
    unfold X
    rw [ENNReal.ofReal_max,ENNReal.ofReal_one,ENNReal.ofReal_toReal hQ.ne]
  have eqY : max 1 τ = ENNReal.ofReal Y := by
    unfold Y
    rw [ENNReal.ofReal_max,ENNReal.ofReal_one,ENNReal.ofReal_toReal ht.ne]
  constructor
  · have he : 5 * (D * D * Kb.toReal * δ) = bad * Real.log N ^ (q+q) * δ := by
      unfold D bad
      rw [Real.rpow_add hl]
      ring
    have hh := ENNReal.ofReal_le_ofReal (he.trans_le h.1)
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hD0,ENNReal.ofReal_toReal hb.ne] at hh
    norm_num at hh
    exact hh
  · rw [max_eq_right hw,eqX,eqY]
    have he : P * η^2 * (F * (D*D) * (δ^8)⁻¹ * X * Y)^5 =
        good * Real.log N ^ ((q+q)*5) * (η^2 * δ ^ (-40 : ℝ)) := by
      unfold good D
      rw [Real.rpow_mul hl.le,Real.rpow_add hl,Real.rpow_neg hd.le,
        show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num,Real.rpow_natCast,
        show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
      field_simp
      <;> ring
    have hh := ENNReal.ofReal_le_ofReal (he.trans_le h.2)
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)] at hh
    rw [ENNReal.ofReal_mul (show 0 ≤ F * (D * D) * (δ ^ 8)⁻¹ by positivity)] at hh
    rw [ENNReal.ofReal_mul hP]
    exact hh

end CoulombR3.Section2
