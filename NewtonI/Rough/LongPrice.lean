import NewtonI.Rough.BadPrice

open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal NNReal Interval Topology Sym2 RealInnerProductSpace Classical
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Rough
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

theorem long_price {N Λ : ℝ} (room : Large N Λ) (A q F P : ℝ) (hA : 1 ≤ A) (hq : 0 ≤ q)
    (hF : 1 ≤ F) (hP : 0 ≤ P) (Kb Q τ : ℝ≥0∞)
    (hb : Kb < ⊤) (hQ : Q < ⊤) (ht : τ < ⊤) :
    A*Real.log N^q ≤ Λ → F ≤ Λ^30 → P ≤ Λ^30 → Kb.toReal ≤ Λ^30 →
    Q.toReal ≤ Λ^30 → τ.toReal ≤ Λ^30 →
    let δ := roughDelta N
    let η := δ ^ (150 : ℝ)
    let D := A * Real.log N ^ q
    let w := ENNReal.ofReal (F * (D * D) * (δ ^ 8)⁻¹)
    5 * (ENNReal.ofReal D * ENNReal.ofReal D * Kb * ENNReal.ofReal δ) ≤
      ENNReal.ofReal (δ ^ (1/2 : ℝ)) ∧
    ENNReal.ofReal (P * η^2) * (max 1 w * max 1 Q * max 1 τ)^5 ≤
      ENNReal.ofReal (δ ^ (1/2 : ℝ)) := by
  intro dx fx px kx qx tx
  let X := max 1 Q.toReal
  let Y := max 1 τ.toReal
  have hx : 0 ≤ X := le_trans zero_le_one (le_max_left ..)
  have hy : 0 ≤ Y := le_trans zero_le_one (le_max_left ..)
  have hN := room.sample
  have hA0 : 0 ≤ A := zero_le_one.trans hA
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
  have up : 1 ≤ Λ^30 := one_le_pow₀ room.up
  have xi : Cost Λ 30 X := ⟨hx,max_le up qx,room.two⟩
  have yi : Cost Λ 30 Y := ⟨hy,max_le up tx,room.two⟩
  have fi : Cost Λ 30 F := ⟨zero_le_one.trans hF,fx,room.two⟩
  have pi : Cost Λ 30 P := ⟨hP,px,room.two⟩
  have ki : Cost Λ 30 Kb.toReal := ⟨ENNReal.toReal_nonneg,kx,room.two⟩
  have di := room.unit hD0 dx
  constructor
  · have h := room.price ((room.fixed (a:=5) (by norm_num) (by norm_num)).mul
      ((di.mul di).mul ki)) (by decide)
    have hh := ENNReal.ofReal_le_ofReal h
    rw [mul_assoc (5:ℝ),ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hD0,ENNReal.ofReal_toReal hb.ne] at hh
    norm_num at hh
    exact hh
  · rw [max_eq_right hw,eqX,eqY]
    have hi := pi.mul ((((fi.mul (di.mul di)).mul xi).mul yi).pow 5)
    have he : P * η^2 * (F * (D*D) * (δ^8)⁻¹ * X * Y)^5 =
        P * (F*(D*D)*X*Y)^5 * (δ^260) := by
      unfold η
      rw [show (150:ℝ) = ((150:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      field_simp
      <;> ring
    have h := (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hd.le hd1 (by decide : (260:ℕ) ≠ 0)) hi.nonneg).trans
        (room.price hi (by decide))
    have hh := ENNReal.ofReal_le_ofReal (he.trans_le h)
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)] at hh
    rw [ENNReal.ofReal_mul (show 0 ≤ F * (D * D) * (δ ^ 8)⁻¹ by positivity)] at hh
    rw [ENNReal.ofReal_mul hP]
    exact hh
end
end NewtonI.Rough
