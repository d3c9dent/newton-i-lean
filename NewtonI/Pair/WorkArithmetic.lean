import NewtonI.Pair.Work

/-! Explicit numerical inequalities in (worktest)–(workgain). -/
namespace NewtonI.Pair
noncomputable section
set_option maxHeartbeats 700000
variable {m T a r v h H : ℝ}

theorem speed_outside (ht : 0 < T) (ha : 0 < a)
    (hm : m / (T*a^3) ≤ 1/1000000) (hr : T*a ≤ r)
    (he : |h - a^2/2| ≤ a^2/6) (hv : v^2 = 2*h + 4*m*r⁻¹) :
    v ≤ 117/100*a := by
  have hp := (mul_pos ht ha).trans_le hr
  have hm' : m*r⁻¹ ≤ a^2/1000000 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hp]
    have h₁ := (div_le_iff₀ (by positivity : 0 < T*a^3)).mp hm
    linarith [mul_le_mul_of_nonneg_left hr (sq_nonneg a)]
  apply le_of_sq_le_sq _ (by positivity)
  linarith [(abs_le.mp he).2,sq_nonneg a]

theorem work_radial (ht : 0 < T) (ha : 0 < a) (hr : 0 ≤ r)
    (hm : m / (T*a^3) ≤ 1/1000000) (hR : r ≤ 5*T*a)
    (he : |h-a^2/2| ≤ a^2/6) (hv : (r*v)^2 = 2*h*r^2 + 4*m*r) :
    r*v ≤ 6*T*a^2 := by
  have hm' : m*r ≤ 1/1000000 * (T*a^3) * (5*T*a) :=
    mul_le_mul ((div_le_iff₀ (by positivity : 0 < T*a^3)).mp hm) hR hr (by positivity)
  have hh : 2*h*r^2 ≤ (4/3*a^2)*(5*T*a)^2 :=
    mul_le_mul (by linarith [(abs_le.mp he).2]) (pow_le_pow_left₀ hr hR 2)
      (sq_nonneg r) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  linarith [show 0 ≤ T^2*a^4 by positivity]

theorem work_energy (ha : 0 < a) (hT : H*T^2 ≤ 1/64) :
    H*(6*T*a^2)*T + a^2/100 < a^2/6 := by
  linarith [mul_le_mul_of_nonneg_right hT (sq_nonneg a),sq_pos_of_pos ha]

theorem work_lower (hH : 0 ≤ H) (hr : 0 ≤ r)
    (hT : H*T^2 ≤ 1/64) (hR : r ≤ 5*T*a) (he : |h-a^2/2| ≤ a^2/6) :
    a^2/4 ≤ 2*h - H*r^2 := by
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hR 2) hH
  have h₂ := mul_le_mul_of_nonneg_right hT (sq_nonneg a)
  linarith [(abs_le.mp he).1,sq_nonneg a]

end
end NewtonI.Pair
