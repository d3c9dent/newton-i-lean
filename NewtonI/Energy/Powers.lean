import NewtonI.Energy.Event

/-! The slack in ε absorbs all fixed constants in the energy estimate. -/
open Set Filter Function
namespace NewtonI
noncomputable section
set_option maxHeartbeats 650000
variable {n : ℕ} {C ε d d' : ℝ}

def energyLevel (ε : ℝ) (n : ℕ) := (n:ℝ)^(-(1/2)+ε)

lemma eta_tail (hn : 0 < n) (C ε : ℝ) : C/n/(eta ε n)^2 = polynomial C ε n := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [eta,polynomial,← Real.rpow_mul_natCast hp.le,show (-1/2+ε/2)*(↑(2:ℕ):ℝ) = -1+ε by
    push_cast; ring]
  rw [Real.rpow_add hp,Real.rpow_neg_one,Real.rpow_neg hp.le]
  field_simp

lemma eta_small (C : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * eta ε n ≤ energyLevel ε n := by
  filter_upwards [eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (by positivity : 0 < ε/2)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop C)] with n hn hc
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  apply (mul_le_mul_of_nonneg_right (show C ≤ (n:ℝ)^(ε/2) from hc)
    (by unfold eta; positivity : 0 ≤ eta ε n)).trans_eq
  rw [eta,energyLevel,← Real.rpow_add hp]
  congr 1; ring

lemma polynomial_mono_rate (hn : 0 < n) (hC : 0 ≤ C) (hd : d' ≤ d) :
    polynomial C d n ≤ polynomial C d' n :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hn) (neg_le_neg hd)) hC

lemma polynomial_weaken (hn : 0 < n) (hd : d' ≤ d) :
    polynomial C d n ≤ polynomial |C| d' n :=
  le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (polynomial_mono_rate hn (abs_nonneg _) hd)

lemma polynomial_add (C D d : ℝ) (n : ℕ) :
    polynomial C d n + polynomial D d n = polynomial (C+D) d n := by
  rw [polynomial,polynomial,polynomial,add_mul]

end
end NewtonI
