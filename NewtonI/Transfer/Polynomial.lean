import NewtonI.Transfer.Coupling

/-! Absorb constants into powers of the large parameter. No exponent
or profile constant here depends on the particle number. -/
open MeasureTheory Set Function
open scoped Topology
open CoulombR3.Section1
namespace NewtonI.Transfer
open Linear
noncomputable section
set_option maxHeartbeats 920000
set_option synthInstance.maxSize 8192

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {T b M C L : ℝ} {Ω : ℝ → ℝ}
    {S : Linear.System 0 T E} {y : ℝ → R3}

lemma pow_covers (hb : 2 ≤ b) (c : ℝ) : c+1 ≤ b^⌈c⌉₊ := by
  have ha := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) ⌈c⌉₊
  have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+1) (show 1+1 ≤ b by linarith) ⌈c⌉₊
  linarith [Nat.le_ceil c]

lemma inverse_cube (hb : 2 ≤ b) {r : ℝ} (hr : Binary.threshold b ≤ r) :
    4/r^3 ≤ b^60 := by
  have hp : 0 < b := by linarith
  have h := pow_le_pow_left₀ (Binary.threshold_pos hp).le hr 3
  have h₁ := (Binary.threshold_pos hp).trans_le hr
  rw [div_le_iff₀ (by positivity)]
  have h₂ := mul_le_mul_of_nonneg_left h (show 0 ≤ b^60 by positivity)
  rw [show b^60*Binary.threshold b^3 = 8 by unfold Binary.threshold; field_simp; norm_num] at h₂
  linarith

def reserve (M : ℝ) := ⌈M⌉₊+60
def degree (M : ℝ) := 3*reserve M+2

lemma degree_ge (M : ℝ) : 11 ≤ degree M := by unfold degree reserve; omega

lemma coeff_reserve (hb : 2 ≤ b) (hM : 0 ≤ M) {r : ℝ}
    (hr : Binary.threshold b ≤ r) : M + 4/r^3 ≤ b^reserve M := by
  rw [reserve,pow_add]
  linarith only [inverse_cube hb hr, mul_le_mul_of_nonneg_right (pow_covers hb M)
    (show 0 ≤ b^60 by positivity), le_mul_of_one_le_right hM
    (one_le_pow₀ (n:=60) (show 1 ≤ b by linarith))]

lemma Weighted.polynomial (W : Weighted S Ω C) (hb : 2 ≤ b) (hc : C ≤ M)
    (hΩ : ∀ t ∈ Icc 0 T, Ω t ≤ b^11) (hr : ∀ t ∈ Icc 0 T, Binary.threshold b ≤ ‖y t‖)
    (hl : ∀ t ∈ Icc 0 T, ‖S.L t‖ ≤ M+4/‖y t‖^3) {s t : ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖S.transfer t s‖ ≤ b^degree M := by
  have hp : 1 ≤ b := by linarith
  have hM := W.nn.trans hc
  have h₁ (u) (hu : u ∈ Icc 0 T) := (hl u hu).trans (coeff_reserve hb hM (hr u hu))
  have h₂ (u) (hu : u ∈ Icc 0 T) (v) (hv : v ∈ Icc 0 T) : ‖S.response v u‖ ≤ b^reserve M := by
    apply (W.op hu hv).trans
    rw [reserve,pow_add,mul_assoc (C*|v-u|)]
    apply mul_le_mul ((mul_le_of_le_one_right W.nn (unit_segment W.short hu hv)).trans
      (hc.trans (by linarith [pow_covers hb M]))) _
      (mul_nonneg (W.pos hv).le (W.pos hu).le) (by positivity)
    apply (mul_le_mul (hΩ v hv) (hΩ u hu) (W.pos hu).le (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ hp (by decide)
  apply (S.phase_bound W.short (one_le_pow₀ hp) h₁ h₂ hs ht).trans
  rw [degree,pow_add,mul_comm (3:ℕ),pow_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith : 4 ≤ b^2) (by positivity)

end
end NewtonI.Transfer
