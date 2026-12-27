import NewtonI.Kepler.Clock

/-! Uniform coefficients for (ksregime). C depends only on K, hence
only on the time window and the field, never on the initial energy. -/
open Set Function MeasureTheory
open scoped RealInnerProductSpace Topology
open CoulombR3.Section1
namespace NewtonI.Kepler.Arc
noncomputable section
set_option maxHeartbeats 900000
variable (P : Arc) {t : ℝ}

def C := 16*P.K^2
lemma C16 : 16 ≤ P.C := by unfold C; nlinarith [P.K1]
lemma C1 : 1 ≤ P.C := by linarith [P.C16]
lemma Cpos : 0 < P.C := by linarith [P.C16]
lemma KC : P.K ≤ P.C := by unfold C; nlinarith [P.K1]
lemma q2 : 1 ≤ P.q^2 := one_le_pow₀ P.q1
lemma radK (ht : t ∈ P.I) : P.q^2 * P.r t ≤ P.K := P.reg.radius t ht
lemma rad (ht : t ∈ P.I) : P.q^2 * P.r t ≤ P.C := (P.radK ht).trans P.KC
lemma rK (ht : t ∈ P.I) : P.r t ≤ P.K :=
  (le_mul_of_one_le_left (P.rpos ht).le P.q2).trans (P.radK ht)
lemma rC (ht : t ∈ P.I) : P.r t ≤ P.C := (P.rK ht).trans P.KC
lemma aq (ht : t ∈ P.I) : P.q * P.a t ≤ P.C := by
  apply le_of_sq_le_sq _ P.Cpos.le
  rw [mul_pow,P.a2]
  exact (P.rad ht).trans (le_self_pow₀ P.C1 (by decide))
lemma aC (ht : t ∈ P.I) : P.a t ≤ P.C :=
  (le_mul_of_one_le_left (P.apos ht).le P.q1).trans (P.aq ht)
lemma defect (ht : t ∈ P.I) : P.q*|P.h t + P.q^2| ≤ P.C :=
  (P.reg.defect t ht).trans P.KC
lemma defectK (ht : t ∈ P.I) : |P.h t + P.q^2| ≤ P.K :=
  (le_mul_of_one_le_left (abs_nonneg _) P.q1).trans (P.reg.defect t ht)
lemma hK (ht : t ∈ P.I) : |P.h t| ≤ P.K + P.q^2 := by
  have h := P.defectK ht
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2,sq_nonneg P.q]⟩
lemma hC (ht : t ∈ P.I) : |P.h t| ≤ P.C*P.q^2 := by
  apply (P.hK ht).trans
  have he : P.K+1 ≤ P.C := by unfold C; nlinarith [P.K1]
  linarith [mul_le_mul_of_nonneg_right he (sq_nonneg P.q),
    le_mul_of_one_le_right P.Kpos.le P.q2]
lemma rhK (ht : t ∈ P.I) : |P.h t| *P.r t ≤ 2*P.K^2 := by
  linarith [mul_le_mul_of_nonneg_right (P.hK ht) (P.rpos ht).le,
    mul_le_mul_of_nonneg_left (P.rK ht) P.Kpos.le,P.radK ht,
    le_self_pow₀ P.K1 (by decide : (2:ℕ) ≠ 0)]
lemma speed_sq (ht : t ∈ P.I) : P.r t * ‖P.v t‖^2 ≤ 8*P.K^2 := by
  have hp := P.rpos ht
  have h : P.r t * ‖P.v t‖^2 = 2*P.h t*P.r t + 4 := by rw [P.energy]; field_simp
  linarith [P.rhK ht,mul_le_mul_of_nonneg_right (le_abs_self (P.h t)) hp.le,one_le_pow₀
    (n:=2) P.K1]
lemma speed (ht : t ∈ P.I) : P.a t * ‖P.v t‖ ≤ P.C := by
  apply le_of_sq_le_sq _ P.Cpos.le
  rw [mul_pow,P.a2]
  apply (P.speed_sq ht).trans
  exact (show 8*P.K^2 ≤ P.C by unfold C; linarith [sq_nonneg P.K]).trans
    (le_self_pow₀ P.C1 (by decide))
lemma tidal (ht : t ∈ P.I) : ‖P.F t‖ ≤ P.C*P.r t :=
  (P.reg.orbit.bound t ht).trans (mul_le_mul_of_nonneg_right (P.reg.strength.trans P.KC)
    (P.rpos ht).le)
lemma α_bound (ht : t ∈ P.I) : |P.α t| ≤ P.C*P.a t := by
  have hh : |P.α t| ≤ P.r t * ‖P.v t‖ := norm_inner_le_norm (𝕜:=ℝ) (P.y t) (P.v t)
  apply hh.trans
  rw [← P.a2 t]
  linarith [mul_le_mul_of_nonneg_left (P.speed ht) (P.apos ht).le]
lemma slope (ht : t ∈ P.I) : |P.α t/(2*P.a t)| ≤ P.C := by
  have h := P.apos ht
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*P.a t),div_le_iff₀ (by positivity)]
  linarith [P.α_bound ht,mul_pos h P.Cpos]
lemma L_bound (ht : t ∈ P.I) : ‖P.L t‖ ≤ P.C := by
  have hr := P.rpos ht
  have hh : |P.α t| ≤ P.r t * ‖P.v t‖ := norm_inner_le_norm (𝕜:=ℝ) (P.y t) (P.v t)
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : 0 ≤ 2/P.r t)]
  change _ + 2/P.r t * P.r t ≤ _
  rw [div_mul_cancel₀ _ hr.ne']
  unfold C
  linarith [P.speed_sq ht,mul_le_mul_of_nonneg_right hh (norm_nonneg (P.v t)),
    one_le_pow₀ (n:=2) P.K1]
lemma m_bound (ht : t ∈ P.I) : |P.m t| ≤ P.C := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (P.rpos ht),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold C
  linarith [P.rhK ht,one_le_pow₀ (n:=2) P.K1]

end
end NewtonI.Kepler.Arc
