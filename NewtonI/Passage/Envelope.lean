import NewtonI.Passage.Parameters
import NewtonI.Weights.Profiles

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

namespace Arc
variable (P : Arc) {t : ℝ}

open Weights

lemma V_upper {κ df : ℝ} (hb : P.b = (P.n:ℝ)^κ)
    (hd : P.θ ≤ (P.n:ℝ)^df) (hl : df ≤ κ) : P.V ≤ 2*P.C*P.b := by
  have h : P.θ ≤ P.b := hd.trans (hb ▸ Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ (P.n:ℝ) by linarith [P.sample_three]) hl)
  have hs : Real.sqrt P.θ ≤ P.b :=
    Real.sqrt_le_iff.mpr ⟨P.b_pos.le,h.trans (by nlinarith [P.b_one])⟩
  unfold V
  linarith [mul_le_mul_of_nonneg_left (show 1+Real.sqrt P.θ ≤ 2*P.b by linarith [P.b_one])
    (show 0 ≤ P.C by linarith [P.C_large])]

lemma pQ_upper : P.p*P.Q ≤ P.M :=
  (mul_le_of_le_one_right P.pp.le P.Q_one).trans ((P.minimal _ P.zero).trans P.position)

def upperC := 1 + (57604*P.M + 13824016)/P.T

lemma coefficient_upper (a : Parameters) :
    P.coefficient a ≤ P.upperC * (P.pulse a).L^2 := by
  let X := P.pulse a
  have ht := P.time
  have hl : 1 ≤ X.L := X.LL.le
  have he : X.ℓ⁻¹ ≤ 2 * X.L^2 / P.T := by
    have hc : (blockCount X.N:ℝ) ≤ 2*X.L^2 := by
      have hh : (blockCount X.N:ℝ) < X.L+1 := Nat.ceil_lt_add_one (zero_le_one.trans hl)
      nlinarith
    change (P.T / (blockCount X.N:ℝ))⁻¹ ≤ _
    rw [inv_div]
    exact div_le_div_of_nonneg_right hc ht.le
  have h : X.ℓ⁻¹*(P.p*P.Q) ≤ 2*X.L^2 / P.T * P.M :=
    mul_le_mul he P.pQ_upper (mul_pos P.pp P.QQ).le (by positivity)
  unfold coefficient upperC
  simp only [div_eq_mul_inv] at h ⊢; linarith [one_le_pow₀ hl (n:=2)]

lemma k_height {κ df : ℝ} {a : Parameters} (E : Extra (P.pulse a))
    (hb : P.b = (P.n:ℝ)^κ) (hd : P.θ ≤ (P.n:ℝ)^df) (hl : df ≤ κ) :
    P.Q*P.A ≤ 16*P.C*P.b*(P.pulse a).dStar.mass ∧
    (P.pulse a).dStar.mass ≤ 1728003*P.Q*P.A ∧
    P.A ≤ 32*P.C^2*P.b^2*((P.pulse a).Z*E.w) ∧
    (P.pulse a).Z*E.w ≤ E.R*P.upperC*(P.pulse a).L^2*P.A := by
  have hv := P.V_upper hb hd hl
  obtain ⟨hl₁,hu₁⟩ := P.D_height a
  obtain ⟨hl₂,hu₂⟩ := P.weight_height a E
  have hp := P.V_pos
  rw [div_le_iff₀ (by positivity)] at hl₁ hl₂
  refine ⟨?_,hu₁,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right hv
      (show 0 ≤ (P.pulse a).dStar.mass from measureReal_nonneg)]
  · linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hv 2)
      (mul_pos (P.pulse a).ZZ E.w_pos).le]
  · linarith [mul_le_mul_of_nonneg_left (P.coefficient_upper a) (mul_pos E.R_pos P.A_pos).le]

end Arc

end
end NewtonI.Passage
