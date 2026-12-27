import NewtonI.Cover.Cells

/-! Initial energy and frequency comparison, uniform down to the
smallest initial radii allowed by the binary input. -/
open Set Function MeasureTheory
open scoped RealInnerProductSpace Classical
open CoulombR3.Section1
namespace NewtonI.Cover
open Tube Binary Pair Kepler
noncomputable section
set_option maxHeartbeats 1150000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 8192

lemma scale_loss {b d : ℝ} (hb : 2 ≤ b) (hd : d ≤ radius b) :
    b*d + 2*b^4*d ≤ 1 := by
  have hp : 0 < b := by linarith
  have h₀ : 1 ≤ b := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hd hp.le
  have h₂ := mul_le_mul_of_nonneg_left hd (pow_nonneg hp.le 4)
  have h₃ := mul_le_mul_of_nonneg_right (le_self_pow₀ (n:=4) h₀ (by decide)) (radius_pos hb).le
  have h₄ : 3*b^4*radius b ≤ 1 := by
    rw [radius,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hb 2
    apply le_trans _ (pow_le_pow_right₀ h₀ (by decide : 6 ≤ 100))
    rw [show (6:ℕ) = 2+4 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith only [h₁,h₂,h₃,h₄]

lemma energy_diff {x y u v : R3} {b d : ℝ} (hb : 2 ≤ b)
    (hx : 0 < ‖x‖) (hy : 0 < ‖y‖)
    (hu : InitialBound b x u) (hv : InitialBound b y v)
    (hd : d ≤ radius b) (hp : ‖x-y‖ ≤ d) (hq : ‖u-v‖ ≤ d) :
    |energy 1 x u - energy 1 y v| ≤ 1 := by
  obtain ⟨_,hu',hx'⟩ := initial_parts hu
  obtain ⟨_,hv',hy'⟩ := initial_parts hv
  have hn := (norm_nonneg _).trans hp
  have h₁ : |‖u‖^2-‖v‖^2| ≤ d*(2*b) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖u‖+‖v‖)]
    rw [mul_comm]
    exact mul_le_mul ((abs_norm_sub_norm_le _ _).trans hq) (by linarith) (by positivity) hn
  have h₂ : |‖x‖⁻¹-‖y‖⁻¹| ≤ b^4*d := by
    apply (inv_norm_diff hx hy).trans
    rw [show (4:ℕ) = 2+2 by decide,pow_add]
    exact mul_le_mul (mul_le_mul hx' hy' (inv_pos.mpr hy).le (sq_nonneg _))
      hp (norm_nonneg _) (by positivity)
  unfold energy
  obtain ⟨h₃,h₄⟩ := abs_le.mp h₁
  obtain ⟨h₅,h₆⟩ := abs_le.mp h₂
  exact abs_le.mpr ⟨by linarith only [h₃,h₆,scale_loss hb hd],
    by linarith only [h₄,h₅,scale_loss hb hd]⟩

lemma freq_compare {a b : ℝ} (h : |a-b| ≤ 1) : frequency b ≤ 2*frequency a := by
  apply le_of_sq_le_sq _ (by linarith [freq_one a])
  rw [mul_pow,freq_sq,freq_sq]
  have h₁ := le_max_left (1:ℝ) (-a)
  have h₂ := le_max_right (1:ℝ) (-a)
  exact max_le (by linarith) (by linarith [(abs_le.mp h).2])

namespace Family
variable (A : Family) {x y : Two} {u : ℝ}

def freq (x : Two) := frequency (en 1 (A.D.y x) (A.D.u x) 0)
lemma frequency_close (hx : x ∈ A.valid) (hy : y ∈ A.valid) (he : A.key x = A.key y) :
    A.freq y ≤ 2*A.freq x := by
  have hd := A.initial_gap hx hy he
  have hδ : A.δ/2 ≤ radius A.b := by linarith [A.δ_rad,A.δ_pos]
  apply freq_compare
  exact energy_diff A.large hx.1.2.1 hy.1.2.1 hx.1.2.2 hy.1.2.2 hδ
    (((A.arc x).y_le (A.arc y) 0).trans hd) (((A.arc x).v_le (A.arc y) 0).trans hd)

lemma stays_close (hx : x ∈ A.valid) (hy : y ∈ A.valid) (he : A.key x = A.key y)
    (hu : u ∈ A.I) :
    (A.arc x).gap (A.arc y) u ≤ thickness A.b A.p 4 := by
  have h := A.arc_solves hx A.D.zero hu
  have h₁ : (A.arc x).gap (A.arc y) 0 + 0/A.S ≤ A.δ := by
    rw [zero_div,add_zero]; linarith [A.initial_gap hx hy he,A.δ_pos]
  exact (A.model y hy).remains h h₁ u right_mem_uIcc

lemma radius_close (hx : x ∈ A.valid) (hy : y ∈ A.valid) (he : A.key x = A.key y)
    (hu : u ∈ A.I) : ‖A.D.y y u‖ ≤ 2*‖A.D.y x u‖ := by
  let Z := A.model y hy
  have h₁ : thickness A.b A.p 4 ≤ radius A.b := (Z.δ_lt 3).le.trans Z.δ_small
  have h₂ : ‖A.D.y x u-A.D.y y u‖ ≤ (A.b^20)⁻¹ :=
    (((A.arc x).y_le _ u).trans (A.stays_close hx hy he hu)).trans
      (h₁.trans (radius_small A.large))
  have h₃ := (A.survives hx).r u hu
  rw [threshold,div_eq_mul_inv] at h₃
  linarith only [h₂,h₃,norm_sub_norm_le (A.D.y y u) (A.D.y x u),
    norm_sub_rev (A.D.y x u) (A.D.y y u),norm_nonneg (A.D.y x u)]

end Family
end
end NewtonI.Cover
