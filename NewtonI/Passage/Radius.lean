import NewtonI.Passage.Span

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

/-! The two radial scales on a fast orbit. The cube formulation
is useful for sign-free estimates of the time densities. -/

variable {s m H t a T G R l r τ : ℝ} {y u g F : ℝ → R3}
    (o : Orbit s m H y u g F) (w : WorkTest s m H T a G y u g)
include o w

theorem lower_radius (ht : t ∈ Icc 0 s) (hτ : τ ∈ Icc 0 s) (h : ‖y τ‖ ≤ ‖y t‖) :
    a*|t-τ| ≤ 40*‖y t‖ ∧ m*(t-τ)^2 ≤ 3200*‖y t‖^3 := by
  have hr := o.pos _ ht
  have hR : 0 < 2*‖y t‖ := by positivity
  have he : slope a m (2*‖y t‖) * |t-τ| ≤ 20*(2*‖y t‖) := by
    rcases le_total τ t with hp|hp
    · rw [abs_of_nonneg (sub_nonneg.mpr hp)]
      exact span o w hτ ht hp fun x hx => diameter o w hτ ht hp h le_rfl hx
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hp)]
      exact span o w ht hτ hp fun x hx => diameter o w ht hτ hp le_rfl h hx
  constructor
  · linarith [mul_le_mul_of_nonneg_right (le_slope (a:=a) o.mass hR) (abs_nonneg (t-τ))]
  · have hs := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) he 2
    rw [mul_pow,show Real.sqrt _ ^2 = _ from slope_sq (a:=a) o.mass hR,sq_abs] at hs
    have hk : m*(2*‖y t‖)⁻¹*(t-τ)^2 ≤ 1600*‖y t‖^2 := by
      linarith [mul_nonneg (sq_nonneg a) (sq_nonneg (t-τ))]
    field_simp at hk
    linarith

lemma dr_bound (ht : t ∈ Icc 0 s) (hr : ‖y t‖ ≤ R) :
    |dr y u g t| ≤ 6*R*slope a m R := by
  have hR := (o.pos _ ht).trans_le hr
  have hG := w.short.trans ((show a/100 ≤ a by linarith [w.positive]).trans (le_slope o.mass hR))
  have h := abs_le.mp (dr_err w ht hr)
  have hj := abs_le.mp (J_bound o w ht hr)
  apply abs_le.mpr; constructor <;> linarith [mul_le_mul_of_nonneg_left hG hR.le,
    mul_nonneg hR.le (show 0 ≤ slope a m R from Real.sqrt_nonneg _)]

omit o w in
lemma upper_algebra {p d : ℝ} (hm : 0 < m) (ha : 0 < a) (hp : 0 < p)
    (hd : 0 ≤ d) (hR : 0 < R) (h : R^2-p^2 ≤ 6*R*slope a m R*d) :
    R ≤ 2*p ∨ R ≤ 12*a*d ∨ R^3 ≤ 128*m*d^2 := by
  by_cases h₁ : R ≤ 2*p
  · exact .inl h₁
  refine Or.inr ?_
  have h₂ : R ≤ 8*slope a m R*d := by
    apply (mul_le_mul_iff_right₀ hR).mp
    linarith [pow_le_pow_left₀ (show 0 ≤ 2*p by positivity) (le_of_not_ge h₁) 2]
  by_cases h₃ : R ≤ 12*a*d
  · exact .inl h₃
  have h₄ := pow_le_pow_left₀ hR.le h₂ 2
  rw [mul_pow,mul_pow,slope_sq hm hR] at h₄
  have h₅ : R^2 ≤ 128*m*R⁻¹*d^2 := by
    linarith [pow_le_pow_left₀ (show 0 ≤ 12*a*d by positivity) (le_of_not_ge h₃) 2,
      mul_nonneg (sq_nonneg a) (sq_nonneg d)]
  field_simp at h₅
  exact Or.inr (by linarith)

theorem upper_radius (ht : t ∈ Icc 0 s) (hτ : τ ∈ Icc 0 s) :
    ‖y t‖ ≤ 2*‖y τ‖ ∨ ‖y t‖ ≤ 12*a*|t-τ| ∨ ‖y t‖^3 ≤ 128*m*(t-τ)^2 := by
  have sub := uIcc_subset_Icc hτ ht
  obtain ⟨v,hv,hmax⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc
    (o.cy.norm.mono sub)
  let R := ‖y v‖
  have hR : 0 < R := o.pos _ (sub hv)
  have hc : 0 ≤ 6*R*slope a m R := by unfold slope; positivity
  have hd : R^2 - ‖y τ‖^2 ≤ 6*R*slope a m R*|t-τ| := by
    have h := (convex_uIcc τ t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=fun x => ‖y x‖^2) (f':=dr y u g) (C:=6*R*slope a m R)
      (fun x hx => (dr_sq o (sub hx)).mono sub)
      (fun x hx => by rw [Real.norm_eq_abs]; exact dr_bound o w (sub hx) (hmax hx))
      left_mem_uIcc hv
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
    refine (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left ?_ hc))
    rcases mem_uIcc.mp hv with h1|h1 <;> exact abs_le.mpr (by
      constructor <;> linarith [h1.1,h1.2,le_abs_self (t-τ),neg_le_abs (t-τ)])
  have htr : ‖y t‖ ≤ R := hmax right_mem_uIcc
  rcases upper_algebra o.mass w.positive (o.pos _ hτ) (abs_nonneg _) hR hd with h|h|h
  · exact .inl (htr.trans h)
  · exact .inr (.inl (htr.trans h))
  · rw [sq_abs] at h
    exact .inr (.inr ((pow_le_pow_left₀ (norm_nonneg _) htr 3).trans h))

end
end NewtonI.Passage
