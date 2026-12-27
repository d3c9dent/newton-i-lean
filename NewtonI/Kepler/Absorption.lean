import NewtonI.Kepler.Peak

/-! Absorb the short-arc oscillatory feedback. Retain two powers of
the elapsed Sundman time in the clock displacement. -/
open Set Function
open scoped RealInnerProductSpace
namespace NewtonI.Kepler.Variation
noncomputable section
set_option maxHeartbeats 1300000
variable {P : Arc} (V : Variation P) {M t u : ℝ} (h : V.d V.s = 0)
include h

lemma local_positions (ht : t ∈ P.I) (hu : u ∈ uIcc V.s t)
    (hm : ∀ v ∈ uIcc V.s t, V.peak v ≤ M) :
    ‖V.X u‖ ≤ 2*P.C^3*M*P.elapsed V.s t ∧
    |V.R u| ≤ 2*P.C^3*M*P.elapsed V.s t := by
  have he (v) (hv : v ∈ uIcc V.s t) := V.tidal_peak
    (uIcc_subset_Icc V.start ht hv) (hm v hv)
  have hx := P.move_to V.start ht hu (fun _ => V.dX) (fun v hv => (he v hv).1)
  have hr := P.move_to V.start ht hu (fun _ => V.dR)
    (fun v hv => (Real.norm_eq_abs _).le.trans (he v hv).2)
  rw [V.X0,h,sub_zero] at hx
  rw [V.R0,V.γ0 h,sub_zero,Real.norm_eq_abs] at hr
  exact ⟨hx,hr⟩

lemma local_clock (ht : t ∈ P.I) (hu : u ∈ uIcc V.s t)
    (hm : ∀ v ∈ uIcc V.s t, V.peak v ≤ M) :
    |V.θ u| ≤ 2*P.C^3*M*P.elapsed V.s t^2 := by
  have he := P.move_to V.start ht hu (fun _ => V.dθ)
    (fun v hv => (Real.norm_eq_abs _).le.trans (V.local_positions h ht hv hm).2)
  rw [V.θ0,sub_zero,Real.norm_eq_abs] at he
  linarith only [he]

lemma local_velocities (ht : t ∈ P.I) (hb : P.Brief V.s t) (hu : u ∈ uIcc V.s t)
    (hm : ∀ v ∈ uIcc V.s t, V.peak v ≤ M) :
    ‖V.W u‖ ≤ P.a V.s*V.budget t + (2*P.C^3*P.q*M+3*V.budget t)*P.elapsed V.s t ∧
    |V.B u| ≤ P.a V.s*V.budget t + (2*P.C^3*P.q*M+3*V.budget t)*P.elapsed V.s t := by
  have he (v) (hv : v ∈ uIcc V.s t) := V.driven_peak h ht hb hv (hm v hv)
  have hw := P.bound_to V.start ht hu (fun _ => V.dW) (fun v hv => (he v hv).1)
  have hr := P.bound_to V.start ht hu (fun _ => V.dB)
    (fun v hv => (Real.norm_eq_abs _).le.trans (he v hv).2)
  rw [V.W0,V.impulse_w h] at hw
  rw [V.B0,Real.norm_eq_abs,Real.norm_eq_abs] at hr
  exact ⟨hw.trans (add_le_add_left (V.start_budget t) _),
    hr.trans (add_le_add_left ((V.impulse_β h).trans (V.start_budget t)) _)⟩

lemma feedback (ht : t ∈ P.I) (hb : P.Brief V.s t) (hu : u ∈ uIcc V.s t)
    (hm : ∀ v ∈ uIcc V.s t, V.peak v ≤ M) :
    V.peak u ≤ 3*P.width V.s t*V.budget t+2*P.C^3*P.q*M*P.elapsed V.s t := by
  have hM := (V.peak_nn u).trans (hm u hu)
  have hp := P.qpos
  have hc := P.Cpos
  have he := P.elapsed_nn V.s t
  have h₀ := mul_nonneg (P.apos V.start).le (V.budget_nn t)
  have h₁ := mul_nonneg he (V.budget_nn t)
  have h₂ := mul_le_mul_of_nonneg_left (P.brief_q hb)
    (show 0 ≤ 2*P.C^3*P.q*M*P.elapsed V.s t by positivity)
  obtain ⟨hx,hr⟩ := V.local_positions h ht hu hm
  obtain ⟨hw,hh⟩ := V.local_velocities h ht hb hu hm
  rw [V.peak_le,Arc.width]
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · linarith only [hw,h₀]
  · linarith only [hh,h₀]
  · linarith only [mul_le_mul_of_nonneg_left hx hp.le,h₀,h₁]
  · linarith only [mul_le_mul_of_nonneg_left hr hp.le,h₀,h₁]
  · linarith only [mul_le_mul_of_nonneg_left (V.local_clock h ht hu hm) (sq_nonneg P.q),
      h₀,h₁,h₂]

theorem peak_control (ht : t ∈ P.I) (hb : P.Brief V.s t) (hu : u ∈ uIcc V.s t) :
    V.peak u ≤ 6*P.width V.s t*V.budget t := by
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨V.s,left_mem_uIcc⟩ (V.cpeak.mono (uIcc_subset_Icc V.start ht))
  have h₀ : 4*P.C^3 ≤ Arc.scale P.K := by
    rw [P.scale_eq]
    linarith [pow_le_pow_right₀ P.C1 (by decide : 3 ≤ 4),one_le_pow₀ (n:=3) P.C1]
  have h₁ := (mul_le_mul_of_nonneg_right h₀
    (mul_nonneg P.qpos.le (P.elapsed_nn V.s t))).trans hb
  have h₂ := mul_le_mul_of_nonneg_right h₁ (V.peak_nn m)
  have h₃ := V.feedback h ht hb hm (M:=V.peak m) (fun _ h' => hmax h')
  apply le_trans (show V.peak u ≤ V.peak m from hmax hu)
  linarith only [h₂,h₃]

end
end NewtonI.Kepler.Variation
