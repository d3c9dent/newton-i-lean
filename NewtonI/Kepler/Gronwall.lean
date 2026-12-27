import NewtonI.Kepler.Length

/-! Exponential comparison in the reciprocal-radius clock. The growth
factor is independent of the binary frequency and of both endpoints. -/
open Set Function MeasureTheory
open scoped RealInnerProductSpace
namespace NewtonI.Kepler
noncomputable section
set_option maxHeartbeats 920000
namespace Arc
variable (P : Arc) {s t M : ℝ}

theorem exponential {f g : ℝ → ℝ} (hs : s ∈ P.I) (ht : t ∈ P.I) (hM : 0 ≤ M)
    (hf : 0 ≤ f s) (hd : ∀ u ∈ P.I, Sigma (P.r u) f (g u) P.I u)
    (hg : ∀ u ∈ P.I, P.q^2*|g u| ≤ M*f u) :
    f t ≤ Real.exp (M*(2*span P.K)) * f s := by
  classical
  let m := M/P.q^2
  let w (v : ℝ) := Real.exp (m * P.clock v)
  let d (v : ℝ) := if v ∈ P.I then P.r v else 1
  have hd' (v) (hv : v ∈ P.I) : d v = P.r v := by simp only [d,hv,ite_true]
  have hp (v) : 0 < d v := by
    unfold d
    split
    · exact P.rpos ‹_›
    · exact one_pos
  have hw (v) : 0 < w v := Real.exp_pos _
  have hm : 0 ≤ m := div_nonneg hM (sq_nonneg _)
  have hq : 0 < P.q^2 := pow_pos P.qpos _
  have h₁ (v) (hv : v ∈ P.I) :
      ∃ z, HasDerivWithinAt f z P.I v ∧ |d v*z| ≤ m*f v := by
    refine ⟨_,(hd v hv).deriv,?_⟩
    rw [smul_eq_mul,hd' v hv,mul_inv_cancel_left₀ (P.rpos hv).ne']
    rw [show m = M/P.q^2 from rfl,div_mul_eq_mul_div,le_div_iff₀ hq,mul_comm]
    exact hg v hv
  have h₂ (v) (hv : v ∈ P.I) :
      HasDerivWithinAt w (m*w v/d v) P.I v := by
    refine ((P.clock_deriv hv).const_mul m).exp.congr_deriv ?_
    rw [hd' v hv,div_eq_mul_inv]
    unfold w
    ring
  obtain ⟨h₃,h₄⟩ := Transfer.monotone_energy h₁ h₂ hw hp
  have ratio {a b : ℝ} (ha : a ∈ P.I) (hb : b ∈ P.I) :
      w a / w b ≤ Real.exp (M*(2*span P.K)) := by
    unfold w
    rw [← Real.exp_sub,Real.exp_le_exp,← mul_sub]
    have hc : m*(2*span P.K*P.q^2) = M*(2*span P.K) := by
      have := P.qpos; unfold m; field_simp
    exact (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (P.elapsed_bound hb ha)) hm).trans hc.le
  rcases le_total s t with h|h
  · have hn : f t/w t ≤ f s/w s := h₄ hs ht h
    have hn' : f t ≤ (w t / w s)*f s := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (hw s),mul_comm (w t)]
      exact (div_le_div_iff₀ (hw t) (hw s)).mp hn
    exact hn'.trans (mul_le_mul_of_nonneg_right (ratio ht hs) hf)
  · have hn : f t*w t ≤ f s*w s := h₃ ht hs h
    have hn' : f t ≤ (w s / w t)*f s := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (hw t),mul_comm (w s)]
      exact hn
    exact hn'.trans (mul_le_mul_of_nonneg_right (ratio hs ht) hf)

def boost (K : ℝ) := Real.exp (512*(16*K^2)^4*(2*span K))
lemma boost_one : 1 ≤ boost P.K := by
  rw [boost,Real.one_le_exp_iff]
  have := P.span_pos; positivity
lemma boost_pos : 0 < boost P.K := Real.exp_pos _
end Arc

namespace Variation
open Arc
variable {P : Arc} (V : Variation P) {t : ℝ}

theorem total_control (ht : t ∈ P.I) : V.total t ≤ boost P.K*V.total V.s :=
  P.exponential (g:=fun u => V.Nd u + 2*V.η u*V.ηdot u) (M:=512*P.C^4)
    V.start ht (by positivity) (V.total_nn _) (fun _ => V.dtotal) (fun _ => V.total_bound)

lemma total_size (t : ℝ) : V.total t ≤ V.size t^2 := by
  rw [V.total_eq,size]
  linarith only [mul_nonneg (V.Ynn t) (abs_nonneg (V.η t))]

theorem size_control (ht : t ∈ P.I) : V.size t ≤ 2*boost P.K*V.size V.s := by
  have hb := P.boost_pos
  have hs := V.size_nn V.s
  apply le_of_sq_le_sq _ (by positivity)
  have h₁ : boost P.K ≤ boost P.K^2 := le_self_pow₀ P.boost_one (by decide)
  linarith only [V.size_sq t,V.total_control ht,
    mul_le_mul_of_nonneg_left (V.total_size V.s) hb.le,
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (V.size V.s)),
    mul_nonneg hb.le (sq_nonneg (V.size V.s))]

end Variation
end
end NewtonI.Kepler
