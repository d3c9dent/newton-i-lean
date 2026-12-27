import NewtonI.Kepler.Gronwall

/-! Quantitative control of the oscillatory part alone. The coefficient
of the initial work variation vanishes at the initial time. -/
open Set Function
open scoped RealInnerProductSpace
namespace NewtonI.Kepler
noncomputable section
set_option maxHeartbeats 960000
namespace Arc
variable (P : Arc) {s t u c : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : ℝ → E}

theorem move_to (hs : s ∈ P.I) (ht : t ∈ P.I) (hu : u ∈ uIcc s t)
    (d : ∀ v ∈ P.I, Sigma (P.r v) f (g v) P.I v)
    (hg : ∀ v ∈ uIcc s t, ‖g v‖ ≤ c) :
    ‖f u-f s‖ ≤ c*P.elapsed s t := by
  refine (P.move hs (uIcc_subset_Icc hs ht hu)
    (fun v hv => d v (uIcc_subset_Icc hs ht (uIcc_subset_uIcc_left hu hv)))
    (fun v hv => hg v (uIcc_subset_uIcc_left hu hv))).trans ?_
  exact mul_le_mul_of_nonneg_left (P.elapsed_mono hs ht hu)
    ((norm_nonneg _).trans (hg u hu))

theorem bound_to (hs : s ∈ P.I) (ht : t ∈ P.I) (hu : u ∈ uIcc s t)
    (d : ∀ v ∈ P.I, Sigma (P.r v) f (g v) P.I v)
    (hg : ∀ v ∈ uIcc s t, ‖g v‖ ≤ c) :
    ‖f u‖ ≤ ‖f s‖+c*P.elapsed s t := by
  linarith only [norm_sub_norm_le (f u) (f s),P.move_to hs ht hu d hg]

def gain (K : ℝ) := 512*(16*K^2)^4*boost K
lemma gain_pos : 0 < gain P.K := by
  change 0 < 512*P.C^4*boost P.K
  have := P.Cpos; have := P.boost_pos; positivity
end Arc

namespace Variation
open Arc
variable {P : Arc} (V : Variation P) {t : ℝ}

lemma quadratic_compare {x y a : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a)
    (h : x^2 ≤ y^2+a*x) : x ≤ y+a := by
  by_contra! h'
  linarith only [h,mul_lt_mul_of_pos_right h' (by linarith : 0 < x),
    mul_le_mul_of_nonneg_left (by linarith : y ≤ x) hy]

theorem amplitude (ht : t ∈ P.I) :
    V.Y t ≤ V.Y V.s + (gain P.K*V.size V.s/P.q^2)*P.elapsed V.s t := by
  have hsub := uIcc_subset_Icc V.start ht
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨V.s,left_mem_uIcc⟩ (V.cY.mono hsub)
  have hp := P.qpos
  have hs := V.size_nn V.s
  have hb := P.boost_pos
  have hg := P.gain_pos
  let D := gain P.K*V.size V.s/P.q^2
  have hd : 0 ≤ D := by unfold D; positivity
  have h₁ (u) (hu : u ∈ uIcc V.s t) : ‖V.Nd u‖ ≤ D*V.Y m := by
    rw [Real.norm_eq_abs]
    unfold D
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < P.q^2),mul_comm]
    apply (V.Nd_bound (hsub hu)).trans
    change _ ≤ 512*P.C^4*boost P.K * V.size V.s * V.Y m
    have h₂ : V.Y u ≤ V.Y m := hmax hu
    have h₃ := mul_le_mul h₂ (V.size_control (hsub hu)) (V.size_nn u) (V.Ynn m)
    linarith only [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ P.C^4)]
  have h₂ := P.move_to V.start ht hm (fun _ => V.dN) h₁
  rw [Real.norm_eq_abs,← V.Y2,← V.Y2] at h₂
  have h₃ : V.Y t ≤ V.Y m := hmax right_mem_uIcc
  apply h₃.trans
  apply quadratic_compare (V.Ynn _) (mul_nonneg hd (P.elapsed_nn _ _))
  linarith only [(abs_le.mp h₂).2]

end Variation
end
end NewtonI.Kepler
