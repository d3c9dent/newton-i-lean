import NewtonI.Passage.Fast

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

namespace Arc
variable (P : Arc) {t : ℝ}

lemma far_base (hf : P.Far) : P.T*P.Q ≤ P.r 0 := by
  unfold Far at hf
  linarith [mul_le_mul_of_nonneg_left P.incident P.time.le,
    mul_le_mul_of_nonneg_right P.short (P.rr P.zero).le,P.rr P.zero]

lemma far_mass (hf : P.Far) : 1000*P.m ≤ P.r 0 ^ 3 := by
  have h : 1000 ≤ (P.T*P.b)^3 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) P.large 3)
    norm_num
  linarith [pow_le_pow_left₀ (mul_pos P.time P.QQ).le (P.far_base hf) 3,
    mul_le_mul_of_nonneg_left h P.mm.le,mul_le_mul_of_nonneg_right P.small_mass
      (pow_pos P.time 3).le]

def farC := (1/100+2*P.H)*P.r 0

lemma farC_pos : 0 < P.farC := mul_pos (by linarith [P.HH]) (P.rr P.zero)

lemma far_acc (hf : P.Far) (ht : t ∈ P.J₀)
    (hl : P.r 0/2 ≤ P.r t) (hu : P.r t ≤ 2*P.r 0) :
    ‖acceleration P.m (P.y t) (P.F t)‖ ≤ P.farC := by
  have hr := P.rr P.zero
  have him : impulseDensity P.m P.y t ≤ P.r 0/200 := by
    have h := inv_anti₀ (by positivity : 0 < (P.r 0/2)^2)
      (pow_le_pow_left₀ (by positivity) hl 2)
    refine (mul_le_mul_of_nonneg_left h P.mm.le).trans ?_
    field_simp
    rw [div_eq_mul_inv]; linarith [P.far_mass hf,P.mm]
  apply (acceleration_bound P.orbit ht).trans
  unfold farC
  linarith [mul_le_mul_of_nonneg_left hu P.HH]

lemma far_disp (hf : P.Far) : (‖P.u 0‖+P.farC*P.T+P.G)*P.T < P.r 0/2 := by
  have hg : P.G ≤ P.r 0/10^6 := by linarith [P.G_tiny,P.far_base hf]
  unfold Far at hf
  unfold farC
  linarith [P.rr P.zero,mul_le_mul_of_nonneg_right P.window (P.rr P.zero).le,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ P.time.le P.short 2) (P.rr P.zero).le,
    mul_le_mul_of_nonneg_right P.short P.GG]

lemma far_pre (hf : P.Far) (ht : t ∈ P.J₀)
    (hb : ∀ v ∈ Icc 0 t, P.r 0/2 ≤ P.r v ∧ P.r v ≤ 2*P.r 0) :
    ‖P.v t‖ ≤ ‖P.u 0‖+P.farC*P.T+P.G := by
  have h := displacement P.orbit.du le_rfl ht.2 ht.1 (fun x hx =>
    P.far_acc hf (Icc_subset_Icc_right ht.2 hx) (hb x hx).1 (hb x hx).2)
  rw [sub_zero,norm_sub_rev] at h
  unfold v
  linarith [norm_add_le (P.u t) (P.g t),P.primitive _ ht,
    norm_le_norm_add_norm_sub (P.u 0) (P.u t),
    mul_le_mul_of_nonneg_left (ht.2.trans P.duration) P.farC_pos.le]

theorem far_radius (hf : P.Far) (ht : t ∈ P.J₀) :
    P.r 0 / 2 ≤ P.r t ∧ P.r t ≤ 2*P.r 0 := by
  have hr := P.rr P.zero
  have hnorm (v) (hv : ‖P.y v-P.y 0‖ ≤ P.r 0/2) :
      P.r 0/2 ≤ P.r v ∧ P.r v ≤ 2*P.r 0 := by
    constructor
    · linarith [norm_le_norm_add_norm_sub (P.y v) (P.y 0)]
    · rw [norm_sub_rev] at hv
      linarith [norm_le_norm_add_norm_sub (P.y 0) (P.y v)]
  apply hnorm
  by_contra! h
  obtain ⟨v,hv,he,hb⟩ := first_level ht.1
    ((P.orbit.cy.sub (continuousOn_const (c:=P.y 0))).norm.mono (Icc_subset_Icc_right ht.2))
      (by simp; positivity : ‖P.y 0-P.y 0‖ ≤ P.r 0/2) h.le
  have h₁ := hv.2.trans ht.2
  have hd := displacement P.orbit.dy le_rfl h₁ hv.1 (fun x hx =>
    P.far_pre hf (Icc_subset_Icc_right h₁ hx) (fun z hz =>
      hnorm z (hb z (Icc_subset_Icc_right hx.2 hz))))
  rw [sub_zero] at hd
  have hc : 0 ≤ ‖P.u 0‖+P.farC*P.T+P.G := add_nonneg
    (add_nonneg (norm_nonneg _) (mul_pos P.farC_pos P.time).le) P.GG
  exact he.not_lt (hd.trans_lt ((mul_le_mul_of_nonneg_left (h₁.trans P.duration) hc).trans_lt
    (P.far_disp hf)))

theorem far_speed (hf : P.Far) (ht : t ∈ P.J₀) :
    ‖P.v t‖ ≤ (3+2*P.H)*P.M*P.Q := by
  apply (P.far_pre hf ht fun _ h => P.far_radius hf (Icc_subset_Icc_right ht.2 h)).trans
  have he := mul_le_of_le_one_right P.farC_pos.le (show P.T ≤ 1 by linarith [P.short])
  unfold farC at *
  linarith [P.v₀,P.r₀,mul_le_mul_of_nonneg_left P.r₀ P.HH,P.G_small,
    le_mul_of_one_le_left P.QQ.le P.support,P.QQ]

end Arc

end
end NewtonI.Passage
