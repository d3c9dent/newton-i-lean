import NewtonI.Binary.Proposition

/-! Reduction of the simultaneous comparison event to the numerical
field hypotheses used for signed transfer. In particular the small
constant here is I.H, not the Lipschitz constant of an extension. -/
open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI
open Particles Binary Pair
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192

namespace VP.Picard.Initial
variable (I : Initial) {n : ℕ} {b T M : ℝ}
    (ht : 0 < T) (hT : T ≤ I.T₀) (hn : 0 < n) (hb : 0 < b)

theorem comparison_gradient (x : Two) {t : ℝ} (h : t ∈ Icc 0 T) :
    let D := I.comparison ht hT hn hb
    ‖D.F x t‖ ≤ I.H * ‖D.y x t‖ := by
  intro D
  rw [D.F_eq,norm_smul,Setup.y,relX,norm_smul,mul_left_comm I.H]
  exact mul_le_mul_of_nonneg_left (I.reference_gradient ht hT _ h _ _) (norm_nonneg _)

theorem comparison_orbit {x : Two}
    (h : Survives (I.comparison ht hT hn hb) n b M x) :
    let D := I.comparison ht hT hn hb
    Pair.Orbit T 1 I.H (D.y x) (D.u x) 0 (D.F x) := by
  intro D
  exact ⟨ht.le,one_pos,I.H_pos.le,h.orbit.pos,h.orbit.dy,h.orbit.du,h.orbit.cg,h.orbit.cF,
    fun _ hp => I.comparison_gradient ht hT hn hb x hp⟩
end VP.Picard.Initial

namespace Pair.Orbit
variable {T H t : ℝ} {y u F : ℝ → R3} (o : Orbit T 1 H y u 0 F)
include o

lemma dy_zero (ht : t ∈ Icc 0 T) : HasDerivWithinAt y (u t) (Icc 0 T) t := by
  simpa using o.dy t ht

lemma de_zero (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (en 1 y u) ⟪u t,F t⟫ (Icc 0 T) t :=
  energy_deriv (o.dy_zero ht) (o.du t ht) (o.pos t ht)

lemma dvirial (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun w => ⟪y w,u w⟫)
      (2*en 1 y u t + 2*‖y t‖⁻¹ + ⟪y t,F t⟫) (Icc 0 T) t := by
  simpa only [en,mul_one] using virial_deriv (o.dy_zero ht) (o.du t ht) (o.pos t ht)

lemma dradius_sq (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun w => ‖y w‖^2) (2*⟪y t,u t⟫) (Icc 0 T) t := by
  simpa only [real_inner_comm (u t)] using (o.dy_zero ht).norm_sq

lemma accel_bound (ht : t ∈ Icc 0 T) :
    ‖acceleration 1 (y t) (F t)‖ ≤ 2*(‖y t‖^2)⁻¹ + H*‖y t‖ := by
  rw [acceleration]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_coulombK]
  norm_num
  exact o.bound _ ht

/-- First branch in Step 1 of p:binarytransfer. -/
theorem far (hT : T < 0.089) (hh : H*T^2 ≤ 1/64)
    (hr : 1 ≤ ‖y 0‖) (hv : 3*T*‖u 0‖ ≤ ‖y 0‖) (ht : t ∈ Icc 0 T) :
    ‖y 0‖/2 < ‖y t‖ ∧ ‖y t‖ < 2*‖y 0‖ := by
  let r := ‖y 0‖
  let C := 8 + 2*H*r
  have hH := o.strength
  have ht0 := o.time
  have hr' : 1 ≤ r := hr
  have hc : 0 ≤ C := by unfold C r; positivity
  have hct : (‖u 0‖+C*T)*T < r/2 := by
    have h1 : T^2 < 0.008 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right hh (norm_nonneg (y 0))
    unfold C r
    linarith
  have hsmall (s) (hs : s ∈ Icc 0 T) (h : ∀ w ∈ Icc 0 s, ‖y w-y 0‖ ≤ r/2) :
      ‖y s-y 0‖ < r/2 := by
    have hf (w) (hw : w ∈ Icc 0 s) : ‖acceleration 1 (y w) (F w)‖ ≤ C := by
      have hj := h w hw
      have hl : (1:ℝ)/2 ≤ ‖y w‖ := by
        linarith [norm_le_norm_add_norm_sub (y w) (y 0)]
      have hu : ‖y w‖ ≤ 2*r := by
        rw [norm_sub_rev] at hj
        linarith [norm_le_norm_add_norm_sub (y 0) (y w)]
      have hi := inv_anti₀ (by norm_num : (0:ℝ) < (1/2)^2)
        (pow_le_pow_left₀ (by norm_num) hl 2)
      norm_num at hi
      apply (o.accel_bound (Icc_subset_Icc_right hs.2 hw)).trans
      unfold C
      linarith [mul_le_mul_of_nonneg_left hu hH]
    have hu (v) (hv' : v ∈ Icc 0 s) : ‖u v‖ ≤ ‖u 0‖+C*T := by
      have d := displacement o.du le_rfl (hv'.2.trans hs.2) hv'.1
        (fun w hw => hf w (Icc_subset_Icc_right hv'.2 hw))
      rw [sub_zero,norm_sub_rev] at d
      exact (norm_le_norm_add_norm_sub (u 0) (u v)).trans
        (add_le_add le_rfl (d.trans (mul_le_mul_of_nonneg_left (hv'.2.trans hs.2) hc)))
    have d := displacement (v:=u) (fun _ h' => o.dy_zero h') le_rfl hs.2 hs.1 hu
    rw [sub_zero] at d
    exact d.trans_lt ((mul_le_mul_of_nonneg_left hs.2 (by positivity : 0 ≤ ‖u 0‖+C*T)).trans_lt hct)
  have hd : ‖y t-y 0‖ < r/2 := by
    by_contra! h
    obtain ⟨s,hs,he,hh'⟩ := first_level ht.1
      ((o.cy.sub (continuousOn_const (c:=y 0))).norm.mono (Icc_subset_Icc_right ht.2))
      (by simp; positivity : ‖y 0-y 0‖ ≤ r/2) h
    exact (hsmall s (Icc_subset_Icc_right ht.2 hs) hh').ne he
  constructor
  · linarith [norm_le_norm_add_norm_sub (y t) (y 0)]
  · rw [norm_sub_rev] at hd
    linarith [norm_le_norm_add_norm_sub (y 0) (y t)]

end Pair.Orbit
end
end NewtonI
