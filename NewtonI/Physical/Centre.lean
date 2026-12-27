import NewtonI.Physical.Track

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles
open scoped Classical
set_option maxRecDepth 3200

open Binary Tube
variable {A : Cover.Family} {U V : History} {s t e L : ℝ}

/-- In physical variables only the relative error enters multiplied by S.
The maximum in the argument is a maximum of the centre velocity error. -/
theorem centre_stability (hs : 0 ≤ s) (h : Solves A.D U 0 s e) (h' : Solves A.D V 0 s 0)
    (hz : U.gap V 0 = 0) (hl : 0 ≤ L)
    (hr : ∀ u ∈ Icc 0 s, A.S*‖U.y u-V.y u‖ ≤ L)
    (ht : t ∈ Icc 0 s) :
    U.cenGap V t ≤ 2*e + A.H*L := by
  have hJ : uIcc (0:ℝ) s = Icc 0 s := uIcc_of_le hs
  have h0 : (0:ℝ) ∈ uIcc 0 s := left_mem_uIcc
  have hT : s ≤ A.T := h.finish.2
  have hc0 := sub_eq_zero.mp (norm_le_zero_iff.mp ((U.c_le V 0).trans_eq hz))
  have ha0 := sub_eq_zero.mp (norm_le_zero_iff.mp ((U.a_le V 0).trans_eq hz))
  obtain ⟨v,hv,hm⟩ := isCompact_uIcc.exists_isMaxOn ⟨0,h0⟩ (h.ca.sub h'.ca).norm
  let W := ‖U.a v-V.a v‖
  have hw : 0 ≤ W := norm_nonneg _
  have bound : ∀ u ∈ uIcc (0:ℝ) s, ‖U.a u-V.a u‖ ≤ W := fun _ hu => hm hu
  have hc (u : ℝ) (hu : u ∈ uIcc (0:ℝ) s) : ‖U.c u-V.c u‖ ≤ W*A.T := by
    have hd : ∀ r ∈ uIcc (0:ℝ) s, HasDerivWithinAt (fun a => U.c a - V.c a)
        (U.a r - V.a r) (uIcc 0 s) r := fun r hp => (h.dc r hp).sub (h'.dc r hp)
    have hd' := (convex_uIcc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le hd bound h0 hu
    rw [hc0,sub_self,sub_zero,sub_zero,Real.norm_of_nonneg (h.within hu).1] at hd'
    exact hd'.trans (mul_le_mul_of_nonneg_left (h.within hu).2 hw)
  have hforce (u : ℝ) (hu : u ∈ uIcc (0:ℝ) s) :
      ‖U.J A.D u - V.J A.D u‖ ≤ A.H*(W*A.T+L/2) := by
    apply (mean_lip A.field A.D.hs (h.within hu) (U.y u) (V.y u) (U.c u) (V.c u)).trans
    refine mul_le_mul_of_nonneg_left (add_le_add (hc u hu) ?_) A.field.nn
    have hl' : A.D.S*‖U.y u-V.y u‖ ≤ L := hr u (by rwa [← hJ])
    linarith only [hl']
  let Z (a : ℝ) := U.a a-U.ec a-(V.a a-V.ec a)
  have hd : ∀ r ∈ uIcc (0:ℝ) s, HasDerivWithinAt Z
      (U.J A.D r-V.J A.D r) (uIcc 0 s) r := fun r hp => (h.da r hp).sub (h'.da r hp)
  have hZ := (convex_uIcc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le hd hforce h0 hv
  have hz0 : Z 0 = 0 := by simp [Z,h.ec,h'.ec,ha0]
  rw [hz0,sub_zero,sub_zero,Real.norm_of_nonneg (h.within hv).1] at hZ
  have hpos := A.field.nn
  have htime : 0 < A.T := A.D.B.hT
  have hZ' : ‖Z v‖ ≤ A.H*(W*A.T+L/2)*A.T :=
    hZ.trans (mul_le_mul_of_nonneg_left (h.within hv).2 (by positivity))
  have ha : W ≤ ‖Z v‖+e := by
    have he : U.a v-V.a v = Z v + (U.ec v-V.ec v) := by unfold Z; abel
    unfold W
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      ((norm_sub_le _ _).trans (by linarith [h.bc v hv,h'.bc v hv])))
  have hq : A.H*A.T^2 ≤ 1/64 := A.quadratic
  have hone : A.T ≤ 1 := A.D.B.hT_le_one
  have hw' : W ≤ 2*e+A.H*L := by
    linarith only [ha,hZ',hw,mul_le_mul_of_nonneg_right hq hw,
      mul_le_mul_of_nonneg_left hone (mul_nonneg hpos hl)]
  rw [History.cen_eq]
  have htu : t ∈ uIcc (0:ℝ) s := hJ.symm ▸ ht
  exact max_le ((hc t htu).trans ((mul_le_of_le_one_right hw hone).trans hw'))
    ((bound t htu).trans hw')

end
end NewtonI.Physical
