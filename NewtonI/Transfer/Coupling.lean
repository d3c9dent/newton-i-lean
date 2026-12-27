import NewtonI.Transfer.Weighted

/-! The same weight controls the response after a bounded continuous
matrix has been added to the position coefficient. -/
open MeasureTheory Set Function
open scoped Topology
namespace NewtonI.Transfer.Weighted
open Linear
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 8192
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {T c C s t u B M : ℝ} {Ω : ℝ → ℝ}
    {S : Linear.System 0 T E} (W : Weighted S Ω C)
    (L : ℝ → Endo E) (hc : ContinuousOn L (Icc 0 T))

lemma identity (hs : s ∈ Icc 0 T) (hu : u ∈ Icc 0 T) (z : E) :
    (S.perturb L hc).X s (0,z) u = S.response u s z +
      ∫ v in s..u, S.response u v (L v ((S.perturb L hc).X s (0,z) v)) := by
  let R := S.perturb L hc
  have hi := uIcc_subset_Icc hs hu
  have h := S.forced_pos hs hu (x:=R.X s (0,z)) (v:=R.V s (0,z))
    (g:=fun v => L v (R.X s (0,z) v)) (fun _ hv => (R.DX s _ (hi hv)).mono hi)
    (fun _ hv => (R.DV s _ (hi hv)).mono hi)
    ((hc.clm_apply (R.cx s (0,z))).mono hi)
  rw [R.pos_start hs,R.vel_start hs] at h
  exact h

include W
lemma inequality (hL : ∀ v ∈ Icc 0 T, ‖L v‖ ≤ B)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hu : u ∈ uIcc s t) (z : E) :
    ‖(S.perturb L hc).X s (0,z) u‖ ≤ Ω u * (C*|t-s| * Ω s * ‖z‖ +
      accum s (fun v => C*B*Ω v*‖(S.perturb L hc).X s (0,z) v‖) u) := by
  let x := (S.perturb L hc).X s (0,z)
  have hu' := uIcc_subset_Icc hs ht hu
  have hi := uIcc_subset_Icc hs hu'
  have hx : ContinuousOn x (uIcc s u) := ((S.perturb L hc).cx _ _).mono hi
  have ht' : |u-s| ≤ |t-s| := by
    rcases mem_uIcc.mp hu with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h.1),abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
      linarith [h.2]
    · rw [abs_of_nonpos (sub_nonpos.mpr h.2),abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
      linarith [h.1]
  have hg : ContinuousOn (fun v => S.response u v (L v (x v))) (uIcc s u) :=
    ((S.response_ct u).mono hi).clm_apply ((hc.mono hi).clm_apply hx)
  have hf : ContinuousOn (fun v => Ω u * (C*B*Ω v*‖x v‖)) (uIcc s u) :=
    continuousOn_const.mul ((continuousOn_const.mul (W.cont.mono hi)).mul hx.norm)
  have h₀ := norm_segment hg hf (fun v hv => W.driven hu' L hL v (hi hv) (x v))
  rw [integral_const_mul] at h₀
  rw [identity L hc hs hu' z, mul_add]
  apply (norm_add_le _ _).trans
  refine add_le_add ((W.impulse s hs u hu' z).trans ?_) h₀
  have h₁ := W.pos hs
  have h₂ := W.pos hu'
  have h₃ := W.nn
  linarith only [mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ C*Ω u*Ω s*‖z‖)]

theorem perturb (hB : 0 ≤ B) (hM : (∫ u in Icc 0 T, Ω u^2) ≤ M)
    (hL : ∀ v ∈ Icc 0 T, ‖L v‖ ≤ B) :
    Weighted (S.perturb L hc) Ω (C*Real.exp (C*B*M)) := by
  have hC := W.nn
  refine ⟨W.short,by positivity,W.cont,W.one,?_⟩
  intro s hs t ht z
  have hw := W.pos hs
  have hh := W.compare hs ht hB hM (((S.perturb L hc).cx s (0,z)).mono (uIcc_subset_Icc hs ht))
    (c:=C*|t-s| *Ω s*‖z‖) (by positivity) (fun u hu => W.inequality L hc hL hs ht hu z)
  apply hh.trans
  exact le_of_eq (by ring)

end
end NewtonI.Transfer.Weighted
