import NewtonI.Tube.Feedback

/-! A primitive-form estimate on any closed subinterval. The error
in the acceleration equation enters through its primitive only. -/
open MeasureTheory Set Function Filter
open scoped RealInnerProductSpace Topology
namespace NewtonI.Tube
open Linear Transfer
noncomputable section
set_option maxHeartbeats 960000
set_option synthInstance.maxSize 8192
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {T b M s t B F D : ℝ} {p : ℕ}
    {P : Profile T b M p} {S : Linear.System 0 T E}
    {x v e g : ℝ → E}

lemma forced_bound (hc : Controls P S) (hb : 2 ≤ b) (hT : T ≤ 1)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    {z f : ℝ → E × E} (cf : ContinuousOn f (uIcc s t))
    (hf : ∀ u ∈ uIcc s t, ‖f u‖ ≤ D)
    (dz : ∀ u ∈ uIcc s t, HasDerivWithinAt z (phase (S.L u) (z u)+f u) (uIcc s t) u) :
    ‖z t‖ ≤ b^p*(‖z s‖+D) := by
  have hp : 0 < b := by linarith
  have hd := (norm_nonneg _).trans (hf _ left_mem_uIcc)
  have h := S.frame.duhamel hs ht dz cf
  have h₁ (u) (hu : u ∈ uIcc s t) (w : E × E) : ‖S.frame.map t u w‖ ≤ b^p*‖w‖ :=
    ((S.transfer t u).le_opNorm w).trans (mul_le_mul_of_nonneg_right
      (hc.phase _ (uIcc_subset_Icc hs ht hu) _ ht) (norm_nonneg _))
  have h₂ : ‖∫ u in s..t, S.frame.map t u (f u)‖ ≤ b^p*D := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=b^p*D) ?_).trans
      (mul_le_of_le_one_right (by positivity) (unit_segment hT hs ht))
    intro u hu
    exact (h₁ u (uIoc_subset_uIcc hu) _).trans (mul_le_mul_of_nonneg_left
      (hf _ (uIoc_subset_uIcc hu)) (by positivity))
  rw [h,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (h₁ _ left_mem_uIcc _) h₂)

structure Driven (S : Linear.System 0 T E) (s t : ℝ) (x v e g : ℝ → E)
    (B F D : ℝ) : Prop where
  dx : ∀ u ∈ uIcc s t, HasDerivWithinAt x (v u) (uIcc s t) u
  dv : ∀ u ∈ uIcc s t, HasDerivWithinAt (fun u => v u-e u) (S.L u (x u)+g u) (uIcc s t) u
  ce : ContinuousOn e (uIcc s t)
  cg : ContinuousOn g (uIcc s t)
  based : e s = 0
  error : ∀ u ∈ uIcc s t, ‖e u‖ ≤ D
  drive : ∀ u ∈ uIcc s t, ‖g u‖ ≤ B*‖x u‖+F

namespace Driven
variable (A : Driven S s t x v e g B F D)
include A

lemma corrected (hc : Stable P S B) (hb : 2 ≤ b) (hT : T ≤ 1)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hB : 0 < B) (hf : 0 ≤ F) :
    ‖(x t,v t-e t)‖ ≤ b^p*(‖(x s,v s)‖+D+F) := by
  have hD := (norm_nonneg _).trans (A.error _ left_mem_uIcc)
  have hp : 0 < b := by linarith
  have hx : ContinuousOn x (uIcc s t) := fun u hu => (A.dx u hu).continuousWithinAt
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ/(b^p*B)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨L,cL,hL,hg⟩ := approximate hB hf he hx A.cg A.drive
  have ha := hc.added L cL.continuousOn (fun u _ => hL u)
  let f (u : ℝ) := (e u,g u - L u (x u))
  let z (u : ℝ) := (x u,v u-e u)
  have cf : ContinuousOn f (uIcc s t) :=
    A.ce.prodMk (A.cg.sub (cL.continuousOn.clm_apply hx))
  have h₁ (u) (hu : u ∈ uIcc s t) : ‖f u‖ ≤ D+F+B*ε := by
    unfold f; rw [Prod.norm_def]
    exact max_le (by linarith [A.error u hu,mul_pos hB he]) (by linarith [hg u hu])
  have h₂ (u) (hu : u ∈ uIcc s t) :
      HasDerivWithinAt z (phase ((S.perturb L cL.continuousOn).L u) (z u)+f u) (uIcc s t) u := by
    refine ((A.dx u hu).prodMk (A.dv u hu)).congr_deriv ?_
    change (v u,S.L u (x u)+g u) = (v u-e u+e u,S.L u (x u)+L u (x u)+(g u-L u (x u)))
    rw [sub_add_cancel,add_assoc,add_sub_cancel]
  have h₃ := forced_bound ha hb hT hs ht cf h₁ h₂
  unfold z at h₃
  rw [A.based,sub_zero] at h₃
  have h₄ : b^p*B*ε = δ := mul_div_cancel₀ _ (by positivity)
  linarith only [h₃,h₄]

theorem bound (hc : Stable P S B) (hb : 2 ≤ b) (hT : T ≤ 1)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hB : 0 < B) (hf : 0 ≤ F) :
    ‖(x t,v t)‖ ≤ b^p*(‖(x s,v s)‖+D+F)+D := by
  have h := A.corrected hc hb hT hs ht hB hf
  have he := A.error t right_mem_uIcc
  have hd := (norm_nonneg _).trans he
  rw [Prod.norm_def] at h ⊢
  refine max_le ((le_max_left _ _).trans (h.trans (le_add_of_nonneg_right hd))) ?_
  linarith only [norm_sub_norm_le (v t) (e t),he,(le_max_right _ _).trans h]

end Driven
end
end NewtonI.Tube
