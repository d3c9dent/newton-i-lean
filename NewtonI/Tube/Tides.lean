import NewtonI.Tube.Derivative

/-! Tidal acceleration is uniformly Lipschitz in the relative
position. In the centre position its Lipschitz cost is proportional
to the relative separation. Only a bound on the Hessian is needed. -/
open Set Function
open scoped RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI
open Binary Linear
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

structure Curvature (B : NewtonBackground) (H R : ℝ) : Prop extends Gradient B H where
  pos : 0 ≤ R
  lip : ∀ t ∈ Icc 0 B.T, ∀ x y, ‖spatial B t x-spatial B t y‖ ≤ R * ‖x-y‖

theorem VP.Picard.Initial.curvature (I : Initial) {T : ℝ} (ht : 0 < T) (hT : T ≤ I.T₀) :
    Curvature (I.ref ht hT) I.H (I.positiveData ht hT).solution.C := by
  let S := (I.positiveData ht hT).solution
  refine ⟨I.gradient ht hT,S.pos,?_⟩
  intro t hu x y
  have he : (I.ref ht hT).E t = S.E t := funext (S.e_eq hu)
  rw [spatial,spatial,he,(S.de t hu x).fderiv,(S.de t hu y).fderiv]
  exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (S.dj t hu z).hasFDerivWithinAt) (fun z _ => S.bh t hu z) (mem_univ _) (mem_univ _)

namespace Tube
variable {B : NewtonBackground} {H R S t : ℝ} (g : Curvature B H R)
    {x y c d : R3}
include g

lemma tide_relative (hs : 0 < S) (ht : t ∈ Icc 0 B.T) (x y c : R3) :
    ‖tide B S t x c-tide B S t y c‖ ≤ H*‖x-y‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f:=fun z => tide B S t z c) (f':=fun z => tideY B S t z c)
    (fun z _ => (tideY_deriv g.toGradient hs ht z c).hasFDerivWithinAt)
    (fun z _ => tideY_bound g.toGradient ht S z c) (mem_univ y) (mem_univ x)

def tideC (B : NewtonBackground) (S t : ℝ) (y c : R3) : Endo R3 :=
  S⁻¹ • (spatial B t (c+(S/2) • y)-spatial B t (c-(S/2) • y))

lemma tideC_deriv (ht : t ∈ Icc 0 B.T) (S : ℝ) (y c : R3) :
    HasFDerivAt (tide B S t y) (tideC B S t y c) c := by
  have hi := hasFDerivAt_id (𝕜:=ℝ) c
  have h₁ := (g.de t ht (c+(S/2) • y)).comp c (hi.add_const ((S/2) • y))
  have h₂ := (g.de t ht (c-(S/2) • y)).comp c (hi.sub_const ((S/2) • y))
  exact (h₁.sub h₂).const_smul S⁻¹

lemma tideC_bound (hs : 0 < S) (ht : t ∈ Icc 0 B.T) (y c : R3) :
    ‖tideC B S t y c‖ ≤ R*‖y‖ := by
  rw [tideC,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hs).le]
  apply (mul_le_mul_of_nonneg_left (g.lip t ht _ _) (inv_pos.mpr hs).le).trans
  rw [show c+(S/2) • y-(c-(S/2) • y) = S • y by module,norm_smul,
    Real.norm_of_nonneg hs.le,mul_left_comm,inv_mul_cancel_left₀ hs.ne']

lemma tide_centre (hs : 0 < S) (ht : t ∈ Icc 0 B.T) (x c d : R3) :
    ‖tide B S t x c-tide B S t x d‖ ≤ R*‖x‖*‖c-d‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f:=tide B S t x) (f':=tideC B S t x)
    (fun z _ => (tideC_deriv g ht S x z).hasFDerivWithinAt)
    (fun z _ => tideC_bound g hs ht x z) (mem_univ d) (mem_univ c)

lemma field_lip (ht : t ∈ Icc 0 B.T) (x y : R3) : ‖B.E t x-B.E t y‖ ≤ H*‖x-y‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (g.de t ht z).hasFDerivWithinAt) (fun z _ => g.bd t ht z) (mem_univ y) (mem_univ x)

lemma mean_lip (hs : 0 < S) (ht : t ∈ Icc 0 B.T) (x y c d : R3) :
    ‖meanField B S t x c-meanField B S t y d‖ ≤ H*(‖c-d‖+S/2*‖x-y‖) := by
  have h₁ : ‖c+(S/2) • x-(d+(S/2) • y)‖ ≤ ‖c-d‖+S/2*‖x-y‖ := by
    rw [show c+(S/2) • x-(d+(S/2) • y) = c-d+(S/2) • (x-y) by module]
    apply (norm_add_le _ _).trans_eq
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ S/2)]
  have h₂ : ‖c-(S/2) • x-(d-(S/2) • y)‖ ≤ ‖c-d‖+S/2*‖x-y‖ := by
    rw [show c-(S/2) • x-(d-(S/2) • y) = c-d-(S/2) • (x-y) by module]
    apply (norm_sub_le _ _).trans_eq
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ S/2)]
  have h₃ := (field_lip g ht _ _).trans (mul_le_mul_of_nonneg_left h₁ g.nn)
  have h₄ := (field_lip g ht _ _).trans (mul_le_mul_of_nonneg_left h₂ g.nn)
  rw [meanField,meanField,← smul_sub,add_sub_add_comm,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans
  linarith only [h₃,h₄]

end Tube
end
end NewtonI
