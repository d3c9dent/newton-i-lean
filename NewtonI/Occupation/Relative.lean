import NewtonI.Occupation.Curve

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Occupation
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2
open scoped Classical
set_option maxRecDepth 3500

namespace Curve
variable {A : Cover.Family} {U₀ U t u p : ℝ} {K : ℕ} {X Y : Curve A U₀ K}

lemma variation (hU : U₀ ≤ U) (ht : t ∈ X.dom Y) (hu : u ∈ X.dom Y)
    (ha : ∀ v ∈ uIcc t u, X.away Y U v) {L : ℝ}
    (hl : 0 ≤ L) (hb : ∀ v ∈ uIcc t u, ‖X.y Y v‖ ≤ L) :
    ‖X.w Y u-X.w Y t‖ ≤ U/1000+A.H*L*A.T := by
  have hx : ‖X.dev u-X.dev t‖ ≤ U/2000 :=
    X.osc U hU _ (X.left Y ht) _ (X.left Y hu)
      fun r hr v hv => ha v hv r (Finset.mem_union_left _ hr)
  have hy : ‖Y.dev u-Y.dev t‖ ≤ U/2000 :=
    Y.osc U hU _ (X.right Y ht) _ (X.right Y hu)
      fun r hr v hv => ha v hv r (Finset.mem_union_right _ hr)
  have he : X.w Y u-X.w Y t = (X.dev u-X.dev t) - (Y.dev u-Y.dev t) +
      (∫ v in t..u, X.E v-Y.E v) := by
    rw [intervalIntegral.integral_sub (X.int (X.left Y ht) (X.left Y hu))
      (Y.int (X.right Y ht) (X.right Y hu))]
    have hg : X.w Y u-X.w Y t = (X.v u-X.v t) - (Y.v u-Y.v t) := by unfold w; abel
    rw [hg,X.difference (X.left Y ht) (X.left Y hu),Y.difference (X.right Y ht) (X.right Y hu)]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_sub_le _ _).trans (by linarith only [hx,hy])) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (X.duration Y ht hu) (mul_nonneg A.field.nn hl))
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro v hv
  have ht' := X.full (X.left Y (uIcc_subset_Icc ht hu (uIoc_subset_uIcc hv)))
  exact (Tube.field_lip A.field ht' _ _).trans
    (mul_le_mul_of_nonneg_left (hb v (uIoc_subset_uIcc hv)) A.field.nn)

lemma spread (ht : t ∈ X.dom Y) (hu : u ∈ X.dom Y) {B : ℝ} (hn : 0 ≤ B)
    (hb : ∀ v ∈ uIcc t u, ‖X.w Y v-X.w Y t‖ ≤ B) :
    ∀ v ∈ uIcc t u, ‖X.y Y v‖ ≤ ‖X.y Y t‖ + (‖X.w Y t‖+B)*A.T := by
  have sub := uIcc_subset_Icc ht hu
  have h (v) (hv : v ∈ uIcc t u) : ‖X.w Y v‖ ≤ ‖X.w Y t‖+B := by
    linarith only [norm_sub_norm_le (X.w Y v) (X.w Y t),hb v hv]
  intro v hv
  have hd := (convex_uIcc t u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (dy (X:=X) (Y:=Y) (sub hz)).mono sub) h left_mem_uIcc hv
  rw [Real.norm_eq_abs] at hd
  have h₁ := hd.trans (mul_le_mul_of_nonneg_left (X.duration Y ht (sub hv)) (by positivity))
  linarith only [norm_sub_norm_le (X.y Y v) (X.y Y t),h₁]

lemma absorb {v B H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T) (hq : H*T^2 ≤ 1/64)
    (hv : U/6 ≤ v) (hp : p ≤ T*U/20) (hv' : 0 ≤ v) (hb : 0 ≤ B)
    (h : B ≤ U/1000+H*(p+(v+B)*T)*T) : B ≤ v/2 := by
  have h₁ : p ≤ T*v := by linarith [mul_le_mul_of_nonneg_left hv hT,mul_nonneg hT hv']
  linarith only [h,hv,hb,hv',mul_le_mul_of_nonneg_left h₁ (mul_nonneg hH hT),
    mul_le_mul_of_nonneg_right hq (add_nonneg (show 0 ≤ 2*v by positivity) hb)]

end Curve

end
end NewtonI.Occupation
