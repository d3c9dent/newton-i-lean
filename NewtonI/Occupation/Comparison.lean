import NewtonI.Occupation.Relative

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

lemma speed_stability (hU : U₀ ≤ U) (ht : t ∈ X.dom Y) (hu : u ∈ X.dom Y)
    (ha : ∀ v ∈ uIcc t u, X.away Y U v)
    (hp : ‖X.y Y t‖ ≤ A.T*U/20) (hv : U/6 ≤ ‖X.w Y t‖) :
    ∀ v ∈ uIcc t u, ‖X.w Y v-X.w Y t‖ ≤ ‖X.w Y t‖/2 := by
  have sub := uIcc_subset_Icc ht hu
  have hc : ContinuousOn (fun v => ‖X.w Y v-X.w Y t‖) (uIcc t u) :=
    (((X.cw Y).mono sub).sub continuousOn_const).norm
  obtain ⟨m,hm,hmax⟩ := isCompact_uIcc.exists_isMaxOn ⟨t,left_mem_uIcc⟩ hc
  let B := ‖X.w Y m-X.w Y t‖
  have hb : 0 ≤ B := norm_nonneg _
  have hh : ∀ v ∈ uIcc t u, ‖X.w Y v-X.w Y t‖ ≤ B := fun _ hv' => hmax hv'
  have htime : 0 < A.T := A.D.B.hT
  have h := spread ht hu hb hh
  have h₁ := variation hU ht (sub hm) (fun v hx => ha _ (uIcc_subset_uIcc_left hm hx))
    (show 0 ≤ ‖X.y Y t‖ + (‖X.w Y t‖+B)*A.T by positivity)
    (fun v hx => h _ (uIcc_subset_uIcc_left hm hx))
  exact fun _ hx => (hh _ hx).trans
    (absorb A.field.nn htime.le A.quadratic hv hp (norm_nonneg _) hb h₁)

lemma travel (ht : t ∈ X.dom Y) (hu : u ∈ X.dom Y)
    (h : ∀ v ∈ uIcc t u, ‖X.w Y v-X.w Y t‖ ≤ ‖X.w Y t‖/2) :
    |u-t| * ‖X.w Y t‖/2 ≤ ‖X.y Y u-X.y Y t‖ := by
  let z (v : ℝ) := X.y Y v - (v-t) • X.w Y t
  have sub := uIcc_subset_Icc ht hu
  have hd (v) (hv : v ∈ uIcc t u) :
      HasDerivWithinAt z (X.w Y v-X.w Y t) (uIcc t u) v := by
    have hh := (((hasDerivAt_id' v).sub_const t).smul_const (X.w Y t)).hasDerivWithinAt
      (s:=uIcc t u)
    rw [one_smul] at hh
    exact ((X.dy Y (sub hv)).mono sub).sub hh
  have hz := (convex_uIcc t u).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd h left_mem_uIcc right_mem_uIcc
  have he : z u-z t = (X.y Y u-X.y Y t)-(u-t) • X.w Y t := by
    unfold z; rw [sub_self,zero_smul,sub_zero]; abel
  rw [he,norm_sub_rev,Real.norm_eq_abs] at hz
  have h₀ := (norm_sub_norm_le ((u-t) • X.w Y t) (X.y Y u-X.y Y t)).trans hz
  rw [norm_smul,Real.norm_eq_abs] at h₀
  linarith only [h₀]

/-- We split at TU/20, so H T p can always be absorbed by H T².
The large-radius case only uses the duration of the observation window. -/
theorem hits (hU : U₀ ≤ U) (ht : t ∈ X.dom Y) (hu : u ∈ X.dom Y)
    (ha : ∀ v ∈ uIcc t u, X.away Y U v) (h₁ : ‖X.y Y t‖ ≤ p)
    (h₂ : ‖X.y Y u‖ ≤ p) (hv : U/6 ≤ ‖X.w Y t‖) :
    |u-t| ≤ 24*p/U := by
  have hp := X.positive.trans_le hU
  rw [le_div_iff₀ hp]
  by_cases h : p ≤ A.T*U/20
  · have he := travel ht hu (speed_stability hU ht hu ha (h₁.trans h) hv)
    linarith only [he,h₁,h₂,norm_sub_le (X.y Y u) (X.y Y t),
      mul_le_mul_of_nonneg_left hv (abs_nonneg (u-t))]
  · linarith only [mul_le_mul_of_nonneg_right (X.duration Y ht hu) hp.le,
      h,(norm_nonneg _).trans h₁]

end Curve

end
end NewtonI.Occupation
