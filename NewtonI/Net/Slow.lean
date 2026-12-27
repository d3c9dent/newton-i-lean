import NewtonI.Occupation.Weak

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Occupation.Curve
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2
open scoped Classical
set_option maxRecDepth 3500

variable {A : Cover.Family} {U₀ U t u p d : ℝ} {K : ℕ} {X Y : Curve A U₀ K}

/-- Slow encounter on a component left by the velocity deletions.
Use the same absorption inequality as for fast passages, now at speed U/6. -/
lemma slow_bound (hU : U₀ ≤ U) (ht : t ∈ X.dom Y) (hu : u ∈ X.dom Y)
    (ha : ∀ v ∈ uIcc t u, X.away Y U v)
    (hp : ‖X.y Y t‖ ≤ A.T*U/20) (hv : ‖X.w Y t‖ ≤ U/6) :
    ∀ v ∈ uIcc t u, ‖X.w Y v‖ ≤ U := by
  have sub := uIcc_subset_Icc ht hu
  have hc : ContinuousOn (fun v => ‖X.w Y v-X.w Y t‖) (uIcc t u) :=
    (((X.cw Y).mono sub).sub continuousOn_const).norm
  obtain ⟨m,hm,hmax⟩ := isCompact_uIcc.exists_isMaxOn ⟨t,left_mem_uIcc⟩ hc
  let B := ‖X.w Y m-X.w Y t‖
  have hb : 0 ≤ B := norm_nonneg _
  have hh : ∀ v ∈ uIcc t u, ‖X.w Y v-X.w Y t‖ ≤ B := fun _ hv' => hmax hv'
  have htime : 0 < A.T := A.D.B.hT
  have h := spread ht hu hb hh
  have hv' := X.positive.trans_le hU
  have h₁ := variation hU ht (sub hm) (fun v hx => ha _ (uIcc_subset_uIcc_left hm hx))
    (show 0 ≤ ‖X.y Y t‖+(U/6+B)*A.T by positivity)
    (fun v hx => (h _ (uIcc_subset_uIcc_left hm hx)).trans
      (by linarith only [mul_le_mul_of_nonneg_right hv htime.le]))
  have h₂ := absorb A.field.nn htime.le A.quadratic le_rfl hp (by positivity) hb h₁
  intro v hx
  linarith only [hh v hx,hv,h₂,norm_sub_norm_le (X.w Y v) (X.w Y t),hv']

lemma stay (hU : U₀ ≤ U) (ht : t ∈ X.dom Y) (hu : u ∈ X.dom Y)
    (ha : ∀ v ∈ uIcc t u, X.away Y U v) (hp : ‖X.y Y t‖ ≤ p)
    (hv : ‖X.w Y t‖ ≤ U/6) (hl : 24*p/U < u-t) :
    Icc t (t+p/U) ⊆ X.dom Y ∩ {v | ‖X.y Y v‖ ≤ 2*p} := by
  have h := X.positive.trans_le hU
  have hp' := (norm_nonneg _).trans hp
  have he := (div_lt_iff₀ h).mp hl
  have hh : t ≤ u := by linarith [show 0 ≤ 24*p/U by positivity]
  have hs : p ≤ A.T*U/20 := by
    have hb := X.duration Y ht hu
    rw [abs_of_nonneg (sub_nonneg.mpr hh)] at hb
    linarith only [he,hp',mul_le_mul_of_nonneg_right hb h.le]
  have h₁ := slow_bound hU ht hu ha (hp.trans hs) hv
  have sub := uIcc_subset_Icc ht hu
  intro v hx
  have hv' : v ∈ uIcc t u := by
    rw [uIcc_of_le hh]
    have hf := (div_le_iff₀ h).mpr (show p ≤ (u-t)*U by linarith)
    exact ⟨hx.1,by linarith [hx.2]⟩
  refine ⟨sub hv',?_⟩
  have hd := (convex_uIcc t u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (X.dy Y (sub hz)).mono sub) h₁ left_mem_uIcc hv'
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.1)] at hd
  have hvp : (v-t)*U ≤ p := (le_div_iff₀ h).mp (by linarith [hx.2])
  change ‖X.y Y v‖ ≤ _
  linarith only [norm_sub_norm_le (X.y Y v) (X.y Y t),hd,hvp,hp]

/-- For slow hits a small total impulse rules out persistence. This avoids
having to lower-bound the raw weight at a truncated-prefix minimizer. -/
lemma short_hits (hU : U₀ ≤ U) (hp : 0 < p)
    (ht : t ∈ X.dom Y) (hu : u ∈ X.dom Y)
    (ha : ∀ v ∈ uIcc t u, X.away Y U v)
    (h₁ : ‖X.y Y t‖ ≤ p) (h₂ : ‖X.y Y u‖ ≤ p)
    (hvol : volume (X.dom Y ∩ {v | ‖X.y Y v‖ ≤ 2*p}) ≤ ENNReal.ofReal (p/(2*U)))
    (_htu : t ≤ u) : u-t ≤ 24*p/U := by
  by_cases hv : U/6 ≤ ‖X.w Y t‖
  · exact (le_abs_self _).trans (hits hU ht hu ha h₁ h₂ hv)
  by_contra! hl
  have h := (measure_mono (stay hU ht hu ha h₁ (le_of_not_ge hv) hl)).trans hvol
  have h' := X.positive.trans_le hU
  rw [Real.volume_Icc,add_sub_cancel_left,ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  field_simp at h
  linarith

end
end NewtonI.Occupation.Curve
