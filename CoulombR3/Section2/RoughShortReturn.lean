import CoulombR3.Section2.RoughShortFlow

open Set MeasureTheory
open scoped Interval

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- The position difference can change by at most the elapsed time
times the uniform phase Lipschitz constant and initial phase gap. -/
theorem RoughSpatialField.short_position_difference_change (B : RoughSpatialField)
    {a b m t : ℝ} (hm : m ∈ Icc a b) (ht : t ∈ Icc a b)
    {g : ℝ → R3} (hg : IntegrableOn g (Icc a b)) (q q' : PhasePoint) :
    let F := (B.flow hm hg).atPhase
    let G := Real.exp (max 1 B.lip * (b - a))
    ‖((F q t).1 - (F q' t).1) - (q.1 - q'.1)‖ ≤ (G * ‖q - q'‖) * |t - m| := by
  intro F G
  let P (r : ℝ) := F q r - F q' r
  let A (r : ℝ) := B.value r (F q r).1 - B.value r (F q' r).1
  obtain ⟨hc,hi,he⟩ := B.short_difference hm hg q q'
  have hsub := uIcc_subset_Icc hm ht
  have hc' : ContinuousOn P (uIcc m t) := hc.mono hsub
  have hi' : IntegrableOn (fun r => ((P r).2,A r)) (uIcc m t) :=
    (continuous_snd.comp_continuousOn hc').integrableOn_uIcc.prodMk (hi.mono_set hsub)
  have hEq : P t - P m = ∫ r in m..t, ((P r).2,A r) := he m hm t ht
  let fst := ContinuousLinearMap.fst ℝ R3 R3
  have h := congrArg fst hEq
  rw [← fst.intervalIntegral_comp_comm hi'.intervalIntegrable] at h
  have hinit : P m = q - q' := by simp [P,F,(B.flow hm hg).initial hm]
  change ‖(P t).1 - (q-q').1‖ ≤ _
  change (P t).1 - (P m).1 = ∫ r in m..t, (P r).2 at h
  rw [hinit] at h
  rw [h]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  have hr' := hsub (uIoc_subset_uIcc hr)
  have hh := (B.flow_uniform_lip hm hr' hg).dist_le_mul q q'
  have hh' : ‖P r‖ ≤ G * ‖q - q'‖ := by
    rw [dist_eq_norm,dist_eq_norm] at hh
    exact hh
  have hsnd : ‖(P r).2‖ ≤ ‖P r‖ := by
    rw [Prod.norm_def]
    exact le_max_right _ _
  exact hsnd.trans hh'

/-- A short final return after a fixed translation preserves a
uniform fraction of the position expansion accumulated before it. -/
theorem RoughSpatialField.short_last_return (B : RoughSpatialField)
    {a b s m t J d : ℝ}
    (hm : m ∈ Icc a b) (ht : t ∈ Icc a b)
    {g : ℝ → R3} (hg : IntegrableOn g (Icc a b)) (q q' : PhasePoint)
    (hd : 0 ≤ d)
    (hp : (14 / 15 : ℝ) * |m-s| * d ≤ ‖q.1 - q'.1‖)
    (hphase : ‖q - q'‖ ≤ J * d)
    (hnear : |t-m| ≤ |m-s| / 2)
    (herr : (Real.exp (max 1 B.lip * (b - a)) * J) * |t-m| ≤ |m-s| / 4) :
    let F := (B.flow hm hg).atPhase
    (1 / 3 : ℝ) * |t-s| * d ≤ ‖(F q t).1 - (F q' t).1‖ := by
  intro F
  let G := Real.exp (max 1 B.lip * (b - a))
  let x := (F q t).1 - (F q' t).1
  let y := q.1 - q'.1
  have h := B.short_position_difference_change hm ht hg q q'
  change ‖x-y‖ ≤ (G * ‖q-q'‖) * |t-m| at h
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hphase (show 0 ≤ G from Real.exp_nonneg _)) (abs_nonneg (t-m))
  have h₂ := mul_le_mul_of_nonneg_right herr hd
  have h₃ := norm_sub_le x (x-y)
  rw [sub_sub_cancel] at h₃
  have he : |t-s| ≤ |t-m| + |m-s| := by
    rw [show t-s = (t-m)+(m-s) by ring]
    exact abs_add_le _ _
  have h₄ := mul_le_mul_of_nonneg_right (he.trans (add_le_add_left hnear _)) hd
  change (1 / 3 : ℝ) * |t-s| * d ≤ ‖x‖
  change (G * J) * |t-m| * d ≤ _ at h₂
  change (14 / 15 : ℝ) * |m-s| * d ≤ ‖y‖ at hp
  nlinarith only [h,h₁,h₂,h₃,h₄,hp, mul_nonneg (abs_nonneg (m-s)) hd]

/-- After one translation the two actual legs still expand position
differences. This includes a short final return in either time direction. -/
theorem RoughShortField.pin_then_return {B : RoughSpatialField} {Tbar T : ℝ}
    (H : RoughShortField B Tbar T) {s m t : ℝ}
    (hs : s ∈ Icc (-Tbar) T) (hm : m ∈ Icc (-Tbar) T) (ht : t ∈ Icc (-Tbar) T)
    {g₁ g₂ : ℝ → R3} (hg₁ : IntegrableOn g₁ (Icc (-Tbar) T))
    (hg₂ : IntegrableOn g₂ (Icc (-Tbar) T)) (shift : PhasePoint) (x u v : R3)
    (hroute : m ∈ uIcc s t ∨
      (|t-m| ≤ |m-s| / 2 ∧
        (Real.exp (max 1 B.lip * (T - (-Tbar)))) ^ 2 * |t-m| ≤ |m-s| / 4)) :
    let F := (B.flow hs hg₁).atPhase
    let G := (B.flow hm hg₂).atPhase
    (1 / 3 : ℝ) * |t-s| * ‖u-v‖ ≤
      ‖(G (F (x,u) m + shift) t).1 - (G (F (x,v) m + shift) t).1‖ := by
  intro F G
  rcases hroute with hmono | ⟨hnear,herr⟩
  · refine le_trans ?_ (H.monotone_pin hs hm ht hmono hg₁ hg₂ shift x u v)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
      (norm_nonneg _)
  · let P := F (x,u) m + shift
    let Q := F (x,v) m + shift
    have hp : (14 / 15 : ℝ) * |m-s| * ‖u-v‖ ≤ ‖P.1-Q.1‖ := by
      have h := H.single_leg hs hm hg₁ x u v
      change _ ≤ ‖(F (x,u) m).1 + shift.1 - ((F (x,v) m).1 + shift.1)‖
      rwa [add_sub_add_right_eq_sub]
    have hq : ‖P-Q‖ ≤ Real.exp (max 1 B.lip * (T - (-Tbar))) * ‖u-v‖ := by
      have h := (B.flow_uniform_lip hs hm hg₁).dist_le_mul (x,u) (x,v)
      rw [dist_eq_norm,dist_eq_norm] at h
      have h₀ : ‖((x,u) : PhasePoint)-(x,v)‖ = ‖u-v‖ := by
        change ‖((x-x,u-v) : PhasePoint)‖ = _
        simp [Prod.norm_def]
      rw [h₀] at h
      change ‖F (x,u) m + shift - (F (x,v) m + shift)‖ ≤ _
      rwa [add_sub_add_right_eq_sub]
    exact B.short_last_return hm ht hg₂ P Q (norm_nonneg _) hp hq hnear
      (by simpa only [pow_two] using herr)

/-- Separated successive pin times turn the short witness window into
the final-return condition at sufficiently small scales. -/
theorem rough_short_return_at_scale {a m t δ G : ℝ}
    (hδ : 0 < δ) (hδ₂ : δ ^ 2 ≤ 1/2) (hsmall : G ^ 2 * δ ^ 2 ≤ 1/4)
    (hsep : δ ≤ |m-a|) (hnear : |t-m| ≤ δ ^ 3) :
    |t-m| ≤ |m-a|/2 ∧ G ^ 2 * |t-m| ≤ |m-a|/4 := by
  have hd : δ^3 = δ^2 * δ := by ring
  rw [hd] at hnear
  constructor
  · have h := mul_le_mul_of_nonneg_right hδ₂ hδ.le
    linarith
  · have h := mul_le_mul_of_nonneg_left hnear (sq_nonneg G)
    have hh := mul_le_mul_of_nonneg_right hsmall hδ.le
    linarith only [h,hh,hsep]

end CoulombR3.Section2
