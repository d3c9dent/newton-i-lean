import CoulombR3.Section2.PicardUnique
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

open Box
variable {T : ℝ}

theorem reverse_bound {A : ℝ} (ht : 0 ≤ T) (ha : 0 ≤ A) {w b : ℝ → ℝ}
    (hi : IntervalIntegrable w volume 0 T) (hn : ∀ t ∈ Icc 0 T, 0 ≤ w t)
    (hc : ContinuousOn b (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, b t ≤ A + ∫ s in t..T, w s*b s) :
    b 0 ≤ A * Real.exp (∫ s in (0:ℝ)..T, w s) := by
  let r := fun t => T-t
  have hr : MapsTo r (Icc 0 T) (Icc 0 T) :=
    fun t h => ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  have hc' : ContinuousOn (b ∘ r) (Icc 0 T) := hc.comp
    (continuous_const.sub continuous_id).continuousOn hr
  have hi' : IntervalIntegrable (w ∘ r) volume 0 T := by
    simpa [r,comp_def] using hi.symm.comp_sub_left T
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hc'
  have hg := integral_gronwall ht ha hi' (fun t h => hn _ (hr h))
    (φ := b ∘ r) ⟨max M 0,le_max_right ..,fun t h => (le_abs_self _).trans
      ((hm t h).trans (le_max_left ..))⟩
    (hi'.mul_continuousOn (by rw [uIcc_of_le ht]; exact hc')) ?_ T ⟨ht,le_rfl⟩
  · simpa only [r,comp_apply,sub_self,intervalIntegral.integral_comp_sub_left,sub_zero] using hg
  · intro t h
    change b (T-t) ≤ A + ∫ u in (0:ℝ)..t, (fun v => w v*b v) (T-u)
    rw [intervalIntegral.integral_comp_sub_left (fun v => w v*b v),sub_zero]
    exact he _ (hr h)

variable (P : ClassicalDensity T)
theorem weighted_lip (t : ℝ) (ht : t ∈ Icc 0 T) (z w : PhasePoint) :
    ‖vector P.f t z - vector P.f t w‖ ≤ (1+P.D₀ t)*‖z-w‖ := by
  have hn := (norm_nonneg _).trans (P.bd t ht 0)
  have h : ‖selfField P.f t z.1-selfField P.f t w.1‖ ≤ P.D₀ t * ‖z.1-w.1‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (P.de t ht x).hasFDerivWithinAt) (fun x _ => P.bd t ht x)
      convex_univ (mem_univ _) (mem_univ _)
  exact max_le ((show ‖z.2-w.2‖ ≤ ‖z-w‖ from le_max_right ..).trans
    (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right hn)))
    (h.trans (mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_max_left ..) (norm_nonneg _) (by positivity)))

theorem gradient_control (ht : 0 ≤ T) {C : ℝ} (hc : 0 ≤ C)
    (hinit : ∀ z w, ‖P.f 0 z-P.f 0 w‖ ≤ C * ‖z-w‖) (z w : PhasePoint) :
    ‖P.f T z-P.f T w‖ ≤ (C * Real.exp (T + ∫ t in (0:ℝ)..T, P.D₀ t))*‖z-w‖ := by
  have H : Mild (P.f 0) P.c₀ P.cf T P.f := by
    simpa only [show shift P 0 = P.f by funext t; simp [shift] ] using shifted P (s := 0) (d := T) le_rfl (by simp) le_rfl le_rfl
  have he : T ∈ Icc 0 T := ⟨ht,le_rfl⟩
  let U := H.toBox.flow he
  let x := U.atPhase z
  let y := U.atPhase w
  have hx : ContinuousOn x (Icc 0 T) := U.continuousOn z
  have hy : ContinuousOn y (Icc 0 T) := U.continuousOn w
  have hi : IntervalIntegrable P.D₀ volume 0 T := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact ((sup_integrable ht P.cj P.bj).congr_fun
      (fun t h => (P.d_eq t h).symm) measurableSet_Icc)
  have hw : IntervalIntegrable (fun t => 1 + P.D₀ t) volume 0 T :=
    intervalIntegrable_const.add hi
  have hxy := (hx.sub hy).norm
  have hh := reverse_bound ht (norm_nonneg (z-w)) hw
    (fun t h => add_nonneg zero_le_one ((norm_nonneg _).trans (P.bd t h 0))) hxy ?_
  · rw [H.fixed T he z,H.fixed T he w,update,update,H.toBox.back_eq he,H.toBox.back_eq he]
    rw [intervalIntegral.integral_add intervalIntegrable_const hi,intervalIntegral.integral_const,
      sub_zero,smul_eq_mul,mul_one] at hh
    exact (hinit (x 0) (y 0)).trans ((mul_le_mul_of_nonneg_left hh hc).trans_eq (by ring))
  · intro t h
    have sub := uIcc_subset_Icc he h
    have ix := ((H.toBox.vi x hx).mono_set sub).intervalIntegrable (a := T) (b := t)
    have iy := ((H.toBox.vi y hy).mono_set sub).intervalIntegrable (a := T) (b := t)
    change ‖U.atPhase z t-U.atPhase w t‖ ≤ _
    rw [U.equation z t h,U.equation w t h,add_sub_add_comm,← intervalIntegral.integral_sub ix iy]
    refine (norm_add_le ..).trans (add_le_add_right ?_ _)
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    rw [uIoc_of_ge h.2,intervalIntegral.integral_of_le h.2]
    have im := hw.mul_continuousOn (by rw [uIcc_of_le ht]; exact hxy)
    refine setIntegral_mono_on (by simpa [uIoc_of_ge h.2] using (ix.sub iy).norm.def')
      (im.def'.mono_set (by rw [uIoc_of_le ht]; exact Ioc_subset_Ioc_left h.1))
      measurableSet_Ioc (fun r hr => weighted_lip P r ⟨h.1.trans hr.1.le,hr.2⟩ _ _)
end Picard
end
end CoulombR3.Section2.Background
