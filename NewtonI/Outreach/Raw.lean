import NewtonI.Outreach.Tail

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2
open Pair
namespace Pulse
variable (P : Pulse) {t u w c : ℝ} {B D : Set ℝ} {k : ℕ}

variable {b : ℝ}

lemma out_initial (hb : 0 < b) :
    P.raw.init/P.d*volume.real (P.out b ∩ Icc (-P.d) 0) ≤ P.m/b^2/P.Z := by
  have hp := P.mm
  have hz := P.ZZ
  rcases (P.out b ∩ Icc (-P.d) 0).eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he,measureReal_empty,mul_zero]; positivity
  have hv := measureReal_mono (μ:=volume) (show P.out b ∩ Icc (-P.d) 0 ⊆ Icc (-P.d) 0
    from inter_subset_right) measure_Icc_lt_top.ne
  rw [Real.volume_real_Icc,zero_sub,neg_neg,max_eq_left P.dd.le] at hv
  have h : b < P.r 0*P.Q := by
    have h := hx.1
    change b < P.r (P.clip x)*P.q (P.clip x) at h
    rwa [clip,max_eq_right hx.2.2,min_eq_right P.origin] at h
  apply (mul_le_mul_of_nonneg_left hv (div_nonneg P.raw.nn P.dd.le)).trans
  rw [div_mul_cancel₀ _ P.dd.ne']
  change P.start/P.Z ≤ _
  rw [start,← mul_pow]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hp.le (by positivity)
    (pow_le_pow_left₀ hb.le h.le _)) hz.le

lemma out_i (hb : 0 < b) (hs : P.s ≤ 1) (hm : MeasurableSet B) (hj : B ⊆ P.J)
    (hg : B ⊆ P.out b) : (∫ t in B, P.i t) ≤ P.m/b^2 := by
  have hp := P.mm
  have he : volume.real B ≤ 1 := by
    apply (measureReal_mono hj measure_Icc_lt_top.ne).trans
    rw [J,Real.volume_real_Icc,sub_zero,max_eq_left P.origin]
    exact hs
  have h₁ : (∫ t in B, P.i t) ≤ ∫ _ in B, P.m/b^2 := by
    apply setIntegral_mono_on (P.interval hj P.ci)
      (integrableOn_const ((measure_mono hj).trans_lt measure_Icc_lt_top).ne) hm
    intro t ht
    have hr := (P.out_bound (hj ht) (hg ht)).le.trans
      (mul_le_of_le_one_right (P.rad _ (hj ht)).le (P.scale_upper _ (hj ht)))
    rw [i,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hp.le (by positivity) (pow_le_pow_left₀ hb.le hr _)
  rw [setIntegral_const,smul_eq_mul] at h₁
  exact h₁.trans (mul_le_of_le_one_left (by positivity) he)

theorem out_raw (hc : 0 ≤ c) (hb : 0 < b) (hs : P.s ≤ 1)
    (hd : ∀ j, P.distBound (dyad j) c (P.J ∩ P.shell j)) :
    P.raw.μ.real (P.out b) ≤ (1+P.ℓ⁻¹+128*c*P.L^3)*P.Z⁻¹/(P.N*b^2) := by
  have hm := (P.out_meas b).inter (measurableSet_Ioc (a:=(0:ℝ)) (b:=P.s))
  have hj : P.out b ∩ Ioc 0 P.s ⊆ P.J := inter_subset_right.trans Ioc_subset_Icc_self
  have he := P.out_i hb hs hm hj inter_subset_left
  have hw := P.out_W hc hb hd hm hj inter_subset_left
  rw [P.raw.apply (P.out_meas b) P.dd]
  apply (add_le_add (P.out_initial hb) (le_refl _)).trans
  change _ + (∫ t in P.out b ∩ Ioc 0 P.s, P.rate t/P.Z) ≤ _
  rw [integral_div,rate_eq,integral_add ((P.interval hj P.ci).const_mul _) (P.interval hj P.cW),
    integral_const_mul P.ℓ⁻¹]
  apply (add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left he (inv_pos.mpr P.length).le) hw) P.ZZ.le)).trans_eq
  simp only [m,div_eq_mul_inv,mul_inv_rev]
  ring
where
  rate_eq : P.rate = fun t => P.ℓ⁻¹*P.i t + P.W t := rfl

lemma tracking_dist {β Y : ℝ} (h : Tracked P β Y) (hc : Y*β^20 ≤ c) (j : ℕ) :
    P.distBound (dyad j) (2*c) (P.J ∩ P.shell j) := by
  have hp : 0 < c := lt_of_lt_of_le
    (mul_pos (zero_lt_one.trans_le h.bound) (pow_pos (zero_lt_one.trans_le h.one) _)) hc
  intro d hd
  let E := P.J ∩ P.shell j ∩ {t | P.r t ≤ d}
  rcases E.eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [show P.J ∩ P.shell j ∩ {t | P.r t ≤ d} = ∅ from he,measure_empty]
    exact bot_le
  have he := (((P.scale_in_shell hx.1.1).mp hx.1.2).1.le.trans
    (h.speed _ hx.1.1)).trans ((h.low hx.1.1 hc).trans (mul_le_mul_of_nonneg_left hx.2 hp.le))
  apply (measure_mono (show E ⊆ P.J from inter_subset_left.trans inter_subset_left)).trans
  rw [J,Real.volume_Icc,sub_zero]
  apply ENNReal.ofReal_le_ofReal
  apply h.short.trans
  rw [le_div_iff₀ (dyad_pos j)]
  linarith only [he]

end Pulse

end
end NewtonI.Weights
