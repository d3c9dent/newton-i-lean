import CoulombR3.Section2.RoughMain
import CoulombR3.Section1.FirstMoment

/-! Comparison of a hard-pin leg with the smooth background flow. -/

open Set MeasureTheory

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- Once the force primitive has been absorbed in the velocity, its time
integral in the position equation is the only additional error on one leg. -/
theorem roughHard_leg_stability_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X X' V V' g : ℝ → E} {F : ℝ → E → E} {a b L A : ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hx : ContinuousOn X (Icc a b)) (hx' : ContinuousOn X' (Icc a b))
    (hv : ContinuousOn V (Icc a b)) (hv' : ContinuousOn V' (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hf : IntervalIntegrable (fun t => F t (X t) - F t (X' t)) volume a b)
    (hLip : ∀ t ∈ Icc a b, ‖F t (X t) - F t (X' t)‖ ≤ L * ‖X t - X' t‖)
    (hX : ∀ t ∈ Icc a b, (X t - X' t) - (X a - X' a) =
      ∫ u in a..t, (V u - V' u) + g u)
    (hV : ∀ t ∈ Icc a b, (V t - V' t) - (V a - V' a) =
      ∫ u in a..t, F u (X u) - F u (X' u))
    (hbudget : ∀ t ∈ Icc a b, ‖X a - X' a‖ + ‖V a - V' a‖ +
      (∫ u in a..t, ‖g u‖) ≤ A) :
    ∀ t ∈ Icc a b, ‖X t - X' t‖ + ‖V t - V' t‖ ≤
      A * Real.exp ((b - a) * (1 + L)) := by
  let φ (t : ℝ) := ‖X t - X' t‖ + ‖V t - V' t‖
  have hφ : ContinuousOn φ (Icc a b) := (hx.sub hx').norm.add (hv.sub hv').norm
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hφ).bddAbove
  have hB : ∃ M' : ℝ, 0 ≤ M' ∧ ∀ t ∈ Icc a b, φ t ≤ M' :=
    ⟨max 0 M, le_max_left .., fun t ht => (hM ⟨t, ht, rfl⟩).trans (le_max_right ..)⟩
  have hw : Continuous (fun _ : ℝ => 1 + L) := continuous_const
  have hgron := integral_gronwall hab hA (w := fun _ => 1 + L) (φ := φ)
    (hw.intervalIntegrable a b) (fun _ _ => by positivity) hB
    ((hw.continuousOn.mul hφ).intervalIntegrable_of_Icc hab)
  intro t ht
  refine (hgron ?_ t ht).trans ?_
  · intro s hs
    have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hs.2
    have hi {f : ℝ → ℝ} (h : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a s :=
      (h.mono hsub).intervalIntegrable_of_Icc hs.1
    have hX' : X s - X' s = (X a - X' a) + ∫ u in a..s, (V u - V' u) + g u := by
      rw [← hX s hs]
      abel
    have hV' : V s - V' s = (V a - V' a) + ∫ u in a..s, F u (X u) - F u (X' u) := by
      rw [← hV s hs]
      abel
    have hiV : IntervalIntegrable (fun u => ‖V u - V' u‖) volume a s := hi (hv.sub hv').norm
    have hiX : IntervalIntegrable (fun u => L * ‖X u - X' u‖) volume a s :=
      hi (continuousOn_const.mul (hx.sub hx').norm)
    have hbX : ‖X s - X' s‖ ≤ ‖X a - X' a‖ +
        ((∫ u in a..s, ‖V u - V' u‖) + ∫ u in a..s, ‖g u‖) := by
      rw [hX']
      refine (norm_add_le ..).trans (add_le_add_right ?_ _)
      refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
      rw [← intervalIntegral.integral_add (hiV) (hi hg.norm)]
      exact intervalIntegral.integral_mono_on hs.1
        (hi ((hv.sub hv').add hg).norm) (hi ((hv.sub hv').norm.add hg.norm))
        (fun u _ => norm_add_le ..)
    have hbV : ‖V s - V' s‖ ≤ ‖V a - V' a‖ + ∫ u in a..s, L * ‖X u - X' u‖ := by
      rw [hV']
      refine (norm_add_le ..).trans (add_le_add_right ?_ _)
      exact (intervalIntegral.norm_integral_le_integral_norm hs.1).trans
        (intervalIntegral.integral_mono_on hs.1 (hf.norm.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hab]; exact hsub))
          (hiX) (fun u hu => hLip u (hsub hu)))
    have hint : (∫ u in a..s, ‖V u - V' u‖) + (∫ u in a..s, L * ‖X u - X' u‖) ≤
        ∫ u in a..s, (1 + L) * φ u := by
      rw [← intervalIntegral.integral_add hiV hiX]
      apply intervalIntegral.integral_mono_on hs.1
        (hi ((hv.sub hv').norm.add (continuousOn_const.mul (hx.sub hx').norm)))
        (hi (hw.continuousOn.mul hφ))
      intro u _
      dsimp [φ]
      nlinarith only [norm_nonneg (X u - X' u), mul_nonneg hL (norm_nonneg (V u - V' u))]
    dsimp [φ]
    linarith only [hbX, hbV, hint, hbudget s hs]
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) (by positivity))) hA

/-- Once the force primitive has been absorbed in the velocity, its time
integral in the position equation is the only additional error on one leg. -/
theorem roughHard_leg_stability {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X X' V V' g : ℝ → E} {F : ℝ → E → E} {a b L A : ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hx : ContinuousOn X (Icc a b)) (hx' : ContinuousOn X' (Icc a b))
    (hv : ContinuousOn V (Icc a b)) (hv' : ContinuousOn V' (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hf : ContinuousOn (fun t => F t (X t) - F t (X' t)) (Icc a b))
    (hLip : ∀ t ∈ Icc a b, ‖F t (X t) - F t (X' t)‖ ≤ L * ‖X t - X' t‖)
    (hX : ∀ t ∈ Icc a b, (X t - X' t) - (X a - X' a) =
      ∫ u in a..t, (V u - V' u) + g u)
    (hV : ∀ t ∈ Icc a b, (V t - V' t) - (V a - V' a) =
      ∫ u in a..t, F u (X u) - F u (X' u))
    (hbudget : ∀ t ∈ Icc a b, ‖X a - X' a‖ + ‖V a - V' a‖ +
      (∫ u in a..t, ‖g u‖) ≤ A) :
    ∀ t ∈ Icc a b, ‖X t - X' t‖ + ‖V t - V' t‖ ≤
      A * Real.exp ((b - a) * (1 + L)) :=
  roughHard_leg_stability_integrable hab hL hA hx hx' hv hv' hg
    (hf.intervalIntegrable_of_Icc hab) hLip hX hV hbudget

/-- The two pointwise bounds on the correction yield a single integral
budget of order the half-width of the core. -/
theorem roughHard_core_budget {f : ℝ → ℝ} {a b τ H K : ℝ}
    (hab : a ≤ b) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hf : ContinuousOn f (Icc a b))
    (hout : ∀ t ∈ Icc a b, H < |t - τ| → f t ≤ K * H)
    (hin : ∀ t ∈ Icc a b, |t - τ| ≤ H → f t ≤ K) :
    ∀ t ∈ Icc a b, (∫ u in a..t, f u) ≤ K * H * (b - a + 2) := by
  intro t ht
  let S := Icc (τ - H) (τ + H)
  let bump : ℝ → ℝ := S.indicator (fun _ => K)
  have hS : MeasurableSet S := measurableSet_Icc
  have hc : IntegrableOn (fun _ : ℝ => K) S volume :=
    integrableOn_const (measure_Icc_lt_top.ne)
  have hib : Integrable bump := (integrable_indicator_iff hS).2 hc
  have hi : IntervalIntegrable f volume a t := (hf.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hbound : (∫ u in a..t, f u) ≤ ∫ u in a..t, K * H + bump u := by
    apply intervalIntegral.integral_mono_on ht.1 hi
      (intervalIntegrable_const.add hib.intervalIntegrable)
    intro u hu
    have hu' := Icc_subset_Icc le_rfl ht.2 hu
    by_cases h : |u - τ| ≤ H
    · have hm : u ∈ S := by
        obtain ⟨hl, hr⟩ := abs_le.mp h
        exact ⟨by linarith, by linarith⟩
      exact (hin u hu' h).trans (by dsimp [bump]; rw [indicator_of_mem hm]; linarith [mul_nonneg hK hH])
    · have hm : u ∉ S := by
        intro hm
        exact h (abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩)
      simpa [bump, indicator_of_notMem hm] using hout u hu' (lt_of_not_ge h)
  rw [intervalIntegral.integral_add intervalIntegrable_const hib.intervalIntegrable,
    intervalIntegral.integral_const, smul_eq_mul] at hbound
  have hbump : (∫ u in a..t, bump u) ≤ 2 * H * K := by
    rw [intervalIntegral.integral_of_le ht.1]
    calc
      _ ≤ ∫ u, bump u := setIntegral_le_integral hib (ae_of_all _ (fun u => indicator_nonneg (fun _ _ => hK) _))
      _ = _ := by rw [show bump = S.indicator (fun _ => K) from rfl,
            integral_indicator hS, setIntegral_const, measureReal_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (show 0 ≤ τ + H - (τ - H) by linarith), smul_eq_mul]
                  ring
  have hm := mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) (mul_nonneg hK hH)
  nlinarith only [hbound, hbump, hm]

end CoulombR3.Section2
