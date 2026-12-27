import CoulombR3.Section2.PulseGeometry

/-! Integrating the radial profile on the time prefix and in its tails. -/

open Set MeasureTheory
open scoped Interval

namespace CoulombR3.Section2

private theorem pulse_affine_cubic_integral {a b p Q τ : ℝ} (hab : a ≤ b) (hQ : Q ≠ 0)
    (hp : ∀ t ∈ Icc a b, 0 < p + Q * (t - τ)) :
    (∫ t in a..b, ((p + Q * (t - τ)) ^ 3)⁻¹) =
      (((p + Q * (a - τ)) ^ 2)⁻¹ - ((p + Q * (b - τ)) ^ 2)⁻¹) / (2 * Q) := by
  let g (t : ℝ) := p + Q * (t - τ)
  have hg (t : ℝ) : HasDerivAt g Q t := by
    have h := ((hasDerivAt_id t).sub_const τ).const_mul Q |>.const_add p
    simpa only [mul_one, id_eq] using h
  have hc : Continuous g := continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have hpos (t : ℝ) (ht : t ∈ uIcc a b) : 0 < g t := hp t (by rwa [uIcc_of_le hab] at ht)
  have hf : IntervalIntegrable (fun t => ((g t) ^ 3)⁻¹) volume a b :=
    ((hc.continuousOn.pow 3).inv₀ (fun t ht => pow_ne_zero _ (hpos t ht).ne')).intervalIntegrable
  have hd (t) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun t => -((g t) ^ 2)⁻¹ / (2 * Q)) (((g t) ^ 3)⁻¹) t := by
    have hz := (hasDerivAt_zpow (-2 : ℤ) (g t) (Or.inl (hpos t ht).ne')).comp t (hg t)
    have h := (hz.neg).div_const (2 * Q)
    convert h using 1
    · ext u
      simp
    · norm_num [zpow_neg, zpow_ofNat]
      field_simp [hQ]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hf]
  dsimp [g]
  ring

/-- The integral over the right tail of the comparison profile, with the
cut represented directly in time units. -/
theorem pulse_profile_right_tail {p Q τ a b : ℝ}
    (hp : 0 < p) (hQ : 0 < Q) (ha : τ ≤ a) (hab : a ≤ b) :
    (∫ t in Icc a b, ((p + Q * |t - τ|) ^ 3)⁻¹) ≤
      (2 * Q * (p + Q * (a - τ)) ^ 2)⁻¹ := by
  have hpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < p + Q * (t - τ) := by
    have := ha.trans ht.1
    positivity
  have heq :
      (∫ t in Icc a b, ((p + Q * |t - τ|) ^ 3)⁻¹) =
        ∫ t in a..b, ((p + Q * (t - τ)) ^ 3)⁻¹ := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp only [abs_of_nonneg (sub_nonneg.mpr (ha.trans ht.1))]
  rw [heq, pulse_affine_cubic_integral hab hQ.ne' hpos]
  have h0 : 0 ≤ ((p + Q * (b - τ)) ^ 2)⁻¹ := by positivity
  calc
    _ ≤ ((p + Q * (a - τ)) ^ 2)⁻¹ / (2 * Q) :=
      div_le_div_of_nonneg_right (sub_le_self _ h0) (by positivity)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv]; ring

/-- The reflected left tail has the same profile bound. -/
theorem pulse_profile_left_tail {p Q τ a b : ℝ}
    (hp : 0 < p) (hQ : 0 < Q) (hb : b ≤ τ) (hab : a ≤ b) :
    (∫ t in Icc a b, ((p + Q * |t - τ|) ^ 3)⁻¹) ≤
      (2 * Q * (p + Q * (τ - b)) ^ 2)⁻¹ := by
  have hpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < p + (-Q) * (t - τ) := by
    have h : 0 ≤ τ - t := sub_nonneg.mpr (ht.2.trans hb)
    linarith [mul_nonneg hQ.le h]
  have heq :
      (∫ t in Icc a b, ((p + Q * |t - τ|) ^ 3)⁻¹) =
        ∫ t in a..b, ((p + (-Q) * (t - τ)) ^ 3)⁻¹ := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp only [abs_of_nonpos (sub_nonpos.mpr (ht.2.trans hb)), neg_sub]
    congr 2
    ring
  rw [heq, pulse_affine_cubic_integral hab (neg_ne_zero.mpr hQ.ne') hpos]
  have h0 : 0 ≤ ((p + (-Q) * (a - τ)) ^ 2)⁻¹ := by positivity
  rw [mul_neg, div_neg, ← neg_div, neg_sub]
  calc
    _ ≤ ((p + (-Q) * (b - τ)) ^ 2)⁻¹ / (2 * Q) :=
      div_le_div_of_nonneg_right (sub_le_self _ h0) (by positivity)
    _ = _ := by
      rw [show p + (-Q) * (b - τ) = p + Q * (τ - b) by ring]
      simp only [div_eq_mul_inv, mul_inv]
      ring

/-- Both tails of the radial kernel are integrable with inverse-square
decay. Taking `D = 0` also gives the bound for the full time prefix. -/
theorem pulse_profile_time_tail {p Q τ s D : ℝ}
    (hp : 0 < p) (hQ : 0 < Q) (hτ : τ ∈ Icc 0 s) (hD : 0 ≤ D) :
    (∫ t in (Icc (0 : ℝ) s ∩ {t | D ≤ |t - τ|}), ((p + Q * |t - τ|) ^ 3)⁻¹) ≤
      (Q * (p + Q * D) ^ 2)⁻¹ := by
  let f (t : ℝ) := ((p + Q * |t - τ|) ^ 3)⁻¹
  let L := Icc (0 : ℝ) (τ - D)
  let R := Icc (τ + D) s
  have hl : L ⊆ Icc 0 s := Icc_subset_Icc le_rfl (sub_le_self _ hD |>.trans hτ.2)
  have hr : R ⊆ Icc 0 s := Icc_subset_Icc (by linarith [hτ.1]) le_rfl
  have hnn (t : ℝ) : 0 ≤ f t := by dsimp [f]; positivity
  have hf : Continuous f := ((continuous_const.add
    (continuous_const.mul (continuous_id.sub continuous_const).abs)).pow 3).inv₀
      fun t => pow_ne_zero _ (add_pos_of_pos_of_nonneg hp (mul_nonneg hQ.le (abs_nonneg _))).ne'
  have hint : IntegrableOn f (Icc (0 : ℝ) s) := hf.continuousOn.integrableOn_compact isCompact_Icc
  have hsubset : Icc (0 : ℝ) s ∩ {t | D ≤ |t - τ|} ⊆ L ∪ R := by
    rintro t ⟨ht, ht'⟩
    change D ≤ |t - τ| at ht'
    rcases le_total τ t with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at ht'
      exact Or.inr ⟨by linarith, ht.2⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at ht'
      exact Or.inl ⟨ht.1, by linarith⟩
  have hL : (∫ t in L, f t) ≤ (2 * Q * (p + Q * D) ^ 2)⁻¹ := by
    by_cases h : 0 ≤ τ - D
    · simpa only [f, L, sub_sub_cancel] using pulse_profile_left_tail hp hQ
        (sub_le_self τ hD) h
    · simp only [L, Icc_eq_empty h, setIntegral_empty]
      positivity
  have hR : (∫ t in R, f t) ≤ (2 * Q * (p + Q * D) ^ 2)⁻¹ := by
    by_cases h : τ + D ≤ s
    · simpa only [f, R, add_sub_cancel_left] using pulse_profile_right_tail hp hQ
        (le_add_of_nonneg_right hD) h
    · simp only [R, Icc_eq_empty h, setIntegral_empty]
      positivity
  have hL' := hint.mono_set hl
  have hR' := hint.mono_set hr
  have hUnion : IntegrableOn f (L ∪ R) := hL'.union hR'
  change (∫ t in _, f t) ≤ _
  calc
    _ ≤ ∫ t in L ∪ R, f t := setIntegral_mono_set hUnion (Filter.Eventually.of_forall hnn) hsubset.eventuallySubset
    _ = (∫ t in L \ R, f t) + ∫ t in R, f t := by
      have he : (L \ R) ∪ R = L ∪ R := by
        ext t
        simp only [mem_union, mem_diff]
        tauto
      rw [← he]
      exact setIntegral_union disjoint_sdiff_left measurableSet_Icc
        (hL'.mono_set sdiff_subset) hR' 
    _ ≤ (∫ t in L, f t) + ∫ t in R, f t := add_le_add
      (setIntegral_mono_set hL' (Filter.Eventually.of_forall hnn) sdiff_subset.eventuallySubset) le_rfl
    _ ≤ _ := (add_le_add hL hR).trans_eq (by simp only [mul_inv]; ring)


/-- An integrable density dominated by the cubic radial profile has the
same inverse-square tail in time. -/
theorem pulse_time_tail_of_dominated {p Q τ s D K : ℝ} {f : ℝ → ℝ}
    (hp : 0 < p) (hQ : 0 < Q) (hτ : τ ∈ Icc 0 s) (hD : 0 ≤ D)
    (hK : 0 ≤ K) (hf : IntegrableOn f (Icc 0 s))
    (hdom : ∀ t ∈ Icc 0 s, f t ≤ K * ((p + Q * |t - τ|) ^ 3)⁻¹) :
    (∫ t in (Icc (0 : ℝ) s ∩ {t | D ≤ |t - τ|}), f t) ≤
      K * (Q * (p + Q * D) ^ 2)⁻¹ := by
  let E := Icc (0 : ℝ) s ∩ {t | D ≤ |t - τ|}
  have hE : MeasurableSet E := measurableSet_Icc.inter
    (measurableSet_le measurable_const (continuous_id.sub continuous_const).abs.measurable)
  have hg : Continuous (fun t => ((p + Q * |t - τ|) ^ 3)⁻¹) :=
    ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).abs)).pow 3).inv₀
      fun t => pow_ne_zero _ (add_pos_of_pos_of_nonneg hp (mul_nonneg hQ.le (abs_nonneg _))).ne'
  have hint₀ : IntegrableOn (fun t => ((p + Q * |t - τ|) ^ 3)⁻¹) (Icc 0 s) :=
    hg.continuousOn.integrableOn_compact isCompact_Icc
  have hint := hint₀.mono_set (inter_subset_left : E ⊆ Icc 0 s)
  have hmono := setIntegral_mono_on (hf.mono_set (inter_subset_left : E ⊆ _))
    (hint.const_mul K) hE (fun t ht => hdom t ht.1)
  rw [integral_const_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left (pulse_profile_time_tail hp hQ hτ hD) hK)

/-- A prefix of at least one pulse width contains an interval of one width
on which every point is within that width of the minimum. -/
theorem pulse_central_window {h τ s : ℝ} (hh : 0 < h) (hτ : τ ∈ Icc 0 s) (hs : h ≤ s) :
    ∃ a : ℝ, Icc a (a + h) ⊆ Icc 0 s ∧ ∀ t ∈ Icc a (a + h), |t - τ| ≤ h := by
  let a := min τ (s - h)
  have ha : 0 ≤ a := le_min hτ.1 (sub_nonneg.mpr hs)
  have haτ : a ≤ τ := min_le_left _ _
  have hτa : τ ≤ a + h := by
    dsimp [a]
    rw [← min_add_add_right]
    exact le_min (le_add_of_nonneg_right hh.le) (by linarith [hτ.2])
  have has : a + h ≤ s := by linarith [min_le_right τ (s - h)]
  exact ⟨a, Icc_subset_Icc ha has, fun t ht => by rw [abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

/-- A uniform lower density in the pulse window gives a mass lower bound
even when the centre is an endpoint of the prefix. -/
theorem pulse_central_mass {h τ s K : ℝ} {f : ℝ → ℝ}
    (hh : 0 < h) (hτ : τ ∈ Icc 0 s) (hs : h ≤ s)
    (hf : IntegrableOn f (Icc 0 s))
    (hfn : ∀ t ∈ Icc 0 s, 0 ≤ f t)
    (hl : ∀ t ∈ Icc 0 s, |t - τ| ≤ h → K ≤ f t) :
    h * K ≤ ∫ t in Icc 0 s, f t := by
  obtain ⟨a, ha, hwin⟩ := pulse_central_window hh hτ hs
  have hab : a ≤ a + h := le_add_of_nonneg_right hh.le
  have hm := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := K))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (hf.mono_set (Ioc_subset_Icc_self.trans ha))) (fun t ht => hl t (ha ht) (hwin t ht))
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at hm
  exact hm.trans (setIntegral_mono_set hf
    ((ae_restrict_mem measurableSet_Icc).mono hfn) ha.eventuallySubset)

end CoulombR3.Section2
