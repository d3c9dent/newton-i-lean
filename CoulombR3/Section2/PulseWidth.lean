import CoulombR3.Section2.PulseMain

/-!
# The width-weighted secant estimate in `l:mixedpulse`

The radial lower bound controls the integral of the inverse radius logarithmically.
Combining this estimate with the trace bounds of the other trajectory gives the
width-weighted estimate on any common subinterval.
-/

open MeasureTheory Set intervalIntegral

namespace CoulombR3.Section2

private lemma integral_radial_inv_profile {p Q τ s : ℝ} (hp : 0 < p) (hQ : 0 < Q)
    (hτ : τ ∈ Icc 0 s) :
    ∫ t in (0 : ℝ)..s, (p + Q * |t - τ|)⁻¹ ≤ 2 * Real.log (1 + Q * s / p) / Q := by
  have hs : 0 ≤ s := hτ.1.trans hτ.2
  have hlin : ∀ t ∈ Icc 0 s, 0 < p + Q * |t - τ| := fun _ _ => by positivity
  have hcont : ContinuousOn (fun t => (p + Q * |t - τ|)⁻¹) (Icc 0 s) :=
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const).abs)).inv₀
      (fun t ht => (hlin t ht).ne')
  let left : ℝ → ℝ := fun t => -Real.log (p + Q * (τ - t)) / Q
  let right : ℝ → ℝ := fun t => Real.log (p + Q * (t - τ)) / Q
  have hleft (t : ℝ) (ht : t ∈ Icc 0 τ) : 0 < p + Q * (τ - t) :=
    add_pos_of_pos_of_nonneg hp (mul_nonneg hQ.le (sub_nonneg.mpr ht.2))
  have hright (t : ℝ) (ht : t ∈ Icc τ s) : 0 < p + Q * (t - τ) :=
    add_pos_of_pos_of_nonneg hp (mul_nonneg hQ.le (sub_nonneg.mpr ht.1))
  have hleftCont : ContinuousOn left (Icc 0 τ) :=
    ((continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).log
      (fun t ht => (hleft t ht).ne')).neg.div_const _
  have hrightCont : ContinuousOn right (Icc τ s) :=
    ((continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).log
      (fun t ht => (hright t ht).ne')).div_const _
  have hleftDeriv (t : ℝ) (ht : t ∈ Ioo 0 τ) :
      HasDerivAt left (p + Q * |t - τ|)⁻¹ t := by
    have hd := (((((hasDerivAt_const t τ).sub (hasDerivAt_id t)).const_mul Q).const_add p).log
      (hleft t (Ioo_subset_Icc_self ht)).ne').neg.div_const Q
    convert hd using 1
    · rfl
    · change (p + Q * |t - τ|)⁻¹ = -(Q * (0 - 1) / (p + Q * (τ - t))) / Q
      rw [show |t - τ| = τ - t by rw [abs_of_nonpos (sub_nonpos.mpr ht.2.le)]; ring]
      set u := p + Q * (τ - t)
      have hu : u ≠ 0 := (hleft t (Ioo_subset_Icc_self ht)).ne'
      field_simp [hQ.ne', hu]
      ring
  have hrightDeriv (t : ℝ) (ht : t ∈ Ioo τ s) :
      HasDerivAt right (p + Q * |t - τ|)⁻¹ t := by
    have hd := (((((hasDerivAt_id t).sub_const τ).const_mul Q).const_add p).log
      (hright t (Ioo_subset_Icc_self ht)).ne').div_const Q
    convert hd using 1
    · rfl
    · change (p + Q * |t - τ|)⁻¹ = Q * 1 / (p + Q * (t - τ)) / Q
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
      field_simp [hQ.ne', (hright t (Ioo_subset_Icc_self ht)).ne']
  have hleftInt : IntervalIntegrable (fun t => (p + Q * |t - τ|)⁻¹) volume 0 τ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hτ.1]
    exact hcont.mono (Icc_subset_Icc le_rfl hτ.2)
  have hrightInt : IntervalIntegrable (fun t => (p + Q * |t - τ|)⁻¹) volume τ s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hτ.2]
    exact hcont.mono (Icc_subset_Icc hτ.1 le_rfl)
  rw [← integral_add_adjacent_intervals hleftInt hrightInt,
    integral_eq_sub_of_hasDerivAt_of_le hτ.1 hleftCont hleftDeriv hleftInt,
    integral_eq_sub_of_hasDerivAt_of_le hτ.2 hrightCont hrightDeriv hrightInt]
  dsimp [left, right]
  simp only [sub_self, mul_zero, add_zero, sub_zero]
  have h₁ : Real.log (p + Q * τ) ≤ Real.log (p + Q * s) :=
    Real.log_le_log (by positivity [hτ.1]) (by gcongr; exact hτ.2)
  have h₂ : Real.log (p + Q * (s - τ)) ≤ Real.log (p + Q * s) :=
    Real.log_le_log (by positivity [sub_nonneg.mpr hτ.2]) (by gcongr; linarith [hτ.1])
  have hlog : Real.log (1 + Q * s / p) = Real.log (p + Q * s) - Real.log p := by
    rw [show 1 + Q * s / p = (p + Q * s) / p by field_simp,
      Real.log_div (by positivity : p + Q * s ≠ 0) hp.ne']
  rw [hlog]
  have h₁' := div_le_div_of_nonneg_right h₁ hQ.le
  have h₂' := div_le_div_of_nonneg_right h₂ hQ.le
  simp only [div_eq_mul_inv, neg_mul] at h₁' h₂' ⊢
  linarith

/-- Inverse-radius integral on a subinterval of a prefix with a radial lower bound. -/
theorem integral_inv_radius_le_of_radial_law
    {p Q c τ s a b : ℝ} {r : ℝ → ℝ}
    (hp : 0 < p) (hQ : 0 < Q) (hc : 0 < c) (hτ : τ ∈ Icc 0 s)
    (ha : a ∈ Icc 0 s) (hb : b ∈ Icc 0 s) (hab : a ≤ b)
    (hr : ContinuousOn r (Icc 0 s))
    (hlo : ∀ t ∈ Icc 0 s, c * (p + Q * |t - τ|) ≤ r t) :
    ∫ t in a..b, (r t)⁻¹ ≤ 2 * Real.log (1 + Q * s / p) / (c * Q) := by
  have hs : 0 ≤ s := hτ.1.trans hτ.2
  have hrpos (t) (ht : t ∈ Icc 0 s) : 0 < r t :=
    lt_of_lt_of_le (by positivity) (hlo t ht)
  have hcont : ContinuousOn (fun t => (r t)⁻¹) (Icc 0 s) :=
    hr.inv₀ fun t ht => (hrpos t ht).ne'
  have hprof : ContinuousOn (fun t => (p + Q * |t - τ|)⁻¹) (Icc 0 s) :=
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const).abs)).inv₀
      (fun t _ => (show 0 < p + Q * |t - τ| by positivity).ne')
  have hInt (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ s) (huv : u ≤ v) :
      IntervalIntegrable (fun t => (r t)⁻¹) volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le huv]
    exact hcont.mono (Icc_subset_Icc hu hv)
  have hsub : (∫ t in a..b, (r t)⁻¹) ≤ ∫ t in (0 : ℝ)..s, (r t)⁻¹ := by
    rw [← integral_add_adjacent_intervals
      ((hInt _ _ le_rfl ha.2 ha.1).trans (hInt _ _ ha.1 hb.2 hab))
      (hInt _ _ hb.1 le_rfl hb.2),
      ← integral_add_adjacent_intervals (hInt _ _ le_rfl ha.2 ha.1) (hInt _ _ ha.1 hb.2 hab)]
    have hn₁ := integral_nonneg (μ := volume) ha.1 (fun t ht => inv_nonneg.mpr (hrpos t ⟨ht.1, ht.2.trans ha.2⟩).le)
    have hn₂ := integral_nonneg (μ := volume) hb.2 (fun t ht => inv_nonneg.mpr (hrpos t ⟨hb.1.trans ht.1, ht.2⟩).le)
    linarith
  have hprofInt : IntervalIntegrable (fun t => (p + Q * |t - τ|)⁻¹) volume 0 s := by
    rw [← uIcc_of_le hs] at hprof
    exact hprof.intervalIntegrable
  calc
    _ ≤ ∫ t in (0 : ℝ)..s, (r t)⁻¹ := hsub
    _ ≤ ∫ t in (0 : ℝ)..s, c⁻¹ * (p + Q * |t - τ|)⁻¹ := by
      refine integral_mono_on hs (hInt _ _ le_rfl le_rfl hs) (hprofInt.const_mul _) fun t ht => ?_
      rw [← mul_inv]
      exact inv_anti₀ (by positivity) (hlo t ht)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      convert mul_le_mul_of_nonneg_left (integral_radial_inv_profile hp hQ hτ) (inv_nonneg.mpr hc.le)
        using 1
      ring


set_option maxHeartbeats 1000000 in
/-- The width-weighted secant bound `eq:widthmix`, with its logarithmic factor
explicit. The trace hypotheses on the other prefix are stated using the inverse
radius and impulse bounds. -/
theorem lemma_2_3_mixedpulse_width
    {N p Q c τ s a b Ck Ct Λ w w' : ℝ} {r r' k : ℝ → ℝ}
    (hN : 0 < N) (hp : 0 < p) (hQ : 0 < Q) (hQ1 : Q ≤ 1) (hc : 0 < c)
    (hτ : τ ∈ Icc 0 s) (ha : a ∈ Icc 0 s) (hb : b ∈ Icc 0 s) (hab : a ≤ b)
    (hCk : 0 ≤ Ck) (hCt : 0 ≤ Ct) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w) (hw' : 0 ≤ w')
    (hr : ContinuousOn r (Icc 0 s))
    (hlo : ∀ t ∈ Icc 0 s, c * (p + Q * |t - τ|) ≤ r t)
    (hr' : ContinuousOn r' (Icc a b)) (hr'pos : ∀ t ∈ Icc a b, 0 < r' t)
    (hk : IntervalIntegrable k volume a b)
    (hk_le : ∀ t ∈ Icc a b,
      k t ≤ Ck / N * ((r t ^ 2 * r' t)⁻¹ + (r t * r' t ^ 2)⁻¹))
    (htrace : ∀ t ∈ Icc a b, (r' t)⁻¹ ≤ Ct * Real.sqrt (N * w'))
    (himp : ∫ t in a..b, (N * r' t ^ 2)⁻¹ ≤ Ct * Real.sqrt (w' / N))
    (hweight : (N * p ^ 2 * Q ^ 2)⁻¹ ≤ Λ * w) :
    ∫ t in a..b, (1 + |t - τ| / (p / Q)) * k t ≤
      (Ck * Ct / c) * (1 + 2 * Real.log (1 + Q * s / p) / c) *
        Real.sqrt Λ * Real.sqrt (w * w') := by
  have hs : 0 ≤ s := hτ.1.trans hτ.2
  have hsub : Icc a b ⊆ Icc 0 s := Icc_subset_Icc ha.1 hb.2
  have hrpos (t) (ht : t ∈ Icc a b) : 0 < r t :=
    lt_of_lt_of_le (by positivity) (hlo t (hsub ht))
  let logScale := Real.log (1 + Q * s / p)
  have hL0 : 0 ≤ logScale := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hcc : 0 ≤ Ck / (c * p) := by positivity
  have hM : 0 ≤ Ct * Real.sqrt (N * w') / N := by positivity
  have hLeft : IntervalIntegrable (fun t => (1 + |t - τ| / (p / Q)) * k t) volume a b :=
    hk.continuousOn_mul ((continuous_const.add ((continuous_id.sub continuous_const).abs.div_const _)).continuousOn)
  have hR : IntervalIntegrable (fun t => (r t)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (hr.mono hsub).inv₀ fun t ht => (hrpos t ht).ne'
  have hImp : IntervalIntegrable (fun t => (N * r' t ^ 2)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (continuousOn_const.mul (hr'.pow 2)).inv₀ fun t ht =>
      (mul_pos hN (pow_pos (hr'pos t ht) 2)).ne'
  have hmono :
      (∫ t in a..b, (1 + |t - τ| / (p / Q)) * k t) ≤
        (Ck / (c * p)) *
          ((Ct * Real.sqrt (N * w') / N) * (∫ t in a..b, (r t)⁻¹) +
            ∫ t in a..b, (N * r' t ^ 2)⁻¹) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hR.const_mul _) hImp,
      ← intervalIntegral.integral_const_mul]
    refine integral_mono_on hab hLeft (((hR.const_mul _).add hImp).const_mul _) fun t ht => ?_
    have hwidth : 0 ≤ 1 + |t - τ| / (p / Q) := by positivity
    have hsublaw : 1 + |t - τ| / (p / Q) ≤ r t / (c * p) := by
      apply (le_div_iff₀ (mul_pos hc hp)).mpr
      convert hlo t (hsub ht) using 1
      field_simp
    have hrt := hrpos t ht
    have hrt' := hr'pos t ht
    have hkk : 0 ≤ Ck / N * ((r t ^ 2 * r' t)⁻¹ + (r t * r' t ^ 2)⁻¹) := by positivity
    calc
      _ ≤ (1 + |t - τ| / (p / Q)) * (Ck / N * ((r t ^ 2 * r' t)⁻¹ + (r t * r' t ^ 2)⁻¹)) :=
        mul_le_mul_of_nonneg_left (hk_le t ht) hwidth
      _ ≤ (r t / (c * p)) * (Ck / N * ((r t ^ 2 * r' t)⁻¹ + (r t * r' t ^ 2)⁻¹)) :=
        mul_le_mul_of_nonneg_right hsublaw hkk
      _ = (Ck / (c * p)) * (((r' t)⁻¹ / N) * (r t)⁻¹ + (N * r' t ^ 2)⁻¹) := by
        field_simp [(hrpos t ht).ne', (hr'pos t ht).ne']
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hcc
        exact add_le_add_left
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (htrace t ht) hN.le)
            (inv_nonneg.mpr hrt.le)) _
  have hrad := integral_inv_radius_le_of_radial_law hp hQ hc hτ ha hb hab hr hlo
  have hnorm : Real.sqrt (N * w') / N = Real.sqrt (w' / N) := by
    rw [Real.sqrt_mul hN.le, Real.sqrt_div hw']
    have hsq := Real.sq_sqrt hN.le
    have hsqrt : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
    field_simp
    rw [hsq]
    ring
  have hfactor : Real.sqrt (w' / N) / (p * Q) ≤ Real.sqrt Λ * Real.sqrt (w * w') := by
    have hsqrt := Real.sqrt_le_sqrt hweight
    rw [Real.sqrt_inv, Real.sqrt_mul (by positivity : 0 ≤ N * p ^ 2),
      Real.sqrt_mul hN.le, Real.sqrt_sq hp.le, Real.sqrt_sq hQ.le,
      Real.sqrt_mul hΛ] at hsqrt
    rw [Real.sqrt_div hw', Real.sqrt_mul hw]
    convert mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg w') using 1
    · field_simp [(Real.sqrt_pos.mpr hN).ne']
    · ring
  calc
    _ ≤ (Ck / (c * p)) *
        ((Ct * Real.sqrt (N * w') / N) * (2 * logScale / (c * Q)) + Ct * Real.sqrt (w' / N)) :=
      hmono.trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hrad hM) himp) hcc)
    _ = (Ck * Ct / c) * (Q + 2 * logScale / c) *
          (Real.sqrt (w' / N) / (p * Q)) := by
      rw [mul_div_assoc, hnorm]
      field_simp
      ring
    _ ≤ ((Ck * Ct / c) * (1 + 2 * logScale / c)) * (Real.sqrt Λ * Real.sqrt (w * w')) := by
      have hupper : Q + 2 * logScale / c ≤ 1 + 2 * logScale / c := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left hupper (by positivity)) hfactor
        (by positivity) (by positivity)
    _ = _ := by dsimp [logScale]; ring

end CoulombR3.Section2
