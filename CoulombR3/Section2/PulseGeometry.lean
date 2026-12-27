import CoulombR3.Section2.PulseWidth
import CoulombR3.Section2.PulseMain
import CoulombR3.Section2.Kernels

/-! Weighted virial estimates for the radial part of the pulse proof. -/

open Set MeasureTheory
open scoped InnerProductSpace Interval

namespace CoulombR3.Section2
open CoulombR3.Section1

private theorem pulse_integral_sq_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b)
    (hf₂ : IntervalIntegrable (fun t => f t ^ 2) volume a b) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  have hlen : 0 < b - a := sub_pos.mpr hab'
  let F := ∫ t in a..b, f t
  let c := F / (b - a)
  have hcf : IntervalIntegrable (fun t => (2 * c) * f t) volume a b := hf.const_mul _
  have hc : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume a b := intervalIntegrable_const
  have hpos : 0 ≤ ∫ t in a..b, (f t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have heq : (fun t => (f t - c) ^ 2) = fun t => f t ^ 2 - (2 * c) * f t + c ^ 2 := by
    funext t
    ring
  rw [heq, intervalIntegral.integral_add (hf₂.sub hcf) hc,
    intervalIntegral.integral_sub hf₂ hcf, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hpos
  change 0 ≤ (∫ t in a..b, f t ^ 2) - 2 * c * F + (b - a) * c ^ 2 at hpos
  have hh : c * (b - a) = F := div_mul_cancel₀ F hlen.ne'
  have hi := mul_nonneg hlen.le hpos
  have hh' := congrArg (fun x : ℝ => x * F) hh
  have hh'' := congrArg (fun x : ℝ => x * x) hh
  change F ^ 2 ≤ _
  nlinarith only [hi, hh', hh'']

/-- The trajectory's displacement is controlled by the local squared-speed
integral. The right-hand side uses the full subinterval, so it can be
integrated against a nonnegative time-dependent field bound. -/
theorem IsolatedPair.radius_sq_le_local_speed
    (P : IsolatedPair) {a b : ℝ} (hab : a ≤ b)
    (ha : a ∈ Icc 0 P.s) (hb : b ∈ Icc 0 P.s) {t : ℝ} (ht : t ∈ Icc a b) :
    P.r t ^ 2 ≤ 2 * P.r a ^ 2 + 2 * (t - a) * ∫ u in a..b, ‖P.v u‖ ^ 2 := by
  have hsub : Icc a b ⊆ Icc 0 P.s := Icc_subset_Icc ha.1 hb.2
  have hv := P.hv_cont.mono hsub
  have hv₁ := (hv.mono (Icc_subset_Icc_right ht.2)).norm.intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have hv₂ := ((hv.mono (Icc_subset_Icc_right ht.2)).norm.pow 2).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have hfull := (hv.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hab
  have hmono : (∫ u in a..t, ‖P.v u‖ ^ 2) ≤ ∫ u in a..b, ‖P.v u‖ ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall fun u => sq_nonneg _) hfull
  have hs : ‖P.y t - P.y a‖ ≤ ∫ u in a..t, ‖P.v u‖ := by
    rw [P.hy_int a ha t (hsub ht)]
    exact intervalIntegral.norm_integral_le_integral_norm ht.1
  have hs' := pow_le_pow_left₀ (norm_nonneg _) hs 2
  have hsq := hs'.trans ((pulse_integral_sq_le ht.1 hv₁ hv₂).trans
    (mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr ht.1)))
  have htri : P.r t ≤ P.r a + ‖P.y t - P.y a‖ := by
    simpa only [IsolatedPair.r, add_sub_cancel] using norm_add_le (P.y a) (P.y t - P.y a)
  have htri₂ := pow_le_pow_left₀ (norm_nonneg (P.y t)) htri 2
  change P.r t ^ 2 ≤ _ at htri₂
  nlinarith only [htri₂, hsq, sq_nonneg (P.r a - ‖P.y t - P.y a‖)]

/-- The weighted field loss on a subinterval. The factor of elapsed time in
the field norm is what gives a small coefficient of the squared speed. -/
theorem IsolatedPair.weighted_radial_field_bound
    (P : IsolatedPair) {a b : ℝ} (hab : a ≤ b)
    (ha : a ∈ Icc 0 P.s) (hb : b ∈ Icc 0 P.s)
    {D : ℝ → ℝ} (hD : IntervalIntegrable D volume a b)
    (hD₀ : ∀ t ∈ Icc a b, 0 ≤ D t)
    (hD₁ : (∫ t in a..b, (t - a) * D t) ≤ 1 / 16) :
    (∫ t in a..b, D t * P.r t ^ 2) ≤
      2 * P.r a ^ 2 * (∫ t in a..b, D t) + (1 / 8 : ℝ) * ∫ t in a..b, ‖P.v t‖ ^ 2 := by
  let V := ∫ t in a..b, ‖P.v t‖ ^ 2
  have hV : 0 ≤ V := intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have hr : ContinuousOn (fun t => P.r t ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (P.r_cont.mono (Icc_subset_Icc ha.1 hb.2)).pow 2
  have hint : IntervalIntegrable (fun t => D t * P.r t ^ 2) volume a b := by
    simpa only [mul_comm] using hD.continuousOn_mul hr
  have hDt : IntervalIntegrable (fun t => (t - a) * D t) volume a b :=
    hD.continuousOn_mul ((continuous_id.sub (continuous_const (y := a))).continuousOn)
  have hi := intervalIntegral.integral_mono_on hab hint
    ((hD.const_mul (2 * P.r a ^ 2)).add (hDt.const_mul (2 * V))) (fun t ht => by
      have hh := mul_le_mul_of_nonneg_left (P.radius_sq_le_local_speed hab ha hb ht) (hD₀ t ht)
      change D t * P.r t ^ 2 ≤ 2 * P.r a ^ 2 * D t + 2 * V * ((t - a) * D t)
      dsimp [V]
      linarith only [hh])
  rw [intervalIntegral.integral_add (hD.const_mul _) (hDt.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  have h := mul_le_mul_of_nonneg_left hD₁ (show 0 ≤ 2 * V by positivity)
  change _ ≤ _ + (1 / 8 : ℝ) * V
  linarith


set_option maxHeartbeats 1500000 in
/-- The integrated virial yields a lower bound on the two endpoint radii
in terms of elapsed time. The energy comparison enters through a lower
bound for the effective energy on the prefix. -/
theorem IsolatedPair.radial_duration_bound
    (P : IsolatedPair) (hs₁ : P.s ≤ 1) {a b η M Dmax : ℝ} (hab : a ≤ b)
    (ha : a ∈ Icc 0 P.s) (hb : b ∈ Icc 0 P.s)
    (hη : 0 < η) (hM : 0 ≤ M) (hDmax : 0 ≤ Dmax)
    (henergy : ∀ t ∈ Icc 0 P.s, η * P.Q ^ 2 ≤ P.energyH t)
    (hu : ∀ t ∈ Icc 0 P.s, ‖P.u t‖ ≤ M * P.Q)
    (hr : ∀ t ∈ Icc 0 P.s, P.r t ≤ M * P.Q)
    (hsmall : 5 * P.ε₀ * M + (17 / 4 : ℝ) * P.ε₀ ^ 2 ≤ η / 4)
    {D : ℝ → ℝ} (hD : IntervalIntegrable D volume a b)
    (hD₀ : ∀ t ∈ Icc a b, 0 ≤ D t)
    (hD₁ : (∫ t in a..b, (t - a) * D t) ≤ 1 / 16)
    (hD₂ : (∫ t in a..b, D t) ≤ Dmax)
    (hE : ∀ t ∈ Icc a b, ‖P.E t‖ ≤ D t * P.r t) :
    P.Q * (b - a) ≤ (2 * (7 + 10 * Dmax) * M / η) * (P.r a + P.r b) := by
  have hsub : Icc a b ⊆ Icc 0 P.s := Icc_subset_Icc ha.1 hb.2
  let U := fun t => ‖P.u t‖ ^ 2 + 2 / (P.N * P.r t)
  let V := ∫ t in a..b, ‖P.v t‖ ^ 2
  let W := ∫ t in a..b, U t
  let len := b - a
  let εQ := P.ε₀ * P.Q
  have hlen : 0 ≤ len := sub_nonneg.mpr hab
  have hlen1 : len ≤ 1 := by dsimp [len]; linarith [ha.1, hb.2]
  have hεQ : 0 ≤ εQ := mul_nonneg P.hε₀ P.hQ.le
  have hQ := P.hQ
  have hN := P.hN
  have hvCont : ContinuousOn P.v (Icc a b) := P.hv_cont.mono hsub
  have hrCont : ContinuousOn P.r (Icc a b) := P.r_cont.mono hsub
  have hUCont : ContinuousOn U (Icc a b) :=
    ((P.hu_cont.mono hsub).norm.pow 2).add <|
      continuousOn_const.div (continuousOn_const.mul hrCont) fun t ht =>
        (mul_pos P.hN (P.r_pos (hsub ht))).ne'
  have hUint := hUCont.intervalIntegrable_of_Icc (μ := volume) hab
  have hVint : IntervalIntegrable (fun t => ‖P.v t‖ ^ 2) volume a b :=
    (hvCont.norm.pow 2).intervalIntegrable_of_Icc hab
  have hRint : IntervalIntegrable (fun t => P.r t ^ 2) volume a b :=
    (hrCont.pow 2).intervalIntegrable_of_Icc hab
  have hV0 : 0 ≤ V := intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have hW0 : 0 ≤ W := intervalIntegral.integral_nonneg hab fun t ht => by
    have := P.r_pos (hsub ht)
    dsimp [U]
    positivity
  have hVle : V ≤ 2 * W + 2 * εQ ^ 2 * len := by
    have hh := intervalIntegral.integral_mono_on hab hVint
      ((hUint.const_mul (2 : ℝ)).add (intervalIntegrable_const (c := 2 * εQ ^ 2))) (fun t ht => by
        have ht' := hsub ht
        have hvnorm : ‖P.v t‖ ≤ ‖P.u t‖ + εQ := by
          rw [P.hv_eq t ht']
          exact (norm_add_le _ _).trans (add_le_add le_rfl (P.hg_le t ht'))
        have hv := pow_le_pow_left₀ (norm_nonneg (P.v t)) hvnorm 2
        change ‖P.v t‖ ^ 2 ≤ 2 * U t + 2 * εQ ^ 2
        have hmut : 0 ≤ 2 / (P.N * P.r t) := by have := P.r_pos ht'; positivity
        dsimp [U]
        nlinarith only [hv, hmut, sq_nonneg (‖P.u t‖ - εQ)])
    rw [intervalIntegral.integral_add (hUint.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hh
    dsimp [V, W, len]
    linarith only [hh]
  have hRle : (∫ t in a..b, P.r t ^ 2) ≤ 2 * P.r a ^ 2 + 2 * V := by
    have hh := intervalIntegral.integral_mono_on hab hRint
      (intervalIntegrable_const (c := 2 * P.r a ^ 2 + 2 * V)) (fun t ht => by
        have hb' : t - a ≤ 1 := by linarith [ht.2]
        have hi := mul_le_mul_of_nonneg_right hb' hV0
        linarith only [P.radius_sq_le_local_speed hab ha hb ht, hi])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hh
    exact hh.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hlen1 (show 0 ≤ 2 * P.r a ^ 2 + 2 * V by positivity))
  have hElow : η * P.Q ^ 2 * len ≤ W + 2 * P.r a ^ 2 + 2 * V := by
    have hh := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := η * P.Q ^ 2))
      (hUint.add hRint) (fun t ht => by
        exact (henergy t (hsub ht)).trans (by unfold IsolatedPair.energyH U; nlinarith [sq_nonneg ‖P.u t‖]))
    rw [intervalIntegral.integral_add hUint hRint, intervalIntegral.integral_const, smul_eq_mul] at hh
    dsimp [W, len]
    linarith only [hh, hRle]
  have hDr : IntervalIntegrable (fun t => D t * P.r t ^ 2) volume a b := by
    have hc : ContinuousOn (fun t => P.r t ^ 2) (Icc a b) := hrCont.pow 2
    rw [← uIcc_of_le hab] at hc
    simpa only [mul_comm] using hD.continuousOn_mul hc
  have hVir := P.virial_sub_ge_time hab hDr hE ha hb
  have hpert : IntervalIntegrable (fun t => εQ * ‖P.u t‖) volume a b :=
    ((P.hu_cont.mono hsub).norm.intervalIntegrable_of_Icc (μ := volume) hab).const_mul _
  change (∫ t in a..b, U t - εQ * ‖P.u t‖ - D t * P.r t ^ 2) ≤ _ at hVir
  rw [intervalIntegral.integral_sub (hUint.sub hpert) hDr,
    intervalIntegral.integral_sub hUint hpert] at hVir
  have hpertBound : (∫ t in a..b, εQ * ‖P.u t‖) ≤ εQ * (M * P.Q) * len := by
    have hi := intervalIntegral.integral_mono_on hab hpert
      (intervalIntegrable_const (c := εQ * (M * P.Q))) (fun t ht =>
        mul_le_mul_of_nonneg_left (hu t (hsub ht)) hεQ)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hi
    dsimp [len]
    linarith only [hi]
  have hvirUpper : inner ℝ (P.y b) (P.u b) - inner ℝ (P.y a) (P.u a) ≤
      M * P.Q * (P.r a + P.r b) := by
    have hf (t : ℝ) (ht : t ∈ Icc 0 P.s) :
        |inner ℝ (P.y t) (P.u t)| ≤ P.r t * (M * P.Q) :=
      (abs_real_inner_le_norm ..).trans ((mul_le_mul_of_nonneg_left (hu t ht) (norm_nonneg _)))
    linarith [le_abs_self (inner ℝ (P.y b) (P.u b)), neg_abs_le (inner ℝ (P.y a) (P.u a)),
      hf a ha, hf b hb]
  have hfield := P.weighted_radial_field_bound hab ha hb hD hD₀ hD₁
  have hfield' := hfield.trans (add_le_add
    (mul_le_mul_of_nonneg_left hD₂ (by positivity : 0 ≤ 2 * P.r a ^ 2)) le_rfl)
  have hWle : W ≤ M * P.Q * (P.r a + P.r b) + εQ * (M * P.Q) * len +
      2 * P.r a ^ 2 * Dmax + (1 / 8 : ℝ) * V := by
    dsimp [W, V]
    linarith only [hVir, hvirUpper, hpertBound, hfield']
  have hsmall' := mul_le_mul_of_nonneg_right hsmall
    (mul_nonneg (sq_nonneg P.Q) hlen)
  have hcombined : (η / 2) * P.Q ^ 2 * len ≤
      5 * M * P.Q * (P.r a + P.r b) + (10 * Dmax + 3 / 2) * P.r a ^ 2 := by
    dsimp [εQ] at hVle hWle
    linarith only [hElow, hVle, hWle, hsmall']
  have hrad := mul_le_mul_of_nonneg_left (hr a ha) (P.r_pos ha).le
  have hcoef : 0 ≤ 10 * Dmax + 3 / 2 := by positivity
  have hrad' := mul_le_mul_of_nonneg_left hrad hcoef
  have hright := mul_nonneg (mul_nonneg hcoef (mul_nonneg hM P.hQ.le)) (P.r_pos hb).le
  have hcombined' : (η / 2) * (P.Q * len) * P.Q ≤
      ((7 + 10 * Dmax) * M * (P.r a + P.r b)) * P.Q := by
    linarith only [hcombined, hrad', hright,
      mul_nonneg (mul_nonneg hM P.hQ.le) (add_nonneg (P.r_pos ha).le (P.r_pos hb).le)]
  have he := (mul_le_mul_iff_of_pos_right P.hQ).1 hcombined'
  rw [show (2 * (7 + 10 * Dmax) * M / η) * (P.r a + P.r b) =
      ((7 + 10 * Dmax) * M * (P.r a + P.r b)) / (η / 2) by ring]
  exact (le_div_iff₀ (half_pos hη)).2 (by linarith only [he])


/-- The background field norm supplies the weighted moment on every
positive-time subinterval. -/
theorem ExtendedBackground.pulse_weighted_field (B : ExtendedBackground)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ B.T) :
    IntervalIntegrable B.D0 volume a b ∧
      (∫ t in a..b, (t - a) * B.D0 t) ≤ 1 / 16 ∧
      (∫ t in a..b, B.D0 t) ≤ ∫ t in Icc (0 : ℝ) B.T, B.D0 t := by
  have hsub : Icc a b ⊆ Icc 0 B.T := Icc_subset_Icc ha hb
  have hsub' : Ioc a b ⊆ Icc 0 B.T := Ioc_subset_Icc_self.trans hsub
  have hD : IntervalIntegrable B.D0 volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (B.hD0_int.mono_set hsub')
  have hDb : IntervalIntegrable (fun t => (t + B.Tbar) * B.D0 t) volume a b :=
    hD.continuousOn_mul (continuous_id.add continuous_const).continuousOn
  have hDa : IntervalIntegrable (fun t => (t - a) * B.D0 t) volume a b :=
    hD.continuousOn_mul (continuous_id.sub continuous_const).continuousOn
  have hAll : IntegrableOn (fun t => (t + B.Tbar) * B.D0 t) (Icc (0 : ℝ) B.T) volume :=
    B.hD0_int.continuousOn_mul (continuous_id.add continuous_const).continuousOn isCompact_Icc
  refine ⟨hD, ?_, ?_⟩
  · have hle := intervalIntegral.integral_mono_on hab hDa hDb (fun t _ =>
      mul_le_mul_of_nonneg_right (by linarith [B.hTbar]) (B.hD0_nn t))
    simp only [intervalIntegral.integral_of_le hab] at hle
    rw [intervalIntegral.integral_of_le hab]
    refine hle.trans ((setIntegral_mono_set hAll ?_ hsub'.eventuallySubset).trans B.hfield)
    exact (ae_restrict_mem measurableSet_Icc).mono fun t ht =>
      mul_nonneg (by linarith [ht.1, B.hTbar]) (B.hD0_nn t)
  · rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_set B.hD0_int (Filter.Eventually.of_forall B.hD0_nn) hsub'.eventuallySubset

set_option maxHeartbeats 1100000 in
/-- The radial law on the actual weighted-field prefix, from the effective
energy comparison of the isolated pair. -/
theorem IsolatedPair.radial_law_of_energy
    (P : IsolatedPair) (B : ExtendedBackground) (hsT : P.s ≤ B.T)
    {η M τ : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    (hτ : τ ∈ Icc 0 P.s) (hmin : ∀ t ∈ Icc 0 P.s, P.r τ ≤ P.r t)
    (henergy : ∀ t ∈ Icc 0 P.s, η * P.Q ^ 2 ≤ P.energyH t)
    (hu : ∀ t ∈ Icc 0 P.s, ‖P.u t‖ ≤ M * P.Q)
    (hr : ∀ t ∈ Icc 0 P.s, P.r t ≤ M * P.Q)
    (hsmall : 5 * P.ε₀ * M + (17 / 4 : ℝ) * P.ε₀ ^ 2 ≤ η / 4)
    (hE : ∀ t ∈ Icc 0 P.s, ‖P.E t‖ ≤ B.D0 t * P.r t) :
    let Dmax := ∫ t in Icc (0 : ℝ) B.T, B.D0 t
    let A := 2 * (7 + 10 * Dmax) * M / η
    ∀ t ∈ Icc 0 P.s,
      (1 + 2 * A)⁻¹ * (P.r τ + P.Q * |t - τ|) ≤ P.r t ∧
        P.r t ≤ max 1 (M + P.ε₀) * (P.r τ + P.Q * |t - τ|) := by
  dsimp only
  let Dmax := ∫ t in Icc (0 : ℝ) B.T, B.D0 t
  let A := 2 * (7 + 10 * Dmax) * M / η
  have hDmax : 0 ≤ Dmax := integral_nonneg B.hD0_nn
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hbound (a b : ℝ) (ha : a ∈ Icc 0 P.s) (hb : b ∈ Icc 0 P.s) (hab : a ≤ b) :
      P.Q * (b - a) ≤ A * (P.r a + P.r b) := by
    obtain ⟨hD, hD₁, hD₂⟩ := B.pulse_weighted_field ha.1 hab (hb.2.trans hsT)
    exact P.radial_duration_bound (hsT.trans B.hT_le_one) hab ha hb hη hM hDmax
      henergy hu hr hsmall hD (fun t _ => B.hD0_nn t) hD₁ hD₂
      (fun t ht => hE t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩)
  intro t ht
  have hlen : P.Q * |t - τ| ≤ A * (P.r τ + P.r t) := by
    rcases le_total τ t with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact hbound τ t hτ ht h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub, add_comm]
      exact hbound t τ ht hτ h
  have hmin' := hmin t ht
  have hp := (P.r_pos hτ).le
  have hmul : P.Q * |t - τ| ≤ 2 * A * P.r t := by
    refine hlen.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hmin' hA]
  refine ⟨?_, ?_⟩
  · rw [inv_mul_eq_div, div_le_iff₀]
    · linarith only [hmin', hmul]
    · linarith
  · have hQ := P.hQ
    have hspeed (u : ℝ) (hu' : u ∈ uIoc τ t) : ‖P.v u‖ ≤ (M + P.ε₀) * P.Q := by
      have hu'' := uIcc_subset_Icc hτ ht (uIoc_subset_uIcc hu')
      rw [P.hv_eq u hu'']
      exact (norm_add_le ..).trans (by linarith [hu u hu'', P.hg_le u hu''])
    have hdisp : ‖P.y t - P.y τ‖ ≤ (M + P.ε₀) * P.Q * |t - τ| := by
      rw [P.hy_int τ hτ t ht]
      exact intervalIntegral.norm_integral_le_of_norm_le_const hspeed
    have hr₁ : P.r t ≤ P.r τ + ‖P.y t - P.y τ‖ := by
      simpa only [IsolatedPair.r, add_sub_cancel] using norm_add_le (P.y τ) (P.y t - P.y τ)
    exact (hr₁.trans (add_le_add le_rfl hdisp)).trans (by
      calc
        P.r τ + ((M + P.ε₀) * P.Q * |t - τ|) =
            1 * P.r τ + (M + P.ε₀) * (P.Q * |t - τ|) := by ring
        _ ≤ max 1 (M + P.ε₀) * P.r τ + max 1 (M + P.ε₀) * (P.Q * |t - τ|) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) hp)
            (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
        _ = _ := by ring)


set_option maxHeartbeats 1500000 in
/-- Absorb the impulse error in the two-sided energy estimate. The two
selected times are a witness for the reference speed and a maximizer of the
speed scale. The conclusion is uniform over the prefix. -/
theorem IsolatedPair.energy_comparison_of_reference
    (P : IsolatedPair) (hs₁ : P.s ≤ 1) {U C t₀ tm : ℝ}
    (hU : 0 ≤ U) (hC : 1 ≤ C) (hε : P.ε₀ ≤ 1)
    (ht₀ : t₀ ∈ Icc 0 P.s) (htm : tm ∈ Icc 0 P.s)
    (hI : ∫ t in (0 : ℝ)..P.s, (P.N * P.r t ^ 2)⁻¹ ≤ C * U)
    (hlo : P.Q ^ 2 ≤ C * P.energyH t₀) (hhi : P.energyH t₀ ≤ C * P.Q ^ 2)
    (hmax : U ^ 2 ≤ C * (P.energyH tm + (P.ε₀ * P.Q) ^ 2)) :
    let G := Real.exp (3 + P.D₀)
    let K := 1 + C * ((C + 2) * G + 1) + 2 * C ^ 2 * G
    let F := 2 + 2 * C * K
    U ≤ K * P.Q ∧
      (∀ t ∈ Icc 0 P.s, P.energyH t ≤ (C + F) * G * P.Q ^ 2) ∧
      (P.ε₀ * F * (2 * C * G) ≤ 1 →
        ∀ t ∈ Icc 0 P.s, P.Q ^ 2 / (2 * C * G) ≤ P.energyH t) := by
  dsimp only
  let G := Real.exp (3 + P.D₀)
  let A := C * ((C + 2) * G + 1)
  let B := 2 * C ^ 2 * G
  let K := 1 + A + B
  let F := 2 + 2 * C * K
  have hG : 0 < G := Real.exp_pos _
  have hQ := P.hQ
  have hC0 : 0 ≤ C := by linarith
  have hε0 := P.hε₀
  have hK : 1 ≤ K := by dsimp [K, A, B]; nlinarith [sq_nonneg C]
  have hF : 0 ≤ F := by dsimp [F]; nlinarith
  have hG' : Real.exp ((3 + P.D₀) * P.s) ≤ G := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ 3 + P.D₀ by linarith [P.hD₀]) (sub_nonneg.mpr hs₁)]
  have henergy (a b : ℝ) (ha : a ∈ Icc 0 P.s) (hb : b ∈ Icc 0 P.s) :
      P.energyH b ≤ (P.energyH a + 2 * (P.ε₀ * P.Q) ^ 2 + 2 * (P.ε₀ * P.Q) * (C * U)) * G := by
    refine (P.lemma_2_3_pulse_energy hI ha hb).trans
      (mul_le_mul ?_ hG' (Real.exp_pos _).le ?_)
    · have hh := mul_le_mul_of_nonneg_right hs₁ (show 0 ≤ 2 * (P.ε₀ * P.Q) ^ 2 by positivity)
      linarith only [hh]
    · have := P.energyH_pos ha
      positivity
  have hεQ : (P.ε₀ * P.Q) ^ 2 ≤ P.Q ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by simpa using mul_le_mul_of_nonneg_right hε hQ.le) 2
  have hεQU : P.ε₀ * P.Q * U ≤ P.Q * U := by
    have h1 := mul_le_mul_of_nonneg_right hε (mul_nonneg hQ.le hU)
    linarith only [h1]
  have hUquad : U ^ 2 ≤ A * P.Q ^ 2 + B * P.Q * U := by
    have hH := mul_le_mul_of_nonneg_left hhi hG.le
    have hE := mul_le_mul_of_nonneg_left hεQ hG.le
    have hI' := mul_le_mul_of_nonneg_left hεQU (mul_nonneg hC0 hG.le)
    have hm := mul_le_mul_of_nonneg_left hεQ hC0
    have hEtm : P.energyH tm ≤ (C * P.Q ^ 2 + 2 * P.Q ^ 2 + 2 * P.Q * (C * U)) * G := by
      linarith only [henergy t₀ tm ht₀ htm, hH, hE, hI']
    have haux := mul_le_mul_of_nonneg_left hEtm hC0
    dsimp [A, B]
    linarith only [hmax, haux, hm]
  have hUK : U ≤ K * P.Q := by
    by_contra! hbad
    have hQU : P.Q ≤ U := (by simpa using mul_le_mul_of_nonneg_right hK hQ.le : P.Q ≤ K * P.Q).trans hbad.le
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hh := mul_le_mul_of_nonneg_left hQU (mul_nonneg hA hQ.le)
    have hlt := mul_lt_mul_of_pos_right hbad (hQ.trans_le hQU)
    dsimp [K] at hlt
    nlinarith only [hUquad, hh, hlt, mul_nonneg hQ.le hU]
  have hErr : 2 * (P.ε₀ * P.Q) ^ 2 + 2 * (P.ε₀ * P.Q) * (C * U) ≤
      P.ε₀ * F * P.Q ^ 2 := by
    have hεsq := mul_le_mul_of_nonneg_right hε (mul_nonneg hε0 (sq_nonneg P.Q))
    have hUi := mul_le_mul_of_nonneg_left hUK
      (show 0 ≤ 2 * (P.ε₀ * P.Q) * C by positivity)
    dsimp [F]
    linarith only [hεsq, hUi]
  refine ⟨hUK, ?_, ?_⟩
  · intro t ht
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hhi hErr) hG.le
    have h2 := mul_le_mul_of_nonneg_right hε (mul_nonneg hF (mul_nonneg (sq_nonneg P.Q) hG.le))
    linarith only [henergy t₀ t ht₀ ht, h1, h2]
  · intro hεF t ht
    have h1 := mul_le_mul_of_nonneg_left (henergy t t₀ ht ht₀) hC0
    have h2 := mul_le_mul_of_nonneg_left hErr (mul_nonneg hC0 hG.le)
    have h3 := mul_le_mul_of_nonneg_right hεF (sq_nonneg P.Q)
    apply (div_le_iff₀ (by positivity : 0 < 2 * C * G)).2
    linarith only [hlo, h1, h2, h3]


noncomputable def IsolatedPair.rawPhaseScale (P : IsolatedPair) (t : ℝ) : ℝ :=
  P.r t + ‖P.v t‖ + (Real.sqrt (P.N * P.r t))⁻¹

/-- The clipped speed scale in the encounter lemma. -/
noncomputable def IsolatedPair.phaseScale (P : IsolatedPair) (t : ℝ) : ℝ :=
  min 1 (P.rawPhaseScale t)

private theorem pulse_inverse_sqrt_sq (P : IsolatedPair) {t : ℝ} (ht : t ∈ Icc 0 P.s) :
    ((Real.sqrt (P.N * P.r t))⁻¹) ^ 2 = (P.N * P.r t)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (mul_nonneg P.hN.le (P.r_pos ht).le)]

/-- The physical speed scale is controlled by the effective energy and the
velocity correction. -/
theorem IsolatedPair.phaseScale_sq_le_energy (P : IsolatedPair) {t : ℝ} (ht : t ∈ Icc 0 P.s) :
    P.phaseScale t ^ 2 ≤ 12 * P.energyH t + 6 * (P.ε₀ * P.Q) ^ 2 := by
  have hR := (P.r_pos ht).le
  have hS : 0 ≤ (Real.sqrt (P.N * P.r t))⁻¹ := by positivity
  have hraw : 0 ≤ P.rawPhaseScale t := by dsimp [IsolatedPair.rawPhaseScale]; positivity
  have hq : 0 ≤ P.phaseScale t := le_min zero_le_one hraw
  have hq' : P.phaseScale t ≤ P.rawPhaseScale t := min_le_right ..
  have hεQ : 0 ≤ P.ε₀ * P.Q := mul_nonneg P.hε₀ P.hQ.le
  have hv : ‖P.v t‖ ≤ ‖P.u t‖ + P.ε₀ * P.Q := by
    rw [P.hv_eq t ht]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (P.hg_le t ht))
  have hv₂ := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hq₂ := pow_le_pow_left₀ hq hq' 2
  have hs := pulse_inverse_sqrt_sq P ht
  dsimp [IsolatedPair.rawPhaseScale] at hq₂
  unfold IsolatedPair.energyH
  have hi : 0 ≤ (P.N * P.r t)⁻¹ := inv_nonneg.mpr (mul_nonneg P.hN.le hR)
  simp only [div_eq_mul_inv]
  nlinarith only [hq₂, hv₂, hs, hi, sq_nonneg (‖P.u t‖ - P.ε₀ * P.Q),
    sq_nonneg (P.r t - ‖P.v t‖), sq_nonneg (P.r t - (Real.sqrt (P.N * P.r t))⁻¹),
    sq_nonneg (‖P.v t‖ - (Real.sqrt (P.N * P.r t))⁻¹)]

/-- At the reference hit, the clipped speed scale gives both effective
energy bounds, using the uniform raw-phase bound of the physical pair. -/
theorem IsolatedPair.reference_energy_bounds (P : IsolatedPair) {t R : ℝ}
    (ht : t ∈ Icc 0 P.s) (hR : 1 ≤ R) (hraw : P.rawPhaseScale t ≤ R)
    (hq : P.phaseScale t = P.Q) (hε : P.ε₀ ≤ 1 / 4) :
    P.Q ^ 2 ≤ 24 * P.energyH t ∧ P.energyH t ≤ 4 * (R + 1) ^ 2 * P.Q ^ 2 := by
  have hεQ : 0 ≤ P.ε₀ * P.Q := mul_nonneg P.hε₀ P.hQ.le
  have hεQ' : P.ε₀ * P.Q ≤ P.Q / 4 := by
    linarith only [mul_le_mul_of_nonneg_right hε P.hQ.le]
  have hlo := P.phaseScale_sq_le_energy ht
  rw [hq] at hlo
  refine ⟨by nlinarith only [hlo, pow_le_pow_left₀ hεQ hεQ' 2, sq_nonneg P.Q], ?_⟩
  have hraw' : P.rawPhaseScale t ≤ R * P.Q := by
    rw [← hq]
    by_cases h : P.rawPhaseScale t ≤ 1
    · rw [IsolatedPair.phaseScale, min_eq_right h]
      have h₀ : 0 ≤ P.rawPhaseScale t := by dsimp [IsolatedPair.rawPhaseScale]; positivity [P.r_pos ht]
      exact le_mul_of_one_le_left h₀ hR
    · rw [IsolatedPair.phaseScale, min_eq_left (le_of_not_ge h), mul_one]
      exact hraw
  have hR' := (P.r_pos ht).le
  have hS : 0 ≤ (Real.sqrt (P.N * P.r t))⁻¹ := by positivity
  dsimp [IsolatedPair.rawPhaseScale] at hraw'
  have hr : P.r t ≤ R * P.Q := by linarith [norm_nonneg (P.v t)]
  have hv : ‖P.v t‖ ≤ R * P.Q := by linarith
  have hs : (Real.sqrt (P.N * P.r t))⁻¹ ≤ R * P.Q := by linarith [norm_nonneg (P.v t)]
  have hu : ‖P.u t‖ ≤ (R + 1) * P.Q := by
    have heq : P.u t = P.v t - P.g t := by rw [P.hv_eq t ht, add_sub_cancel_right]
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith only [hv, P.hg_le t ht, hεQ', P.hQ])
  have hs₂ := pow_le_pow_left₀ hS hs 2
  rw [pulse_inverse_sqrt_sq P ht] at hs₂
  unfold IsolatedPair.energyH
  simp only [div_eq_mul_inv]
  have hR2 : (R * P.Q) ^ 2 ≤ ((R + 1) * P.Q) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hR) P.hQ.le) (by linarith [P.hQ]) 2
  nlinarith only [hs₂, pow_le_pow_left₀ hR' hr 2,
    pow_le_pow_left₀ (norm_nonneg _) hu 2, hR2, sq_nonneg ((R + 1) * P.Q)]

end CoulombR3.Section2
