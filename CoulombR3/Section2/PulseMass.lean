import CoulombR3.Section2.PulseMeasure
import CoulombR3.Section2.PulseProfileTime
import CoulombR3.Section2.PulseMain

/-! Mass, density and tail estimates for the actual encounter measures. -/

open Set MeasureTheory
open scoped BigOperators ENNReal Interval

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- The radial and speed comparison supplied by the isolated-pair dynamics. -/
structure PulseProfile {k : ℕ} (P : GroupSystem k) (i j : Fin k) where
  tau : ℝ
  Q : ℝ
  c : ℝ
  C : ℝ
  Cq : ℝ
  htau : tau ∈ Icc 0 P.t₁
  hQ : 0 < Q
  hQ1 : Q ≤ 1
  hc : 0 < c
  hC : 0 < C
  hCq : 1 ≤ Cq
  h0 : P.t₀ = 0
  hsim : P.sim i j
  hsep : ∀ t ∈ Icc 0 P.t₁, 0 < P.r i j t
  hr : ∀ t ∈ Icc 0 P.t₁,
    c * (P.r i j tau + Q * |t - tau|) ≤ P.r i j t ∧
      P.r i j t ≤ C * (P.r i j tau + Q * |t - tau|)
  hq : ∀ t ∈ Icc 0 P.t₁, Q / Cq ≤ P.qScale i j t ∧ P.qScale i j t ≤ Cq * Q

namespace PulseProfile

variable {k : ℕ} {P : GroupSystem k} {i j : Fin k} (F : PulseProfile P i j)

noncomputable def p : ℝ := P.r i j F.tau
noncomputable def h : ℝ := F.p / F.Q
noncomputable def Dscale : ℝ := (P.N * F.p ^ 2 * F.Q)⁻¹
noncomputable def Wscale : ℝ := pulseAmp P.N F.p F.Q
noncomputable def logFactor : ℝ := (1 + |Real.log F.Q|) ^ 2
noncomputable def qFactor : ℝ := F.Cq * (1 + Real.log F.Cq) ^ 2

theorem p_pos : 0 < F.p := F.hsep F.tau F.htau
theorem h_pos : 0 < F.h := div_pos F.p_pos F.hQ
theorem Dscale_pos : 0 < F.Dscale := by
  unfold Dscale; exact inv_pos.mpr (mul_pos (mul_pos P.hN (pow_pos F.p_pos _)) F.hQ)
theorem Wscale_pos : 0 < F.Wscale := by
  unfold Wscale pulseAmp; positivity [P.hN, F.p_pos, F.hQ]

theorem Dscale_eq : F.Dscale = F.Q * F.Wscale := by
  have hN := P.hN.ne'
  have hp := F.p_pos.ne'
  have hQ := F.hQ.ne'
  unfold Dscale Wscale pulseAmp
  field_simp

include F in
theorem r_cont : ContinuousOn (P.r i j) (Icc 0 P.t₁) := by
  exact (((P.hx_cont i).sub (P.hx_cont j)).norm).mono (by rw [F.h0])

include F in
theorem cubic_cont : ContinuousOn (fun t => (P.N * P.r i j t ^ 3)⁻¹) (Icc 0 P.t₁) :=
  (continuousOn_const.mul (F.r_cont.pow 3)).inv₀
    fun t ht => (mul_pos P.hN (pow_pos (F.hsep t ht) _)).ne'

include F in
theorem cubic_integrable : IntegrableOn (fun t => (P.N * P.r i j t ^ 3)⁻¹) (Icc 0 P.t₁) :=
  F.cubic_cont.integrableOn_compact isCompact_Icc

include F in
theorem cubic_nonneg (t : ℝ) (ht : t ∈ Icc 0 P.t₁) : 0 ≤ (P.N * P.r i j t ^ 3)⁻¹ := by
  have := P.hN
  have := F.hsep t ht
  positivity

theorem D_int_eq (_F : PulseProfile P i j) :
    P.D_int i j (Icc 0 P.t₁) = ∫ t in Icc (0 : ℝ) P.t₁, (P.N * P.r i j t ^ 3)⁻¹ := by
  simp only [GroupSystem.D_int, mul_inv, integral_const_mul]

/-- The future singular mass decays quadratically outside a rescaled
window. The centre is allowed to be a boundary point of the prefix. -/
theorem cubic_tail {M : ℝ} (hM : 0 ≤ M) :
    (∫ t in (Icc (0 : ℝ) P.t₁ ∩ {t | M * F.h ≤ |t - F.tau|}), (P.N * P.r i j t ^ 3)⁻¹) ≤
      (F.c ^ 3)⁻¹ * F.Dscale * ((1 + M) ^ 2)⁻¹ := by
  have hp := F.p_pos
  have hh := F.h_pos
  have hQ := F.hQ
  have hc := F.hc
  have hN := P.hN
  have h := pulse_time_tail_of_dominated hp hQ F.htau
    (mul_nonneg hM hh.le) (K := (P.N * F.c ^ 3)⁻¹) (by positivity)
    F.cubic_integrable (fun t ht => by
      have hr := (F.hr t ht).1
      have hc' : 0 < F.c * (F.p + F.Q * |t - F.tau|) := by positivity
      have hinv := inv_anti₀ (mul_pos hN (pow_pos hc' 3))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc'.le hr 3) hN.le)
      simpa only [mul_pow, mul_assoc, mul_inv] using hinv)
  refine h.trans_eq ?_
  have heq : F.p + F.Q * (M * F.h) = F.p * (1 + M) := by
    unfold PulseProfile.h
    field_simp
  rw [heq]
  unfold Dscale
  simp only [mul_pow, mul_inv]
  ring

theorem D_int_upper : P.D_int i j (Icc 0 P.t₁) ≤ (F.c ^ 3)⁻¹ * F.Dscale := by
  simpa only [F.D_int_eq, zero_mul, abs_nonneg, ofPred_true, inter_univ, add_zero,
    one_pow, inv_one, mul_one] using F.cubic_tail (M := 0) le_rfl

/-- If the positive-time prefix is at least one width, its central window
already carries a fixed fraction of the singular mass scale. -/
theorem D_int_lower_of_width (hs : F.h ≤ P.t₁) :
    (8 * F.C ^ 3)⁻¹ * F.Dscale ≤ P.D_int i j (Icc 0 P.t₁) := by
  have hp := F.p_pos
  have hQ := F.hQ
  have hC := F.hC
  have hN := P.hN
  have h := pulse_central_mass F.h_pos F.htau hs F.cubic_integrable F.cubic_nonneg
    (K := (P.N * (2 * F.C * F.p) ^ 3)⁻¹) (fun t ht hdist => by
      have he : F.Q * F.h = F.p := by unfold PulseProfile.h; field_simp
      have hmul := mul_le_mul_of_nonneg_left hdist hQ.le
      have hr : P.r i j t ≤ F.C * (F.p + F.Q * |t - F.tau|) := (F.hr t ht).2
      have hr' : P.r i j t ≤ 2 * F.C * F.p := by
        linarith only [hr, mul_le_mul_of_nonneg_left hmul hC.le, congrArg (F.C * ·) he]
      exact inv_anti₀ (mul_pos hN (pow_pos (F.hsep t ht) 3))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (F.hsep t ht).le hr' 3) hN.le))
  rw [F.D_int_eq]
  refine h.trans_eq' ?_
  unfold PulseProfile.h Dscale
  field_simp
  ring

/-- The actual singular measure has total mass comparable to `Q A_e`,
including prefixes shorter than one width. -/
theorem DStar_mass {Tbar : ℝ} (hTbar : 0 < Tbar) :
    min ((8 * F.C ^ 3)⁻¹) ((4 * F.C ^ 2 * F.Cq)⁻¹) * F.Dscale ≤
        (P.pulseDStarMeasure i j Tbar).real univ ∧
      (P.pulseDStarMeasure i j Tbar).real univ ≤
        ((F.c ^ 2)⁻¹ * F.Cq + (F.c ^ 3)⁻¹) * F.Dscale := by
  have hp := F.p_pos
  have hc := F.hc
  have hC := F.hC
  have hQ := F.hQ
  have hCq : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  have hN := P.hN
  have hs : 0 ≤ P.t₁ := F.htau.1.trans F.htau.2
  have h0 : (0 : ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl, hs⟩
  have hq0 := P.qScale_pos_of_r_pos (F.hsep 0 h0)
  let init := (P.N * P.r i j 0 ^ 2 * P.qScale i j 0)⁻¹
  rw [P.pulseDStarMeasure_real_univ i j F.h0 F.hsep hTbar]
  change _ ≤ init + _ ∧ init + _ ≤ _
  have hinit : 0 ≤ init := by dsimp [init]; positivity
  have hD : 0 ≤ P.D_int i j (Icc 0 P.t₁) := by
    rw [F.D_int_eq]
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Icc).mono F.cubic_nonneg)
  have hinit_upper : init ≤ (F.c ^ 2)⁻¹ * F.Cq * F.Dscale := by
    have hr : F.c * F.p ≤ P.r i j 0 := by
      have hh := mul_nonneg hc.le (mul_nonneg hQ.le (abs_nonneg ((0 : ℝ) - F.tau)))
      have hrad : F.c * (F.p + F.Q * |0 - F.tau|) ≤ P.r i j 0 := (F.hr 0 h0).1
      linarith only [hrad, hh]
    have H :
        P.N * (F.c * F.p) ^ 2 * (F.Q / F.Cq) ≤ P.N * P.r i j 0 ^ 2 * P.qScale i j 0 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) hN.le)
        (F.hq 0 h0).1 (by positivity) (by positivity)
    refine (inv_anti₀ (by positivity) H).trans_eq ?_
    unfold Dscale
    field_simp
  refine ⟨?_, (add_le_add hinit_upper F.D_int_upper).trans_eq (by ring)⟩
  by_cases hh : F.h ≤ P.t₁
  · exact ((mul_le_mul_of_nonneg_right (min_le_left ..) F.Dscale_pos.le).trans
        (F.D_int_lower_of_width hh)).trans (le_add_of_nonneg_left hinit)
  · have hτ : F.tau ≤ F.h := F.htau.2.trans (le_of_not_ge hh)
    have he : F.Q * F.h = F.p := by unfold PulseProfile.h; field_simp
    have hτ' : F.Q * F.tau ≤ F.p := he ▸ mul_le_mul_of_nonneg_left hτ hQ.le
    have hr : P.r i j 0 ≤ F.C * (F.p + F.Q * |0 - F.tau|) := (F.hr 0 h0).2
    rw [zero_sub, abs_neg, abs_of_nonneg F.htau.1] at hr
    have hr' : P.r i j 0 ≤ 2 * F.C * F.p := by
      linarith only [hr, mul_le_mul_of_nonneg_left hτ' hC.le]
    have H :
        P.N * P.r i j 0 ^ 2 * P.qScale i j 0 ≤ P.N * (2 * F.C * F.p) ^ 2 * (F.Cq * F.Q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (F.hsep 0 h0).le hr' 2) hN.le)
        (F.hq 0 h0).2 hq0.le (by positivity)
    have hlow : (4 * F.C ^ 2 * F.Cq)⁻¹ * F.Dscale ≤ init := by
      have hr0 := F.hsep 0 h0
      refine (inv_anti₀ (by positivity) H).trans_eq' ?_
      unfold Dscale
      field_simp; ring
    exact ((mul_le_mul_of_nonneg_right (min_le_right ..) F.Dscale_pos.le).trans hlow).trans
      (le_add_of_nonneg_right hD)


private theorem pulse_log_ratio_le {x y K : ℝ} (hx : 0 < x) (hy : 0 < y) (hK : 1 ≤ K)
    (hxy : x ≤ K * y) (hyx : y ≤ K * x) :
    (1 + |Real.log x|) ^ 2 / x ≤
      (K * (1 + Real.log K) ^ 2) * ((1 + |Real.log y|) ^ 2 / y) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hlogK := Real.log_nonneg hK
  have hxy' := Real.log_le_log hx hxy
  have hyx' := Real.log_le_log hy hyx
  rw [Real.log_mul hK0.ne' hy.ne'] at hxy'
  rw [Real.log_mul hK0.ne' hx.ne'] at hyx'
  have hab : |Real.log x - Real.log y| ≤ Real.log K := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum := abs_add_le (Real.log x - Real.log y) (Real.log y)
  rw [sub_add_cancel] at hsum
  have h : 1 + |Real.log x| ≤ (1 + Real.log K) * (1 + |Real.log y|) := by
    linarith only [hab, hsum, mul_nonneg hlogK (abs_nonneg (Real.log y))]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |Real.log x|) h 2
  have hden : x⁻¹ ≤ K * y⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hy).2
    have hh := mul_le_mul_of_nonneg_right hyx (inv_nonneg.mpr hx.le)
    rwa [mul_assoc, mul_inv_cancel₀ hx.ne', mul_one, mul_comm y] at hh
  calc
    _ = (1 + |Real.log x|) ^ 2 * x⁻¹ := div_eq_mul_inv _ _
    _ ≤ ((1 + Real.log K) * (1 + |Real.log y|)) ^ 2 * (K * y⁻¹) :=
      mul_le_mul hsq hden (inv_nonneg.mpr hx.le) (sq_nonneg _)
    _ = _ := by simp only [div_eq_mul_inv, mul_pow]; ring

/-- The positive-time singular component of the unnormalized weight. -/
noncomputable def singularDensity (_ : PulseProfile P i j) (t : ℝ) : ℝ :=
  P.N⁻¹ * ((1 + |Real.log (P.qScale i j t)|) ^ 2 /
    (P.r i j t ^ 3 * P.qScale i j t))

theorem singular_eq (t : ℝ) :
    F.singularDensity t =
      ((1 + |Real.log (P.qScale i j t)|) ^ 2 / P.qScale i j t) *
        (P.N * P.r i j t ^ 3)⁻¹ := by
  simp only [singularDensity, div_eq_mul_inv, mul_inv]
  ring

theorem singular_cont : ContinuousOn F.singularDensity (Icc 0 P.t₁) :=
  continuousOn_const.mul (P.continuousOn_W_integrand F.h0 F.hsim F.hsep)

theorem singular_integrable : IntegrableOn F.singularDensity (Icc 0 P.t₁) :=
  F.singular_cont.integrableOn_compact isCompact_Icc

theorem singular_int_eq {J : Set ℝ} :
    (∫ t in J, F.singularDensity t) = P.W_int i j J := by
  unfold singularDensity GroupSystem.W_int
  rw [integral_const_mul]

theorem qFactor_pos : 0 < F.qFactor := by
  have h := zero_lt_one.trans_le F.hCq
  have hl := Real.log_nonneg F.hCq
  unfold qFactor
  positivity

theorem logFactor_pos : 0 < F.logFactor := by
  unfold logFactor
  positivity

theorem singular_density_compare (t : ℝ) (ht : t ∈ Icc 0 P.t₁) :
    (F.logFactor / F.Q / F.qFactor) * (P.N * P.r i j t ^ 3)⁻¹ ≤ F.singularDensity t ∧
      F.singularDensity t ≤ (F.qFactor * (F.logFactor / F.Q)) * (P.N * P.r i j t ^ 3)⁻¹ := by
  have hq := P.qScale_pos_of_r_pos (F.hsep t ht)
  have hK := zero_lt_one.trans_le F.hCq
  have hQ := F.hQ
  have hq' := F.hq t ht
  have hlo := (div_le_iff₀ hK).mp hq'.1
  rw [mul_comm] at hlo
  have hh := pulse_log_ratio_le hq hQ F.hCq hq'.2 hlo
  have hl := pulse_log_ratio_le hQ hq F.hCq hlo hq'.2
  rw [F.singular_eq]
  refine ⟨mul_le_mul_of_nonneg_right ?_ (F.cubic_nonneg t ht),
    mul_le_mul_of_nonneg_right hh (F.cubic_nonneg t ht)⟩
  apply (div_le_iff₀ F.qFactor_pos).2
  exact hl.trans_eq (mul_comm _ _)

theorem singular_density_nonneg (t : ℝ) (ht : t ∈ Icc 0 P.t₁) : 0 ≤ F.singularDensity t :=
  (mul_nonneg (by positivity [F.logFactor_pos, F.hQ, F.qFactor_pos]) (F.cubic_nonneg t ht)).trans
    (F.singular_density_compare t ht).1

theorem singular_compare_on (E : Set ℝ) (hE : MeasurableSet E) (hsub : E ⊆ Icc 0 P.t₁) :
    (F.logFactor / F.Q / F.qFactor) * (∫ t in E, (P.N * P.r i j t ^ 3)⁻¹) ≤
        ∫ t in E, F.singularDensity t ∧
      (∫ t in E, F.singularDensity t) ≤
        (F.qFactor * (F.logFactor / F.Q)) * ∫ t in E, (P.N * P.r i j t ^ 3)⁻¹ := by
  have hc := F.cubic_integrable.mono_set hsub
  have hw := F.singular_integrable.mono_set hsub
  constructor
  · rw [← integral_const_mul]
    exact setIntegral_mono_on (hc.const_mul _) hw hE
      fun t ht => (F.singular_density_compare t (hsub ht)).1
  · rw [← integral_const_mul]
    exact setIntegral_mono_on hw (hc.const_mul _) hE
      fun t ht => (F.singular_density_compare t (hsub ht)).2

theorem W_int_upper :
    P.W_int i j (Icc 0 P.t₁) ≤ F.qFactor * (F.c ^ 3)⁻¹ * F.logFactor * F.Wscale := by
  rw [← F.singular_int_eq]
  have h := (F.singular_compare_on _ measurableSet_Icc Subset.rfl).2
  rw [← F.D_int_eq] at h
  refine (h.trans (mul_le_mul_of_nonneg_left F.D_int_upper
    (by positivity [F.qFactor_pos, F.logFactor_pos, F.hQ]))).trans_eq ?_
  rw [F.Dscale_eq]
  have hQ := F.hQ.ne'
  field_simp

theorem W_int_lower_of_width (hs : F.h ≤ P.t₁) :
    ((8 * F.C ^ 3) * F.qFactor)⁻¹ * F.logFactor * F.Wscale ≤ P.W_int i j (Icc 0 P.t₁) := by
  rw [← F.singular_int_eq]
  have h := (F.singular_compare_on _ measurableSet_Icc Subset.rfl).1
  rw [← F.D_int_eq] at h
  refine ((mul_le_mul_of_nonneg_left (F.D_int_lower_of_width hs)
    (by positivity [F.logFactor_pos, F.hQ, F.qFactor_pos])).trans h).trans_eq' ?_
  rw [F.Dscale_eq]
  have hQ := F.hQ.ne'
  field_simp

theorem singular_tail {M : ℝ} (hM : 0 ≤ M) :
    (∫ t in (Icc (0 : ℝ) P.t₁ ∩ {t | M * F.h ≤ |t - F.tau|}), F.singularDensity t) ≤
      (F.qFactor * (F.c ^ 3)⁻¹ * F.logFactor * F.Wscale) * ((1 + M) ^ 2)⁻¹ := by
  let E := Icc (0 : ℝ) P.t₁ ∩ {t | M * F.h ≤ |t - F.tau|}
  have hE : MeasurableSet E := measurableSet_Icc.inter
    (measurableSet_le measurable_const (continuous_id.sub continuous_const).abs.measurable)
  have h := (F.singular_compare_on E hE inter_subset_left).2
  refine (h.trans (mul_le_mul_of_nonneg_left (F.cubic_tail hM)
    (by positivity [F.qFactor_pos, F.logFactor_pos, F.hQ]))).trans_eq ?_
  rw [F.Dscale_eq]
  have hQ := F.hQ.ne'
  field_simp


/-- Initial contribution to the unnormalized weight. -/
noncomputable def initialWeight (_ : PulseProfile P i j) : ℝ :=
  (P.N * P.r i j 0 ^ 2 * P.qScale i j 0 ^ 2)⁻¹

theorem initialWeight_nonneg : 0 ≤ F.initialWeight := by
  unfold initialWeight
  positivity [P.hN]

theorem initialWeight_decay :
    F.initialWeight ≤ (F.Cq / F.c) ^ 2 * F.Wscale * ((1 + F.tau / F.h) ^ 2)⁻¹ := by
  have ha := F.htau.1
  have h0 : (0 : ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl, ha.trans F.htau.2⟩
  have hp := F.p_pos
  have hQ := F.hQ
  have hh := F.h_pos
  have hc := F.hc
  have hK : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  have hN := P.hN
  have hr : F.c * (F.p + F.Q * F.tau) ≤ P.r i j 0 := by
    simpa only [PulseProfile.p, zero_sub, abs_neg, abs_of_nonneg ha] using (F.hr 0 h0).1
  have hq := (F.hq 0 h0).1
  have H : P.N * (F.c * (F.p + F.Q * F.tau)) ^ 2 * (F.Q / F.Cq) ^ 2 ≤
      P.N * P.r i j 0 ^ 2 * P.qScale i j 0 ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) hN.le)
      (pow_le_pow_left₀ (by positivity) hq 2) (by positivity) (by positivity)
  have he : F.p + F.Q * F.tau = F.p * (1 + F.tau / F.h) := by
    unfold PulseProfile.h
    field_simp
  refine (inv_anti₀ (by positivity) H).trans_eq ?_
  unfold Wscale pulseAmp
  rw [he]
  field_simp

theorem initialWeight_lower_of_short (hs : P.t₁ ≤ F.h) :
    (4 * F.C ^ 2 * F.Cq ^ 2)⁻¹ * F.Wscale ≤ F.initialWeight := by
  have ha := F.htau.1
  have h0 : (0 : ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl, ha.trans F.htau.2⟩
  have hp := F.p_pos
  have hQ := F.hQ
  have hC := F.hC
  have hN := P.hN
  have hK : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  have hq0 := P.qScale_pos_of_r_pos (F.hsep 0 h0)
  have hr : P.r i j 0 ≤ F.C * (F.p + F.Q * F.tau) := by
    simpa only [PulseProfile.p, zero_sub, abs_neg, abs_of_nonneg ha] using (F.hr 0 h0).2
  have hh : F.Q * F.h = F.p := by unfold PulseProfile.h; field_simp
  have hstep := mul_le_mul_of_nonneg_left (F.htau.2.trans hs) hQ.le
  have hR : P.r i j 0 ≤ 2 * F.C * F.p := by
    rw [hh] at hstep
    linarith only [hr, mul_le_mul_of_nonneg_left hstep hC.le]
  have H : P.N * P.r i j 0 ^ 2 * P.qScale i j 0 ^ 2 ≤
      P.N * (2 * F.C * F.p) ^ 2 * (F.Cq * F.Q) ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (F.hsep 0 h0).le hR 2) hN.le)
      (pow_le_pow_left₀ hq0.le (F.hq 0 h0).2 2) (by positivity) (by positivity)
  refine (inv_anti₀ (by positivity [F.hsep 0 h0]) H).trans_eq' ?_
  unfold Wscale pulseAmp
  field_simp
  ring

/-- Impulse and first moment on the full physical prefix. -/
theorem impulse_moment :
    P.I_int i j (Icc 0 P.t₁) ≤ (2 / F.c ^ 2) * pulseTheta P.N F.p F.Q * F.Q ∧
      (∫ t in Icc (0 : ℝ) P.t₁, |t - F.tau| / (P.N * P.r i j t ^ 3)) ≤
        (F.c ^ 3)⁻¹ * pulseTheta P.N F.p F.Q := by
  have hs : 0 ≤ P.t₁ := F.htau.1.trans F.htau.2
  have h := IsolatedPair.lemma_2_3_pulse_integrals P.hN F.p_pos F.hQ F.hc hs F.htau F.r_cont
    (fun t ht => (F.hr t ht).1)
  rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at h
  simp only [GroupSystem.I_int, mul_inv, integral_const_mul, one_div] at h ⊢
  exact h

theorem impulse_upper :
    P.I_int i j (Icc 0 P.t₁) ≤ (2 / F.c ^ 2) * (F.p * F.Q) * F.Wscale := by
  refine F.impulse_moment.1.trans_eq ?_
  unfold pulseTheta Wscale pulseAmp
  have := P.hN.ne'
  have := F.p_pos.ne'
  have := F.hQ.ne'
  field_simp

theorem initialWeight_upper :
    F.initialWeight ≤ (F.Cq / F.c) ^ 2 * F.Wscale := by
  refine F.initialWeight_decay.trans ?_
  have hh := F.h_pos
  have hK : 0 ≤ (F.Cq / F.c) ^ 2 * F.Wscale :=
    mul_nonneg (sq_nonneg _) F.Wscale_pos.le
  have htau := F.htau.1
  have h : (1 : ℝ) ≤ (1 + F.tau / F.h) ^ 2 := one_le_pow₀ (by linarith [div_nonneg htau hh.le])
  exact mul_le_of_le_one_right hK ((inv_le_one₀ (by positivity)).2 h)

theorem logFactor_lower : 1 ≤ F.logFactor :=
  one_le_pow₀ (by linarith [abs_nonneg (Real.log F.Q)])

/-- A lower bound for the total weight that works on both short and long
prefixes. The short case uses the initial term. -/
theorem totalWeight_lower {T A₀ : ℝ} (hT : 0 < T) (hA₀ : 0 < A₀)
    (hN3 : 3 ≤ P.N) (hsT : P.t₁ ≤ T) :
    (A₀ * Real.log P.N)⁻¹ *
      (min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹) * F.Wscale)
        ≤ P.totalWeight i j T A₀ := by
  have hL := log_pos_of_three_le hN3
  have hfactor : 0 ≤ (A₀ * Real.log P.N)⁻¹ := by positivity
  have hI : 0 ≤ (blockLen T P.N)⁻¹ * P.I_int i j (Icc 0 P.t₁) :=
    mul_nonneg (inv_nonneg.mpr (blockLen_pos hT hN3).le) (P.I_int_nonneg i j _)
  have hW : 0 ≤ P.W_int i j (Icc 0 P.t₁) := by
    rw [← F.singular_int_eq]
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Icc).mono F.singular_density_nonneg)
  rw [P.pulseWeight_total_formula i j F.h0 F.hsim F.hsep hT hN3 hsT]
  apply mul_le_mul_of_nonneg_left _ hfactor
  change _ ≤ F.initialWeight + _ + _
  by_cases hs : F.h ≤ P.t₁
  · have hA : 0 ≤ ((8 * F.C ^ 3) * F.qFactor)⁻¹ * F.Wscale :=
      mul_nonneg (by positivity [F.hC, F.qFactor_pos]) F.Wscale_pos.le
    have h := mul_le_mul_of_nonneg_right F.logFactor_lower hA
    have hh : ((8 * F.C ^ 3) * F.qFactor)⁻¹ * F.Wscale ≤ P.W_int i j (Icc 0 P.t₁) :=
      (by simpa only [one_mul, mul_assoc, mul_comm, mul_left_comm] using
        h.trans (by simpa only [mul_assoc, mul_comm, mul_left_comm] using F.W_int_lower_of_width hs))
    exact (mul_le_mul_of_nonneg_right (min_le_right ..) F.Wscale_pos.le).trans
      (hh.trans (le_add_of_nonneg_left (add_nonneg F.initialWeight_nonneg hI)))
  · exact ((mul_le_mul_of_nonneg_right (min_le_left ..) F.Wscale_pos.le).trans
      (F.initialWeight_lower_of_short (le_of_not_ge hs))).trans
      (le_add_of_nonneg_right hI |>.trans (le_add_of_nonneg_right hW))

/-- The strict tail on the physical prefix is empty for short prefixes. On
long prefixes its singular mass is controlled by the central mass. -/
theorem singular_strict_tail_relative {M : ℝ} (hM : 1 ≤ M) :
    (∫ t in ({t | M * F.h < |t - F.tau|} ∩ Ioc 0 P.t₁), F.singularDensity t) ≤
      (F.qFactor * (F.c ^ 3)⁻¹ * ((8 * F.C ^ 3) * F.qFactor)) *
        (M ^ 2)⁻¹ * P.W_int i j (Icc 0 P.t₁) := by
  let E := {t | M * F.h < |t - F.tau|} ∩ Ioc 0 P.t₁
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hh := F.h_pos
  have hC := F.hC
  have hc := F.hc
  have hq := F.qFactor_pos
  have hK : 0 < (8 * F.C ^ 3) * F.qFactor := by positivity
  by_cases hs : F.h ≤ P.t₁
  · let E' := Icc (0 : ℝ) P.t₁ ∩ {t | M * F.h ≤ |t - F.tau|}
    have hEs : E ⊆ E' := fun t ht => ⟨Ioc_subset_Icc_self ht.2, le_of_lt (show M * F.h < |t - F.tau| from ht.1)⟩
    have hE' : MeasurableSet E' := measurableSet_Icc.inter
      (measurableSet_le measurable_const (continuous_id.sub continuous_const).abs.measurable)
    have hE's : E' ⊆ Icc 0 P.t₁ := inter_subset_left
    have hb := setIntegral_mono_set (F.singular_integrable.mono_set hE's)
      ((ae_restrict_mem hE').mono fun t ht => F.singular_density_nonneg t (hE's ht))
      hEs.eventuallySubset
    have hpow : ((1 + M) ^ 2)⁻¹ ≤ (M ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hM0) (pow_le_pow_left₀ hM0.le (by linarith) 2)
    have hL := F.logFactor_pos
    have hA := F.Wscale_pos
    have hw : F.logFactor * F.Wscale ≤ ((8 * F.C ^ 3) * F.qFactor) *
        P.W_int i j (Icc 0 P.t₁) := by
      have h := F.W_int_lower_of_width hs
      rwa [mul_assoc, inv_mul_eq_div, div_le_iff₀ hK, mul_comm (P.W_int i j _)] at h
    calc
      _ ≤ (F.qFactor * (F.c ^ 3)⁻¹ * F.logFactor * F.Wscale) * ((1 + M) ^ 2)⁻¹ :=
        hb.trans (F.singular_tail hM0.le)
      _ ≤ (F.qFactor * (F.c ^ 3)⁻¹ * F.logFactor * F.Wscale) * (M ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (F.qFactor * (F.c ^ 3)⁻¹ * (M ^ 2)⁻¹) * (F.logFactor * F.Wscale) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring)
  · have he : E = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have ht' := ht.2
      have ha := F.htau.1
      have hb := F.htau.2
      have htime : |t - F.tau| ≤ P.t₁ := abs_le.mpr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
      have hwidth : F.h ≤ M * F.h := by
        simpa using mul_le_mul_of_nonneg_right hM hh.le
      exact hs (hwidth.trans (ht.1.le.trans htime))
    change (∫ t in E, F.singularDensity t) ≤ _
    rw [he, setIntegral_empty]
    exact mul_nonneg (by positivity) (by
      rw [← F.singular_int_eq]
      exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Icc).mono F.singular_density_nonneg))

/-- A tail meeting the initial interval requires the initial phase to lie
far from the pulse centre, so its entire initial mass is already small. -/
theorem initial_strict_tail {Tbar M : ℝ} (hTbar : 0 < Tbar) (hM : 1 ≤ M) :
    F.initialWeight / P.pulseInitialWindow i j Tbar *
      volume.real ({t | M * F.h < |t - F.tau|} ∩ Icc (-P.pulseInitialWindow i j Tbar) 0) ≤
      ((F.Cq / F.c) ^ 2 * (1 + F.C * F.Cq) ^ 2) * (M ^ 2)⁻¹ * F.Wscale := by
  let b := P.pulseInitialWindow i j Tbar
  let E := {t | M * F.h < |t - F.tau|} ∩ Icc (-b) 0
  have ha := F.htau.1
  have h0 : (0 : ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl, ha.trans F.htau.2⟩
  have hq0 := P.qScale_pos_of_r_pos (F.hsep 0 h0)
  have hb : 0 < b := lt_min hTbar (div_pos (F.hsep 0 h0) hq0)
  have hC := F.hC
  have hc := F.hc
  have hCq : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  have hW := F.Wscale_pos
  have hh := F.h_pos
  have hM0 := zero_lt_one.trans_le hM
  have hD : 0 < 1 + F.tau / F.h := by positivity
  by_cases hE : E.Nonempty
  · obtain ⟨t, ht⟩ := hE
    have hr : P.r i j 0 ≤ F.C * (F.p + F.Q * F.tau) := by
      simpa only [PulseProfile.p, zero_sub, abs_neg, abs_of_nonneg ha] using (F.hr 0 h0).2
    have hq := (F.hq 0 h0).1
    have hQ := F.hQ
    have hp := F.p_pos
    have hbc : b ≤ F.C * F.Cq * (F.h + F.tau) := by
      refine (min_le_right ..).trans ((div_le_div₀ (by positivity : 0 ≤ F.C * (F.p + F.Q * F.tau)) hr (div_pos hQ hCq) hq).trans_eq ?_)
      unfold PulseProfile.h
      field_simp
    have ht' : M * F.h ≤ F.tau + b := by
      have hlt : M * F.h < |t - F.tau| := ht.1
      rw [abs_of_nonpos (sub_nonpos.mpr (ht.2.2.trans ha))] at hlt
      linarith only [hlt, ht.2.1]
    have hMp : M ≤ (1 + F.C * F.Cq) * (1 + F.tau / F.h) := by
      apply (le_div_iff₀ hh).2 ht' |>.trans
      apply (div_le_iff₀ hh).2
      have he : (1 + F.tau / F.h) * F.h = F.h + F.tau := by
        rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul]
      rw [mul_assoc, he]
      nlinarith only [hbc, hh.le]
    have hMp' := pow_le_pow_left₀ hM0.le hMp 2
    rw [mul_pow] at hMp'
    have hdec : ((1 + F.tau / F.h) ^ 2)⁻¹ ≤
        (1 + F.C * F.Cq) ^ 2 * (M ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by positivity)]
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hM0), one_mul]
      exact hMp'
    have hv : volume.real E ≤ b := by
      have he : volume (Icc (-b) 0) = ENNReal.ofReal b := by
        rw [Real.volume_Icc, sub_neg_eq_add, zero_add]
      have hne : volume (Icc (-b) 0) ≠ ⊤ := he ▸ ENNReal.ofReal_ne_top
      exact (ENNReal.toReal_mono hne (measure_mono inter_subset_right)).trans_eq
        (he ▸ ENNReal.toReal_ofReal hb.le)
    change F.initialWeight / b * volume.real E ≤ _
    calc
      _ ≤ F.initialWeight / b * b :=
        mul_le_mul_of_nonneg_left hv (div_nonneg F.initialWeight_nonneg hb.le)
      _ = F.initialWeight := div_mul_cancel₀ _ hb.ne'
      _ ≤ _ := (F.initialWeight_decay.trans (mul_le_mul_of_nonneg_left hdec
        (by positivity))).trans_eq (by ring)
  · have he : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hE
    change F.initialWeight / b * volume.real E ≤ _
    rw [he, measureReal_empty, mul_zero]
    positivity

/-- The two tail contributions with quadratic decay, and the entire
averaged contribution, assembled for the physical time measure. -/
theorem weightMeasure_tail {T Tbar A₀ M : ℝ}
    (hT : 0 < T) (hTbar : 0 < Tbar) (hA₀ : 0 < A₀)
    (hN3 : 3 ≤ P.N) (hsT : P.t₁ ≤ T) (hM : 1 ≤ M) :
    let K := min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹)
    let Cinit := (F.Cq / F.c) ^ 2 * (1 + F.C * F.Cq) ^ 2
    let Csing := F.qFactor * (F.c ^ 3)⁻¹ * ((8 * F.C ^ 3) * F.qFactor)
    (P.pulseWeightMeasure i j T Tbar A₀).real {t | M * F.h < |t - F.tau|} ≤
      (((Cinit / K + Csing) * (M ^ 2)⁻¹) +
        (2 / T) * (2 / F.c ^ 2) / K * Real.log P.N * (F.p * F.Q)) *
          P.totalWeight i j T A₀ := by
  dsimp only
  let K := min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹)
  let Cinit := (F.Cq / F.c) ^ 2 * (1 + F.C * F.Cq) ^ 2
  let Csing := F.qFactor * (F.c ^ 3)⁻¹ * ((8 * F.C ^ 3) * F.qFactor)
  let E : Set ℝ := {t | M * F.h < |t - F.tau|}
  let S := (A₀ * Real.log P.N)⁻¹
  let W := P.totalWeight i j T A₀
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (continuous_id.sub continuous_const).abs.measurable
  have hU : E ∩ Ioc 0 P.t₁ ⊆ Icc 0 P.t₁ := inter_subset_right.trans Ioc_subset_Icc_self
  have hp := F.p_pos
  have hQ := F.hQ
  have hc := F.hc
  have hC := F.hC
  have hq := F.qFactor_pos
  have hCq : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  have hN := P.hN
  have hL1 := one_lt_log_of_three_le hN3
  have hL := log_pos_of_three_le hN3
  have hK : 0 < K := lt_min (by positivity) (by positivity)
  have hS : 0 < S := by dsimp [S]; positivity
  have hW : S * (K * F.Wscale) ≤ W := F.totalWeight_lower hT hA₀ hN3 hsT
  have hWS : S * F.Wscale ≤ W / K := by
    apply (le_div_iff₀ hK).2
    convert hW using 1
    ring
  have hTc : (blockLen T P.N)⁻¹ ≤ 2 * Real.log P.N / T := by
    rw [blockLen, inv_div]
    apply div_le_div_of_nonneg_right _ hT.le
    have hceil := Nat.ceil_lt_add_one hL.le
    exact hceil.le.trans (by linarith)
  have hbase : ContinuousOn (fun t => (P.N * P.r i j t ^ 2)⁻¹) (Icc 0 P.t₁) :=
    (continuousOn_const.mul (F.r_cont.pow 2)).inv₀
      (fun t ht => (mul_pos hN (pow_pos (F.hsep t ht) _)).ne')
  have hbase' : IntegrableOn (fun t => (P.N * P.r i j t ^ 2)⁻¹) (Icc 0 P.t₁) :=
    hbase.integrableOn_compact isCompact_Icc
  have hI : (∫ t in E ∩ Ioc 0 P.t₁, (P.N * P.r i j t ^ 2)⁻¹) ≤
      P.I_int i j (Icc 0 P.t₁) := by
    have hb := setIntegral_mono_set hbase'
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => by positivity [F.hsep t ht])
      hU.eventuallySubset
    simpa only [GroupSystem.I_int, mul_inv, integral_const_mul] using hb
  have hIpos := P.I_int_nonneg i j (Icc 0 P.t₁)
  have hI' := hI.trans F.impulse_upper
  have hlen := blockLen_pos hT hN3
  have hadv :
      S * ((blockLen T P.N)⁻¹ * ∫ t in E ∩ Ioc 0 P.t₁, (P.N * P.r i j t ^ 2)⁻¹) ≤
        ((2 / T) * (2 / F.c ^ 2) / K * Real.log P.N * (F.p * F.Q)) * W := by
    have hcoeff : 0 ≤ (2 * Real.log P.N / T) * ((2 / F.c ^ 2) * (F.p * F.Q)) := by positivity
    calc
      _ ≤ S * ((blockLen T P.N)⁻¹ * ((2 / F.c ^ 2) * (F.p * F.Q) * F.Wscale)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI' (inv_nonneg.mpr hlen.le)) hS.le
      _ ≤ S * ((2 * Real.log P.N / T) * ((2 / F.c ^ 2) * (F.p * F.Q) * F.Wscale)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTc
          (by positivity [F.Wscale_pos])) hS.le
      _ = _ * (S * F.Wscale) := by
        show _ = ((2 * Real.log P.N / T) * ((2 / F.c ^ 2) * (F.p * F.Q))) * _
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hWS hcoeff).trans_eq (by ring)
  have hwpos : 0 ≤ P.W_int i j (Icc 0 P.t₁) := by
    rw [← F.singular_int_eq]
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Icc).mono F.singular_density_nonneg)
  have hW' : S * P.W_int i j (Icc 0 P.t₁) ≤ W := by
    dsimp [W]
    rw [P.pulseWeight_total_formula i j F.h0 F.hsim F.hsep hT hN3 hsT]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (add_nonneg F.initialWeight_nonneg (mul_nonneg (inv_nonneg.mpr hlen.le) hIpos))) hS.le
  have hsing :
      S * (∫ t in E ∩ Ioc 0 P.t₁, F.singularDensity t) ≤ (Csing * (M ^ 2)⁻¹) * W := by
    calc
      _ ≤ S * (Csing * (M ^ 2)⁻¹ * P.W_int i j (Icc 0 P.t₁)) :=
        mul_le_mul_of_nonneg_left (F.singular_strict_tail_relative hM) hS.le
      _ = (Csing * (M ^ 2)⁻¹) * (S * P.W_int i j (Icc 0 P.t₁)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hW' (by dsimp [Csing]; positivity)
  let b := P.pulseInitialWindow i j Tbar
  have h0 : (0 : ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl, F.htau.1.trans F.htau.2⟩
  have hr0 := F.hsep 0 h0
  have hb : 0 < b := lt_min hTbar (div_pos hr0 (P.qScale_pos_of_r_pos hr0))
  have hinit : S * (F.initialWeight / b * volume.real (E ∩ Icc (-b) 0)) ≤
      (Cinit / K * (M ^ 2)⁻¹) * W := by
    calc
      _ ≤ S * (Cinit * (M ^ 2)⁻¹ * F.Wscale) :=
        mul_le_mul_of_nonneg_left (F.initial_strict_tail hTbar hM) hS.le
      _ = (Cinit * (M ^ 2)⁻¹) * (S * F.Wscale) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hWS (by dsimp [Cinit]; positivity)).trans_eq (by ring)
  have hsplit :
      (∫ t in E ∩ Ioc 0 P.t₁, P.pulseWeightDensity i j T t) =
        (blockLen T P.N)⁻¹ * (∫ t in E ∩ Ioc 0 P.t₁, (P.N * P.r i j t ^ 2)⁻¹) +
        (∫ t in E ∩ Ioc 0 P.t₁, F.singularDensity t) := by
    have hfun : P.pulseWeightDensity i j T = fun t =>
        (blockLen T P.N)⁻¹ * (P.N * P.r i j t ^ 2)⁻¹ + F.singularDensity t := by
      ext t
      rw [GroupSystem.pulseWeightDensity, F.singular_eq]
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hfun, integral_add ((hbase'.mono_set hU).const_mul _)
      (F.singular_integrable.mono_set hU), integral_const_mul]
  change (P.pulseWeightMeasure i j T Tbar A₀).real E ≤
    (((Cinit / K + Csing) * (M ^ 2)⁻¹) +
      (2 / T) * (2 / F.c ^ 2) / K * Real.log P.N * (F.p * F.Q)) * W
  rw [Measure.real, GroupSystem.pulseWeightMeasure, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hS.le, ← Measure.real, pulseTimeMeasure_real_apply hE
      (fun t ht => P.pulseWeightDensity_nonneg i j ht F.hsep hT hN3)
      (P.pulseWeightDensity_continuousOn i j F.h0 F.hsim F.hsep T), hsplit]
  change S * (max (F.initialWeight / b) 0 * _ + _) ≤ _
  rw [max_eq_left (div_nonneg F.initialWeight_nonneg hb.le)]
  linarith only [hadv, hinit, hsing]

theorem logFactor_upper (hN3 : 3 ≤ P.N) :
    F.logFactor ≤ (2 + Real.log F.Cq) ^ 2 * Real.log P.N ^ 2 := by
  have hN := P.hN
  have hCq : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  have hlogCq := Real.log_nonneg F.hCq
  have hL := one_lt_log_of_three_le hN3
  have hN1 : 1 ≤ P.N := by linarith
  have hNinv : P.N⁻¹ ≤ 1 := (inv_le_one₀ hN).2 hN1
  have hr := F.hsep F.tau F.htau
  have hqt : P.N⁻¹ ≤ P.qScale i j F.tau := by
    unfold GroupSystem.qScale
    apply le_min hNinv
    have hi : 0 ≤ (Real.sqrt (P.N * P.r i j F.tau))⁻¹ := by positivity
    by_cases h : P.N⁻¹ ≤ P.r i j F.tau
    · linarith only [h, hi, norm_nonneg (P.vRel i j F.tau)]
    · have hm : P.N * P.r i j F.tau ≤ 1 := by
        simpa only [mul_inv_cancel₀ hN.ne'] using
          mul_le_mul_of_nonneg_left (le_of_not_ge h) hN.le
      have hs : Real.sqrt (P.N * P.r i j F.tau) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt hm
      have hs' : 1 ≤ (Real.sqrt (P.N * P.r i j F.tau))⁻¹ :=
        (one_le_inv₀ (Real.sqrt_pos.2 (mul_pos hN hr))).2 hs
      linarith only [hNinv, hs', hr, norm_nonneg (P.vRel i j F.tau)]
  have hl := Real.log_le_log (inv_pos.mpr hN) (hqt.trans (F.hq F.tau F.htau).2)
  rw [Real.log_inv, Real.log_mul hCq.ne' F.hQ.ne'] at hl
  have hlog := Real.log_nonpos F.hQ.le F.hQ1
  unfold logFactor
  rw [abs_of_nonpos hlog, ← mul_pow]
  apply pow_le_pow_left₀ (by linarith) _ 2
  nlinarith only [hl, hL, mul_nonneg hlogCq (sub_nonneg.mpr hL.le)]

/-- Uniform upper bound for the full pulse weight. The radius bound is used
only for the averaged impulse term. -/
theorem totalWeight_upper {T A₀ R : ℝ} (hT : 0 < T) (hA₀ : 0 < A₀)
    (hN3 : 3 ≤ P.N) (hsT : P.t₁ ≤ T) (hR : F.p ≤ R) :
    P.totalWeight i j T A₀ ≤
      ((F.Cq / F.c) ^ 2 + (2 / T) * (2 / F.c ^ 2) * R +
        F.qFactor * (F.c ^ 3)⁻¹ * (2 + Real.log F.Cq) ^ 2) *
          (Real.log P.N / A₀) * F.Wscale := by
  have hL := log_pos_of_three_le hN3
  have hL1 := one_lt_log_of_three_le hN3
  have hp := F.p_pos
  have hQ := F.hQ
  have hc := F.hc
  have hW := F.Wscale_pos
  have hq := F.qFactor_pos
  have hTc : (blockLen T P.N)⁻¹ ≤ 2 * Real.log P.N / T := by
    rw [blockLen, inv_div]
    apply div_le_div_of_nonneg_right _ hT.le
    exact (Nat.ceil_lt_add_one hL.le).le.trans (by linarith)
  have hL2 : 1 ≤ Real.log P.N ^ 2 := one_le_pow₀ hL1.le
  have hLL : Real.log P.N ≤ Real.log P.N ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hL1.le hL.le]
  have hR' : F.p * F.Q ≤ R := (mul_le_of_le_one_right hp.le F.hQ1).trans hR
  have hR0 := hp.le.trans hR
  have hI1 : P.I_int i j (Icc 0 P.t₁) ≤ (2 / F.c ^ 2) * R * F.Wscale := by
    exact F.impulse_upper.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hR' (by positivity)) hW.le)
  have hI2 : (blockLen T P.N)⁻¹ * P.I_int i j (Icc 0 P.t₁) ≤
      (2 / T) * (2 / F.c ^ 2) * R * F.Wscale * Real.log P.N ^ 2 := by
    calc
      _ ≤ (2 * Real.log P.N / T) * ((2 / F.c ^ 2) * R * F.Wscale) :=
        mul_le_mul hTc hI1 (P.I_int_nonneg i j _) (by positivity)
      _ = (2 / T) * (2 / F.c ^ 2) * R * F.Wscale * Real.log P.N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLL (by positivity)
  have hW2 : P.W_int i j (Icc 0 P.t₁) ≤
      F.qFactor * (F.c ^ 3)⁻¹ * (2 + Real.log F.Cq) ^ 2 * F.Wscale * Real.log P.N ^ 2 :=
    (F.W_int_upper.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (F.logFactor_upper hN3) (by positivity)) hW.le)).trans_eq (by ring)
  have hinit : F.initialWeight ≤ (F.Cq / F.c) ^ 2 * F.Wscale * Real.log P.N ^ 2 :=
    F.initialWeight_upper.trans (le_mul_of_one_le_right (by positivity) hL2)
  rw [P.pulseWeight_total_formula i j F.h0 F.hsim F.hsep hT hN3 hsT]
  calc
    _ ≤ (A₀ * Real.log P.N)⁻¹ *
        ((((F.Cq / F.c) ^ 2 + (2 / T) * (2 / F.c ^ 2) * R +
        F.qFactor * (F.c ^ 3)⁻¹ * (2 + Real.log F.Cq) ^ 2) * F.Wscale) * Real.log P.N ^ 2) :=
      mul_le_mul_of_nonneg_left (by change F.initialWeight + _ + _ ≤ _; linarith only [hinit, hI2, hW2])
        (by positivity)
    _ = _ := by field_simp

end PulseProfile
end CoulombR3.Section2
