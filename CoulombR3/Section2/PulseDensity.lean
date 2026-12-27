import CoulombR3.Section2.PulseMass

/-! Density domination for the extended encounter measure. -/

open Set MeasureTheory
open scoped ENNReal

namespace CoulombR3.Section2
open CoulombR3.Section1

namespace PulseProfile

variable {k : ℕ} {P : GroupSystem k} {i j : Fin k} (F : PulseProfile P i j)

/-- Pointwise positive-time density bound, in units of the pulse mass
divided by its width. -/
theorem positive_density_upper {T H t : ℝ} (hT : 0 < T) (hN3 : 3 ≤ P.N)
    (hH : F.h ≤ H) (ht : t ∈ Icc 0 P.t₁) :
    P.pulseWeightDensity i j T t ≤
      ((2 / T) * H / F.c ^ 2 + F.qFactor * (F.c ^ 3)⁻¹ * (2 + Real.log F.Cq) ^ 2) *
        Real.log P.N ^ 2 * (F.Wscale / F.h) := by
  have hp := F.p_pos
  have hh := F.h_pos
  have hQ := F.hQ
  have hc := F.hc
  have hN := P.hN
  have hL := log_pos_of_three_le hN3
  have hLL : Real.log P.N ≤ Real.log P.N ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (one_lt_log_of_three_le hN3).le hL.le]
  have hA := F.Wscale_pos
  have hq := F.qFactor_pos
  have hR : F.c * F.p ≤ P.r i j t := by
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg hQ.le (abs_nonneg _))) hc.le).trans (F.hr t ht).1
  have hK2 : (P.N * P.r i j t ^ 2)⁻¹ ≤ (F.c ^ 2)⁻¹ * F.Wscale := by
    refine (inv_anti₀ (show 0 < P.N * (F.c * F.p) ^ 2 by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR 2) hN.le)).trans ?_
    rw [mul_pow, ← mul_assoc, mul_comm P.N, mul_assoc, mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold Wscale pulseAmp
    rw [one_div]
    apply inv_anti₀ (by positivity)
    apply mul_le_of_le_one_right (by positivity)
    exact pow_le_one₀ hQ.le F.hQ1
  have hK3 : (P.N * P.r i j t ^ 3)⁻¹ ≤ (F.c ^ 3)⁻¹ * (F.Q * (F.Wscale / F.h)) := by
    refine (inv_anti₀ (show 0 < P.N * (F.c * F.p) ^ 3 by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR 3) hN.le)).trans_eq ?_
    unfold Wscale pulseAmp PulseProfile.h
    field_simp
  have hTc : (blockLen T P.N)⁻¹ ≤ 2 * Real.log P.N / T := by
    rw [blockLen, inv_div]
    apply div_le_div_of_nonneg_right _ hT.le
    exact (Nat.ceil_lt_add_one hL.le).le.trans (by linarith [one_lt_log_of_three_le hN3])
  have hA' : F.Wscale ≤ H * (F.Wscale / F.h) := by
    have hA₀ : F.h * (F.Wscale / F.h) = F.Wscale := by field_simp
    exact hA₀.ge.trans (mul_le_mul_of_nonneg_right hH (div_nonneg hA.le hh.le))
  have hi : (blockLen T P.N)⁻¹ * (P.N * P.r i j t ^ 2)⁻¹ ≤
      ((2 / T) * H / F.c ^ 2) * Real.log P.N ^ 2 * (F.Wscale / F.h) := by
    calc
      _ ≤ (2 * Real.log P.N / T) * ((F.c ^ 2)⁻¹ * F.Wscale) :=
        mul_le_mul hTc hK2 (by positivity) (by positivity)
      _ ≤ (2 * Real.log P.N ^ 2 / T) * ((F.c ^ 2)⁻¹ * (H * (F.Wscale / F.h))) :=
        mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLL (by norm_num)) hT.le)
          (mul_le_mul_of_nonneg_left hA' (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have hw : F.singularDensity t ≤
      (F.qFactor * (F.c ^ 3)⁻¹ * (2 + Real.log F.Cq) ^ 2) *
        Real.log P.N ^ 2 * (F.Wscale / F.h) := by
    have hlog := F.logFactor_pos
    refine ((F.singular_density_compare t ht).2.trans
      (mul_le_mul_of_nonneg_left hK3 (by positivity))).trans ?_
    have heq :
        (F.qFactor * (F.logFactor / F.Q)) * ((F.c ^ 3)⁻¹ * (F.Q * (F.Wscale / F.h))) =
          (F.qFactor * (F.c ^ 3)⁻¹ * (F.Wscale / F.h)) * F.logFactor := by field_simp
    rw [heq]
    exact (mul_le_mul_of_nonneg_left (F.logFactor_upper hN3) (by positivity)).trans_eq (by ring)
  rw [GroupSystem.pulseWeightDensity, ← show F.singularDensity t =
      (1 + |Real.log (P.qScale i j t)|) ^ 2 / (P.N * P.r i j t ^ 3 * P.qScale i j t) by
    rw [F.singular_eq]; simp only [div_eq_mul_inv, mul_inv]; ring]
  linarith only [hi, hw]

/-- The initial density has the same mass-over-width bound, allowing the
initial window to be shortened by the fixed negative-time cutoff. -/
theorem initial_density_upper {Tbar H : ℝ} (hTbar : 0 < Tbar) (hH : F.h ≤ H) :
    F.initialWeight / P.pulseInitialWindow i j Tbar ≤
      ((F.Cq / F.c) ^ 2 / min (Tbar / H) (F.c / F.Cq)) * (F.Wscale / F.h) := by
  have h0 : (0 : ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl, F.htau.1.trans F.htau.2⟩
  have hr0 := F.hsep 0 h0
  have hq0 := P.qScale_pos_of_r_pos hr0
  have hh := F.h_pos
  have hCq : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  have hc := F.hc
  have hQ := F.hQ
  have hHp := hh.trans_le hH
  have heq : F.h * F.Q = F.p := by unfold PulseProfile.h; field_simp
  have hb : 0 < min (Tbar / H) (F.c / F.Cq) := lt_min (by positivity) (by positivity)
  have hr : F.c * F.p ≤ P.r i j 0 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hc.le).trans (F.hr 0 h0).1
  have hb' : min (Tbar / H) (F.c / F.Cq) * F.h ≤ P.pulseInitialWindow i j Tbar := by
    apply le_min
    · calc
        _ ≤ (Tbar / H) * F.h := mul_le_mul_of_nonneg_right (min_le_left ..) hh.le
        _ ≤ (Tbar / H) * H := mul_le_mul_of_nonneg_left hH (by positivity)
        _ = Tbar := div_mul_cancel₀ _ hHp.ne'
    · calc
        _ ≤ (F.c / F.Cq) * F.h := mul_le_mul_of_nonneg_right (min_le_right ..) hh.le
        _ = (F.c * F.p) / (F.Cq * F.Q) := by rw [← heq]; field_simp
        _ ≤ _ := div_le_div₀ hr0.le hr hq0 ((F.hq 0 h0).2)
  calc
    _ ≤ ((F.Cq / F.c) ^ 2 * F.Wscale) / (min (Tbar / H) (F.c / F.Cq) * F.h) :=
      div_le_div₀ (by positivity [F.Wscale_pos]) F.initialWeight_upper (mul_pos hb hh) hb'
    _ = _ := by ring

/-- The extended measure is dominated by Lebesgue measure with the
density bound of the pulse lemma. -/
theorem weightMeasure_density_upper {T Tbar A₀ H : ℝ} (hT : 0 < T)
    (hTbar : 0 < Tbar) (hA₀ : 0 < A₀) (hN3 : 3 ≤ P.N) (hsT : P.t₁ ≤ T) (hH : F.h ≤ H) :
    let K := min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹)
    let Cinit := (F.Cq / F.c) ^ 2 / min (Tbar / H) (F.c / F.Cq)
    let Cpos := (2 / T) * H / F.c ^ 2 + F.qFactor * (F.c ^ 3)⁻¹ * (2 + Real.log F.Cq) ^ 2
    P.pulseWeightMeasure i j T Tbar A₀ ≤
      ENNReal.ofReal ((Cinit + Cpos) / K * Real.log P.N ^ 2 *
        (P.totalWeight i j T A₀ / F.h)) • volume := by
  dsimp only
  let K := min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹)
  let Cinit := (F.Cq / F.c) ^ 2 / min (Tbar / H) (F.c / F.Cq)
  let Cpos := (2 / T) * H / F.c ^ 2 + F.qFactor * (F.c ^ 3)⁻¹ * (2 + Real.log F.Cq) ^ 2
  let S := (A₀ * Real.log P.N)⁻¹
  let W := P.totalWeight i j T A₀
  let b := P.pulseInitialWindow i j Tbar
  have hh := F.h_pos
  have hA := F.Wscale_pos
  have hc := F.hc
  have hC := F.hC
  have hq := F.qFactor_pos
  have hCq : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  have hH0 := hh.trans_le hH
  have hCinit : 0 ≤ Cinit := by dsimp [Cinit]; positivity
  have hCpos : 0 ≤ Cpos := by dsimp [Cpos]; positivity
  have hK : 0 < K := lt_min (by positivity) (by positivity)
  have hS : 0 < S := by dsimp [S]; positivity [log_pos_of_three_le hN3]
  have hW : S * (K * F.Wscale) ≤ W := F.totalWeight_lower hT hA₀ hN3 hsT
  have hSL : S * (F.Wscale / F.h) ≤ W / K / F.h := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hh.le
    apply (le_div_iff₀ hK).2
    exact (le_of_eq (by ring)).trans hW
  have hL2 : 1 ≤ Real.log P.N ^ 2 := one_le_pow₀ (one_lt_log_of_three_le hN3).le
  let I := Cinit * (F.Wscale / F.h)
  let V := Cpos * Real.log P.N ^ 2 * (F.Wscale / F.h)
  have hI : 0 ≤ I := by dsimp [I]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hsum : S * (I + V) ≤ (Cinit + Cpos) / K * Real.log P.N ^ 2 * (W / F.h) := by
    calc
      _ ≤ S * ((Cinit + Cpos) * Real.log P.N ^ 2 * (F.Wscale / F.h)) := by
        apply mul_le_mul_of_nonneg_left _ hS.le
        dsimp only [I, V]
        have h := mul_le_mul_of_nonneg_right hL2
          (mul_nonneg hCinit (div_nonneg hA.le hh.le))
        linarith only [h]
      _ = (Cinit + Cpos) * Real.log P.N ^ 2 * (S * (F.Wscale / F.h)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hSL (by positivity)).trans_eq (by ring)
  have hv : (volume.restrict (Ioc 0 P.t₁)).withDensity
      (fun t => ENNReal.ofReal (P.pulseWeightDensity i j T t)) ≤ ENNReal.ofReal V • volume := by
    have hbnd : (volume.restrict (Ioc 0 P.t₁)).withDensity
        (fun t => ENNReal.ofReal (P.pulseWeightDensity i j T t)) ≤
        (volume.restrict (Ioc 0 P.t₁)).withDensity (fun _ => ENNReal.ofReal V) :=
      withDensity_mono ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
        ENNReal.ofReal_le_ofReal (F.positive_density_upper hT hN3 hH (Ioc_subset_Icc_self ht)))
    rw [withDensity_const] at hbnd
    refine hbnd.trans (Measure.le_iff.mpr fun E _ => ?_)
    simpa only [smul_apply, smul_eq_mul] using
      mul_le_mul' le_rfl (Measure.le_iff'.mp Measure.restrict_le_self E)
  have hi : ENNReal.ofReal (F.initialWeight / b) • volume.restrict (Icc (-b) 0) ≤
      ENNReal.ofReal I • volume :=
    Measure.le_iff.mpr fun E _ => by
      simp only [smul_apply, smul_eq_mul]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (F.initial_density_upper hTbar hH))
        ((Measure.le_iff'.mp Measure.restrict_le_self E))
  have hsum' : pulseTimeMeasure P.t₁ b F.initialWeight (P.pulseWeightDensity i j T) ≤
      ENNReal.ofReal (I + V) • volume := by
    rw [pulseTimeMeasure, ENNReal.ofReal_add hI hV, add_smul]
    exact add_le_add hi hv
  unfold GroupSystem.pulseWeightMeasure
  change ENNReal.ofReal S • pulseTimeMeasure P.t₁ b F.initialWeight (P.pulseWeightDensity i j T) ≤ _
  refine Measure.le_iff.mpr fun E _ => ?_
  rw [smul_apply, smul_eq_mul, smul_apply, smul_eq_mul]
  have he := Measure.le_iff'.mp hsum' E
  rw [smul_apply, smul_eq_mul] at he
  exact (mul_le_mul' le_rfl he).trans (by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hS.le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hsum) le_rfl)

end PulseProfile
end CoulombR3.Section2
