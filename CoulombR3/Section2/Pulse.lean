import Mathlib
import CoulombR3.Section1.Defs

/-!
# Section 2.3: Localization of an encounter (`s:pulse`)

Analytic comparisons from Lemmas `l:pulse`, `l:mixedpulse`, and `l:hardpredict`.

* `absorb_sq` absorbs the velocity error in Step 1 of `l:pulse`.
* `radial_comparable` is `r ≍ p + Q|t − τ|`.
* The profile integrals evaluate `∫ (1 + x)^{-3}` and the tail ratio `(4/3) M^{-2}`.
* `min_le_rpow_thirds` and `rpow_third_le_fourth` are the comparisons that turn the
  centred moment `1/3` into the paper's exponent `1/4`.
* `hardpredict_scale_bounds` is the scale arithmetic in Step 1 of `l:hardpredict`.
-/

open MeasureTheory Set intervalIntegral

namespace CoulombR3
namespace Section2

noncomputable def pulseWidth (p Q : ℝ) : ℝ := p / Q

noncomputable def pulseTheta (N p Q : ℝ) : ℝ := 1 / (N * p * Q ^ 2)

noncomputable def pulseAmp (N p Q : ℝ) : ℝ := 1 / (N * p ^ 2 * Q ^ 2)

lemma pulseAmp_div_width {N p Q : ℝ} (hN : N ≠ 0) (hp : p ≠ 0) (hQ : Q ≠ 0) :
    pulseAmp N p Q * Q / pulseWidth p Q = 1 / (N * p ^ 3) := by
  unfold pulseAmp pulseWidth
  field_simp [hN, hp, hQ]

/-- If `U² ≤ C Q² + ε U²` and `ε ≤ 1/2`, then `U ≤ √(2C) Q`. -/
theorem absorb_sq {U Q C ε : ℝ} (hU : 0 ≤ U) (hQ : 0 ≤ Q) (hC : 0 ≤ C)
    (hε : ε ≤ 1 / 2) (h : U ^ 2 ≤ C * Q ^ 2 + ε * U ^ 2) :
    U ≤ Real.sqrt (2 * C) * Q := by
  have hhalf : U ^ 2 ≤ 2 * C * Q ^ 2 := by nlinarith
  have hsq : U ≤ Real.sqrt (2 * C * Q ^ 2) := by
    rw [← Real.sqrt_sq hU]
    exact Real.sqrt_le_sqrt hhalf
  have hsplit : Real.sqrt (2 * C * Q ^ 2) = Real.sqrt (2 * C) * Q := by
    rw [show (2 * C) * Q ^ 2 = 2 * C * Q ^ 2 by ring, Real.sqrt_mul (by nlinarith),
      Real.sqrt_sq hQ]
  rwa [hsplit] at hsq

/-- `r ≥ p`, `Q d ≤ K (p + r)` and `r ≤ p + K Q d` give
`r` comparable to `p + Q d`, with constants `1/(1 + 2K)` and `1 + K`. -/
theorem radial_comparable {r p Q d K : ℝ}
    (hK : 1 ≤ K) (hrp : p ≤ r) (hd : 0 ≤ d) (hQ : 0 < Q) (hp : 0 ≤ p)
    (hQd : Q * d ≤ K * (p + r)) (hupper : r ≤ p + K * Q * d) :
    (1 / (1 + 2 * K)) * (p + Q * d) ≤ r ∧ r ≤ (1 + K) * (p + Q * d) := by
  have htwo : Q * d ≤ 2 * K * r := by nlinarith
  have hsum : p + Q * d ≤ r * (1 + 2 * K) := by nlinarith
  have hden : 0 < 1 + 2 * K := by nlinarith
  refine ⟨?_, ?_⟩
  · have hdiv : (p + Q * d) / (1 + 2 * K) ≤ r := (div_le_iff₀ hden).mpr hsum
    simpa [div_eq_mul_inv, mul_comm, one_div] using hdiv
  · nlinarith

/-- `r ≍ p + Q d` turns `1/(N r³)` into the pulse profile
`(A_e Q / h_e) / (1 + x)³ = 1/(N p³ (1 + x)³)`. -/
theorem pulse_profile_bounds {N p Q r d c C : ℝ}
    (hN : 0 < N) (hp : 0 < p) (hQ : 0 < Q) (hc : 0 < c) (_hC : 0 < C) (hd : 0 ≤ d)
    (hr_lo : c * (p + Q * d) ≤ r) (hr_hi : r ≤ C * (p + Q * d)) :
    let x := d / pulseWidth p Q
    1 / (N * (C * p * (1 + x)) ^ 3) ≤ 1 / (N * r ^ 3) ∧
      1 / (N * r ^ 3) ≤ 1 / (N * (c * p * (1 + x)) ^ 3) := by
  intro x
  have hx : p * (1 + x) = p + Q * d := by
    unfold x pulseWidth
    field_simp [hp.ne', hQ.ne']
  have hrpos : 0 < r := lt_of_lt_of_le (mul_pos hc (by positivity)) hr_lo
  have hlo : c * p * (1 + x) ≤ r := by
    rw [mul_assoc, hx]
    exact hr_lo
  have hhi : r ≤ C * p * (1 + x) := by
    rw [mul_assoc, hx]
    exact hr_hi
  have hone : 0 < 1 + x := by
    have hsum : 0 < p + Q * d := by positivity
    have : 0 < p * (1 + x) := by simpa [hx] using hsum
    exact pos_of_mul_pos_right this hp.le
  constructor
  · have hpow : r ^ 3 ≤ (C * p * (1 + x)) ^ 3 := pow_le_pow_left₀ hrpos.le hhi 3
    have hinv : 1 / (C * p * (1 + x)) ^ 3 ≤ 1 / r ^ 3 :=
      one_div_le_one_div_of_le (pow_pos hrpos 3) hpow
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr hN.le)
  · have hpow : (c * p * (1 + x)) ^ 3 ≤ r ^ 3 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg hc.le hp.le) hone.le) hlo 3
    have hinv : 1 / r ^ 3 ≤ 1 / (c * p * (1 + x)) ^ 3 :=
      one_div_le_one_div_of_le (pow_pos (mul_pos (mul_pos hc hp) hone) 3) hpow
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr hN.le)

private lemma hasDerivAt_pulseAntideriv (t : ℝ) (ht : -1 < t) :
    HasDerivAt (fun s => -((1 / 2) * (1 + s) ^ (-(2 : ℝ)))) ((1 + t) ^ (-(3 : ℝ))) t := by
  have hbase : HasDerivAt (fun s => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
  have hpos : 0 < 1 + t := by linarith
  have hpow := hbase.rpow_const (p := -(2 : ℝ)) (Or.inl (ne_of_gt hpos))
  have hmul := hpow.const_mul (1 / 2)
  convert hmul.neg using 1
  have : (-(2 : ℝ)) - 1 = -(3 : ℝ) := by ring
  rw [this]
  ring

theorem pulseProfile_integral {M : ℝ} (hM : 0 ≤ M) :
    ∫ t in (0 : ℝ)..M, (1 + t) ^ (-(3 : ℝ)) =
      1 / 2 - (1 / 2) * (1 + M) ^ (-(2 : ℝ)) := by
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) M,
      HasDerivAt (fun s => -((1 / 2) * (1 + s) ^ (-(2 : ℝ)))) ((1 + t) ^ (-(3 : ℝ))) t :=
    fun t ht => hasDerivAt_pulseAntideriv t (by linarith [ht.1])
  have hcont : ContinuousOn (fun s => -((1 / 2) * (1 + s) ^ (-(2 : ℝ)))) (Icc (0 : ℝ) M) := by
    refine ContinuousOn.neg (continuousOn_const.mul ?_)
    refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) ?_
    intro s hs
    exact Or.inl (by linarith [hs.1] : (1 + s) ≠ 0)
  have hint : IntervalIntegrable (fun t => (1 + t) ^ (-(3 : ℝ))) volume 0 M := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hM]
    refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) ?_
    intro s hs
    exact Or.inl (by linarith [hs.1] : (1 + s) ≠ 0)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hM hcont hderiv hint
  have h0 : (1 + (0 : ℝ)) ^ (-(2 : ℝ)) = 1 := by simp
  have : -((1 / 2) * (1 + M) ^ (-(2 : ℝ))) - -((1 / 2) * (1 + 0) ^ (-(2 : ℝ))) =
      1 / 2 - (1 / 2) * (1 + M) ^ (-(2 : ℝ)) := by rw [h0]; ring
  exact hftc.trans this

theorem pulseProfile_central :
    ∫ t in (0 : ℝ)..1, (1 + t) ^ (-(3 : ℝ)) = 3 / 8 := by
  rw [pulseProfile_integral (by norm_num)]
  have : (1 + (1 : ℝ)) ^ (-(2 : ℝ)) = 1 / 4 := by
    have h2 : (1 + (1 : ℝ)) = 2 := by norm_num
    rw [h2, show (-(2 : ℝ)) = (-2 : ℤ) by norm_num, Real.rpow_intCast]
    norm_num
  rw [this]
  norm_num

theorem pulseProfile_tail {M B : ℝ} (hM : 0 < M) (hB : M ≤ B) :
    ∫ t in M..B, (1 + t) ^ (-(3 : ℝ)) ≤ 1 / (2 * M ^ 2) := by
  have h0M := pulseProfile_integral (le_of_lt hM)
  have h0B := pulseProfile_integral (le_trans (le_of_lt hM) hB)
  have hintM : IntervalIntegrable (fun t => (1 + t) ^ (-(3 : ℝ))) volume 0 M := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (le_of_lt hM)]
    refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) ?_
    intro s hs
    exact Or.inl (by linarith [hs.1] : (1 + s) ≠ 0)
  have hintB : IntervalIntegrable (fun t => (1 + t) ^ (-(3 : ℝ))) volume M B := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hB]
    refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) ?_
    intro s hs
    exact Or.inl (by linarith [hs.1] : (1 + s) ≠ 0)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hintM hintB
  have htail : ∫ t in M..B, (1 + t) ^ (-(3 : ℝ)) =
      (1 / 2) * (1 + M) ^ (-(2 : ℝ)) - (1 / 2) * (1 + B) ^ (-(2 : ℝ)) := by
    have hdiff : ∫ t in M..B, (1 + t) ^ (-(3 : ℝ)) =
        (∫ t in (0 : ℝ)..B, (1 + t) ^ (-(3 : ℝ))) -
          ∫ t in (0 : ℝ)..M, (1 + t) ^ (-(3 : ℝ)) :=
      eq_sub_of_add_eq (by simpa [add_comm] using hadd)
    rw [hdiff, h0B, h0M]
    ring
  have hdrop : 0 ≤ (1 + B) ^ (-(2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hle : ∫ t in M..B, (1 + t) ^ (-(3 : ℝ)) ≤ (1 / 2) * (1 + M) ^ (-(2 : ℝ)) := by
    nlinarith
  have hcomp : (1 + M) ^ (-(2 : ℝ)) ≤ 1 / M ^ 2 := by
    rw [show (-(2 : ℝ)) = (-2 : ℤ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_ofNat,
      inv_eq_one_div, add_comm]
    exact one_div_le_one_div_of_le (pow_pos hM 2)
      (pow_le_pow_left₀ hM.le (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1)) 2)
  have hhalf : (1 / 2) * (1 + M) ^ (-(2 : ℝ)) ≤ 1 / (2 * M ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hcomp (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hrewrite : (1 / 2) * (1 / M ^ 2) = 1 / (2 * M ^ 2) := by ring
    exact hmul.trans (le_of_eq hrewrite)
  exact hle.trans hhalf

/-- The tail `1/(2 M²)` is `(4/3) M^{-2}` times the central mass `3/8`. -/
theorem pulseProfile_tail_ratio {M : ℝ} (hM : 1 ≤ M) :
    (1 / (2 * M ^ 2)) / (3 / 8) = (4 / 3) / M ^ 2 := by
  have hM0 : M ≠ 0 := by linarith
  field_simp [hM0]
  ring

theorem pulse_time_le_radius {c p Q τ t r : ℝ} (hc : 0 < c) (hQ : 0 < Q) (hp : 0 ≤ p)
    (hr : c * (p + Q * |t - τ|) ≤ r) :
    |t - τ| ≤ r / (c * Q) := by
  have hle : |t - τ| * (c * Q) ≤ r := by nlinarith [abs_nonneg (t - τ)]
  exact (le_div_iff₀ (mul_pos hc hQ)).mpr hle

theorem min_le_rpow_thirds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ a ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ) := by
  by_cases ha0 : a = 0
  · simp [ha0]
  · by_cases hb0 : b = 0
    · simp [hb0]
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      by_cases hab : a ≤ b
      · rw [min_eq_left hab]
        have hsplit : a = a ^ (1 / 3 : ℝ) * a ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add ha', show ((1 / 3 : ℝ) + 2 / 3) = 1 by norm_num, Real.rpow_one]
        exact hsplit.trans_le (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ha hab (by norm_num : (0 : ℝ) ≤ 2 / 3))
          (Real.rpow_nonneg ha (1 / 3)))
      · have hba : b ≤ a := le_of_not_ge hab
        rw [min_eq_right hba]
        have hsplit : b = b ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add hb', show ((1 / 3 : ℝ) + 2 / 3) = 1 by norm_num, Real.rpow_one]
        exact hsplit.trans_le (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hb hba (by norm_num : (0 : ℝ) ≤ 1 / 3))
          (Real.rpow_nonneg hb (2 / 3)))

theorem rpow_third_le_fourth {M : ℝ} (hM0 : 0 < M) (hM1 : M ≤ 1) :
    M ^ (1 / 3 : ℝ) ≤ M ^ (1 / 4 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_ge hM0 hM1 (by norm_num)

/-- `w > N^{7/10}` and `w ≤ (C L / A₀) A_e`, together with `θ_e ≤ C`, give the
scale bounds of `l:hardpredict`: `p Q ≤ √(C L / A₀) N^{-17/20}`, `N p Q² ≥ 1/C`,
`Q^{-1} ≤ C √(C L / A₀) N^{3/20}`, and `p ≤ C (C L / A₀) N^{-7/10}`. -/
theorem hardpredict_scale_bounds {N p Q w A0 L C : ℝ}
    (hN : 0 < N) (hp : 0 < p) (hQ : 0 < Q) (hA0 : 0 < A0) (hL : 0 < L) (hC : 0 < C)
    (hw : N ^ (7 / 10 : ℝ) < w)
    (hw_le : w ≤ C * L / A0 * pulseAmp N p Q)
    (hθ : pulseTheta N p Q ≤ C) :
    p * Q ≤ Real.sqrt (C * L / A0) * N ^ (-(17 / 20 : ℝ)) ∧
      1 / C ≤ N * p * Q ^ 2 ∧
      Q⁻¹ ≤ C * Real.sqrt (C * L / A0) * N ^ (3 / 20 : ℝ) ∧
      p ≤ C * (C * L / A0) * N ^ (-(7 / 10 : ℝ)) := by
  have hK : 0 < C * L / A0 := by positivity
  have hden : 0 < N * p ^ 2 * Q ^ 2 := by positivity
  have hw' : N ^ (7 / 10 : ℝ) * (N * p ^ 2 * Q ^ 2) < C * L / A0 := by
    have hwA : N ^ (7 / 10 : ℝ) < (C * L / A0) / (N * p ^ 2 * Q ^ 2) := by
      have hw_le' : w ≤ (C * L / A0) / (N * p ^ 2 * Q ^ 2) := by
        simpa [pulseAmp, div_eq_mul_inv] using hw_le
      exact hw.trans_le hw_le'
    exact (lt_div_iff₀ hden).mp hwA
  have hexp : N ^ (7 / 10 : ℝ) * N = N ^ (17 / 10 : ℝ) := by
    calc
      N ^ (7 / 10 : ℝ) * N = N ^ (7 / 10 : ℝ) * N ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = N ^ ((7 / 10 : ℝ) + 1) := (Real.rpow_add hN _ _).symm
      _ = N ^ (17 / 10 : ℝ) := congrArg (fun e => N ^ e) (by norm_num)
  have hsq : N ^ (17 / 10 : ℝ) * (p * Q) ^ 2 < C * L / A0 := by
    have hassoc : N ^ (17 / 10 : ℝ) * (p ^ 2 * Q ^ 2) =
        N ^ (7 / 10 : ℝ) * (N * p ^ 2 * Q ^ 2) := by
      calc
        N ^ (17 / 10 : ℝ) * (p ^ 2 * Q ^ 2) = N ^ (7 / 10 : ℝ) * N * (p ^ 2 * Q ^ 2) := by
          rw [← hexp]
        _ = N ^ (7 / 10 : ℝ) * (N * p ^ 2 * Q ^ 2) := by ring
    have hrewrite : (p * Q) ^ 2 = p ^ 2 * Q ^ 2 := by ring
    rw [hrewrite, hassoc]
    exact hw'
  have hNp : 0 < N ^ (17 / 10 : ℝ) := Real.rpow_pos_of_pos hN _
  have hpQsq : (p * Q) ^ 2 < (C * L / A0) * N ^ (-(17 / 10 : ℝ)) := by
    have hsq' : (p * Q) ^ 2 * N ^ (17 / 10 : ℝ) < C * L / A0 := by
      simpa [mul_comm] using hsq
    have hdiv : (p * Q) ^ 2 < (C * L / A0) / N ^ (17 / 10 : ℝ) :=
      (lt_div_iff₀ hNp).mpr hsq'
    have hneg : (C * L / A0) / N ^ (17 / 10 : ℝ) =
        (C * L / A0) * N ^ (-(17 / 10 : ℝ)) := by
      rw [div_eq_mul_inv, Real.rpow_neg hN.le]
    exact hdiv.trans_eq hneg
  have hpQ : p * Q ≤ Real.sqrt ((C * L / A0) * N ^ (-(17 / 10 : ℝ))) := by
    rw [← Real.sqrt_sq (mul_nonneg hp.le hQ.le)]
    exact Real.sqrt_le_sqrt (le_of_lt hpQsq)
  have hpQ' : p * Q ≤ Real.sqrt (C * L / A0) * N ^ (-(17 / 20 : ℝ)) := by
    have hmul := Real.sqrt_mul hK.le (N ^ (-(17 / 10 : ℝ)))
    have hhalf : Real.sqrt (N ^ (-(17 / 10 : ℝ))) = N ^ (-(17 / 20 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
      exact ((Real.rpow_mul hN.le (-(17 / 10 : ℝ)) (1 / 2)).symm).trans
        (congrArg (fun e => N ^ e) (by norm_num))
    rwa [hmul, hhalf] at hpQ
  have htheta : 1 / C ≤ N * p * Q ^ 2 := by
    have hθ' : 1 / (N * p * Q ^ 2) ≤ C := by simpa [pulseTheta] using hθ
    have hpos : 0 < N * p * Q ^ 2 := by positivity
    exact (one_div_le hpos hC).mp hθ'
  have hQinv : Q⁻¹ ≤ C * Real.sqrt (C * L / A0) * N ^ (3 / 20 : ℝ) := by
    have hprod : N * (p * Q) * Q = N * p * Q ^ 2 := by ring
    have hQge : (1 / C) ≤ N * (p * Q) * Q := by
      rw [hprod]
      exact htheta
    have hcomm : N * (p * Q) * Q = Q * (N * (p * Q)) := by ring
    have hdiv : (1 / C) / (N * (p * Q)) ≤ Q := by
      rw [div_le_iff₀ (mul_pos hN (mul_pos hp hQ))]
      exact hQge.trans_eq hcomm
    have hsmall : (1 / C) / (N * (Real.sqrt (C * L / A0) * N ^ (-(17 / 20 : ℝ)))) ≤
        (1 / C) / (N * (p * Q)) := by
      refine div_le_div_of_nonneg_left (by positivity) (mul_pos hN (mul_pos hp hQ)) ?_
      exact mul_le_mul_of_nonneg_left hpQ' hN.le
    have hleQ : (1 / C) / (N * (Real.sqrt (C * L / A0) * N ^ (-(17 / 20 : ℝ)))) ≤ Q :=
      hsmall.trans hdiv
    set S := N * (Real.sqrt (C * L / A0) * N ^ (-(17 / 20 : ℝ)))
    have hS : 0 < S := by positivity
    have hinvS : Q⁻¹ ≤ S / (1 / C) := by
      have hfrac : 0 < (1 / C) / S := by positivity
      have hle : Q⁻¹ ≤ ((1 / C) / S)⁻¹ :=
        (inv_le_inv₀ hQ hfrac).mpr (by simpa [S] using hleQ)
      have hflip : ((1 / C) / S)⁻¹ = S / (1 / C) := inv_div (1 / C) S
      exact hle.trans_eq hflip
    have hmulN : N * N ^ (-(17 / 20 : ℝ)) = N ^ (3 / 20 : ℝ) := by
      have h := Real.rpow_add hN (1 : ℝ) (-(17 / 20 : ℝ))
      rw [Real.rpow_one] at h
      exact h.symm.trans (congrArg (fun e => N ^ e) (by norm_num))
    have hright : S / (1 / C) = C * Real.sqrt (C * L / A0) * N ^ (3 / 20 : ℝ) := by
      have hinvC : (1 / C)⁻¹ = C := by rw [inv_div, div_one]
      calc
        S / (1 / C) = S * (1 / C)⁻¹ := by rw [div_eq_mul_inv]
        _ = S * C := by rw [hinvC]
        _ = C * (N * (Real.sqrt (C * L / A0) * N ^ (-(17 / 20 : ℝ)))) := by
          unfold S
          ring
        _ = C * Real.sqrt (C * L / A0) * (N * N ^ (-(17 / 20 : ℝ))) := by ring
        _ = C * Real.sqrt (C * L / A0) * N ^ (3 / 20 : ℝ) := by rw [hmulN]
    exact hinvS.trans_eq hright
  have hp_le : p ≤ C * (C * L / A0) * N ^ (-(7 / 10 : ℝ)) := by
    have hrewrite : (p * Q) * Q⁻¹ = p := by
      rw [mul_assoc, mul_inv_cancel₀ hQ.ne', mul_one]
    have hmul : (p * Q) * Q⁻¹ ≤
        (Real.sqrt (C * L / A0) * N ^ (-(17 / 20 : ℝ))) *
          (C * Real.sqrt (C * L / A0) * N ^ (3 / 20 : ℝ)) :=
      mul_le_mul hpQ' hQinv (inv_nonneg.mpr hQ.le) (by positivity)
    have hsqK : Real.sqrt (C * L / A0) * Real.sqrt (C * L / A0) = C * L / A0 :=
      Real.mul_self_sqrt hK.le
    have hadd := Real.rpow_add hN (-(17 / 20 : ℝ)) (3 / 20 : ℝ)
    have hclose : (Real.sqrt (C * L / A0) * N ^ (-(17 / 20 : ℝ))) *
        (C * Real.sqrt (C * L / A0) * N ^ (3 / 20 : ℝ)) =
        C * (C * L / A0) * N ^ (-(7 / 10 : ℝ)) := by
      calc
        Real.sqrt (C * L / A0) * N ^ (-(17 / 20 : ℝ)) *
            (C * Real.sqrt (C * L / A0) * N ^ (3 / 20 : ℝ))
            = C * (Real.sqrt (C * L / A0) * Real.sqrt (C * L / A0)) *
                (N ^ (-(17 / 20 : ℝ)) * N ^ (3 / 20 : ℝ)) := by ring
        _ = C * (C * L / A0) * N ^ (-(17 / 20 : ℝ) + 3 / 20) := by rw [hsqK, hadd]
        _ = C * (C * L / A0) * N ^ (-(7 / 10 : ℝ)) :=
          congrArg (fun e => C * (C * L / A0) * N ^ e) (by norm_num)
    have hle := hmul.trans_eq hclose
    rwa [hrewrite] at hle
  exact ⟨hpQ', htheta, hQinv, hp_le⟩

end Section2
end CoulombR3
