import CoulombR3.Section2.LocalTests

/-! Quantitative mass margin for the interval test. -/

open Set MeasureTheory Filter
open scoped BigOperators Interval

namespace CoulombR3.Section2
open CoulombR3.Section1

theorem eventually_log_mul_rpow_small {a K ε : ℝ}
    (ha : 0 < a) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, K * Real.log N * N ^ (-a) ≤ ε := by
  have hbound := (isLittleO_log_rpow_atTop ha).bound
    (show 0 < ε / (1 + K) by positivity)
  filter_upwards [hbound, eventually_ge_atTop (3 : ℝ)] with N hh hN
  have hn : 0 < N := by linarith
  have hl : 0 < Real.log N := log_pos_of_three_le hN
  have hp := Real.rpow_pos_of_pos hn a
  have h : Real.log N ≤ (ε / (1 + K)) * N ^ a := by
    simpa only [Real.norm_eq_abs, abs_of_pos hl, abs_of_pos hp] using hh
  rw [Real.rpow_neg hn.le]
  calc
    _ ≤ K * ((ε / (1 + K)) * N ^ a) * (N ^ a)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hK) (inv_nonneg.mpr hp.le)
    _ = K * (ε / (1 + K)) := by rw [mul_assoc K, mul_assoc (ε / (1 + K)),
      mul_inv_cancel₀ hp.ne', mul_one]
    _ ≤ ε := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith

private theorem eventually_mul_rpow_small {a K ε : ℝ}
    (ha : 0 < a) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, K * N ^ (-a) ≤ ε := by
  filter_upwards [eventually_log_mul_rpow_small ha hK hε, eventually_ge_atTop (3 : ℝ)] with N h hN
  have hN' : 0 < N := by linarith
  have hL := one_lt_log_of_three_le hN
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK hL.le)
    (Real.rpow_pos_of_pos hN' _).le).trans h

theorem eventually_log_lt_power {a K : ℝ} (ha : 0 < a) (hK : 0 < K) :
    ∀ᶠ N : ℝ in atTop, K * Real.log N < N ^ a := by
  filter_upwards [eventually_log_mul_rpow_small ha hK.le (show (0 : ℝ) < 1/2 by norm_num),
    eventually_gt_atTop (0 : ℝ)] with N h hn
  have hp := Real.rpow_pos_of_pos hn a
  rw [Real.rpow_neg hn.le, ← div_eq_mul_inv, div_le_iff₀ hp] at h
  linarith

set_option maxHeartbeats 5000000 in
/-- Quantitative consequences of the angular lower bound on the turning
parameter and the lower bound on the reference speed. -/
theorem localAngular_scales {N p Q ν χ : ℝ} (hN : 0 < N) (hp : 0 < p) (hQ : 0 < Q)
    (hfast : N ^ (-(1 / 3 : ℝ) + ν) ≤ Q)
    (hangle : N ^ (-χ) ≤ pulseTheta N p Q) :
    p / Q ≤ N ^ (-3 * ν + χ) ∧ p * Q ≤ N ^ (-(2 / 3 : ℝ) - ν + χ) ∧
      N ^ (1 - 2 * χ) * Q ^ 2 ≤ pulseAmp N p Q := by
  let θ := pulseTheta N p Q
  have hθ : 0 < θ := (Real.rpow_pos_of_pos hN _).trans_le hangle
  have hh : p / Q = 1 / (N * Q ^ 3 * θ) := by
    unfold θ pulseTheta
    field_simp [hN.ne', hp.ne', hQ.ne']
  have hpQ : p * Q = N⁻¹ * Q⁻¹ * θ⁻¹ := by
    unfold θ pulseTheta
    field_simp [hN.ne', hp.ne', hQ.ne']
  have ha : pulseAmp N p Q = N * Q ^ 2 * θ ^ 2 := by
    unfold θ pulseAmp pulseTheta
    field_simp [hN.ne', hp.ne', hQ.ne']
  have hqinv : Q⁻¹ ≤ N ^ (- (-(1 / 3 : ℝ) + ν)) := by
    rw [Real.rpow_neg hN.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hN _) hfast
  have hθinv : θ⁻¹ ≤ N ^ χ := by
    have h := inv_anti₀ (Real.rpow_pos_of_pos hN _) hangle
    change θ⁻¹ ≤ _ at h
    rwa [Real.rpow_neg hN.le, inv_inv] at h
  have hwidth : 1 / (N * Q ^ 3 * θ) ≤ N ^ (-3 * ν + χ) := by
    rw [show -3 * ν + χ = -(3 * ν) + χ by ring]
    exact angle_width_upper hN hfast hangle
  refine ⟨hh.le.trans hwidth, ?_, ?_⟩
  · rw [hpQ]
    calc
      _ ≤ N⁻¹ * N ^ (- (-(1 / 3 : ℝ) + ν)) * N ^ χ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hqinv (inv_nonneg.mpr hN.le))
          hθinv (inv_nonneg.mpr hθ.le) (by positivity)
      _ = _ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hN, ← Real.rpow_add hN]
        congr 1
        ring
  · rw [ha]
    have hpow : (N ^ (-χ)) ^ (2 : ℕ) = N ^ (-2 * χ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
      congr 1
      push_cast
      ring
    have hn : N ^ (1 - 2 * χ) = N * N ^ (-2 * χ) := by
      rw [show 1 - 2 * χ = 1 + (-2 * χ) by ring, Real.rpow_add hN, Real.rpow_one]
    rw [hn, ← hpow]
    calc
      _ = N * Q ^ 2 * (N ^ (-χ)) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.rpow_pos_of_pos hN _).le hangle 2) (by positivity)

set_option maxHeartbeats 1800000 in
/-- The time-window tail is less than half the mass, uniformly in the
pair, and the remaining mass strictly exceeds the fifth test threshold. -/
theorem localAngular_mass_margin {ν χ A₀ K Ctail Cavg : ℝ}
    (hν : 0 < ν) (hχ : 0 < χ) (hχν : χ < ν)
    (hA : 0 < A₀) (hK : 0 < K) (hCt : 0 ≤ Ctail) (hCa : 0 ≤ Cavg) :
    ∀ᶠ N : ℝ in atTop, ∀ p Q w : ℝ, 0 < p → 0 < Q →
      N ^ (-(1 / 3 : ℝ) + ν) ≤ Q →
      N ^ (-χ) ≤ pulseTheta N p Q →
      (A₀ * Real.log N)⁻¹ * (K * pulseAmp N p Q) ≤ w →
      let H := N ^ (-ν)
      let M := (H / 4) / (p / Q)
      let tail := Ctail * (M ^ 2)⁻¹ + Cavg * Real.log N * (p * Q)
      p / Q ≤ H / 4 ∧ N ^ (1 - 4 * χ) * Q ^ 2 < (1 - tail) * w := by
  have hwidth := eventually_mul_rpow_small (a := 2 * ν - χ) (K := 1) (ε := 1 / 4)
    (by linarith) (by norm_num) (by norm_num)
  have hsquare := eventually_mul_rpow_small (a := 4 * ν - 2 * χ)
    (K := 16 * Ctail) (ε := 1/4) (by linarith) (by positivity) (by norm_num)
  have havg := eventually_log_mul_rpow_small (a := (2/3 : ℝ) + ν - χ)
    (K := Cavg) (ε := 1/4) (by linarith) hCa (by norm_num)
  have hlog := eventually_log_lt_power (a := 2 * χ) (K := 2 * A₀ / K)
    (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop (3 : ℝ), hwidth, hsquare, havg, hlog]
    with N hN3 hwidth hsquare havg hlog
  have hN : 0 < N := by linarith
  have hL := log_pos_of_three_le hN3
  intro p Q w hp hQ hfast hangle hw
  let H := N ^ (-ν)
  let M := (H / 4) / (p / Q)
  have hH : 0 < H := Real.rpow_pos_of_pos hN _
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨hshort, hpQ, hamp⟩ := localAngular_scales hN hp hQ hfast hangle
  have hratio : (p / Q) / H ≤ N ^ (-(2 * ν - χ)) := by
    exact ((div_le_div_of_nonneg_right hshort hH.le).trans_eq (by
      dsimp only [H]
      rw [← Real.rpow_sub hN]
      congr 1
      ring))
  have hth : (p / Q) / H ≤ 1 / 4 := hratio.trans (by simpa only [one_mul] using hwidth)
  have hwidth' : p / Q ≤ H / 4 := by
    have h := (div_le_iff₀ hH).1 hth
    linarith only [h]
  have htail₁ : Ctail * (M ^ 2)⁻¹ ≤ 1/4 := by
    have hinv : M⁻¹ = 4 * ((p / Q) / H) := by dsimp only [M]; rw [inv_div]; ring
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio 2) (show 0 ≤ 16 * Ctail by positivity)
    have he : (N ^ (-(2 * ν - χ))) ^ (2 : ℕ) = N ^ (-(4 * ν - 2 * χ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
      congr 1
      push_cast
      ring
    rw [he] at h
    rw [← inv_pow, hinv]
    exact (le_of_eq (by ring)).trans (h.trans hsquare)
  have htail₂ : Cavg * Real.log N * (p * Q) ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_left hpQ (by positivity)).trans ?_
    exact (le_of_eq (by congr 2; ring)).trans havg
  have hden : 0 < A₀ * Real.log N := by positivity
  have hw₀ : (A₀ * Real.log N)⁻¹ * (K * (N ^ (1 - 2 * χ) * Q ^ 2)) ≤ w :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hamp hK.le)
      (inv_nonneg.mpr hden.le)).trans hw
  have hwpos : 0 ≤ w := (by positivity : 0 ≤
    (A₀ * Real.log N)⁻¹ * (K * (N ^ (1 - 2 * χ) * Q ^ 2))).trans hw₀
  have hcalc : (1 / 2 : ℝ) * (K / (A₀ * Real.log N)) * N ^ (1 - 2 * χ) >
      N ^ (1 - 4 * χ) := by
    have h := (div_lt_iff₀ hK).1 (by simpa only [div_mul_eq_mul_div] using hlog)
    have hprod : N ^ (1 - 4 * χ) * N ^ (2 * χ) = N ^ (1 - 2 * χ) := by
      rw [← Real.rpow_add hN]
      congr 1
      ring
    have hh := mul_lt_mul_of_pos_left h (Real.rpow_pos_of_pos hN (1 - 4 * χ))
    have hh' : N ^ (1 - 4 * χ) * (2 * (A₀ * Real.log N)) <
        K * N ^ (1 - 2 * χ) := by rw [← hprod]; linarith only [hh]
    have he : (1 / 2 : ℝ) * (K / (A₀ * Real.log N)) * N ^ (1 - 2 * χ) =
        (K * N ^ (1 - 2 * χ)) / (2 * (A₀ * Real.log N)) := by ring
    rw [he]
    exact (lt_div_iff₀ (by positivity)).2 hh'
  refine ⟨hwidth', ?_⟩
  have hhalf := mul_le_mul_of_nonneg_left hw₀ (show (0 : ℝ) ≤ 1/2 by norm_num)
  have hstrict := mul_lt_mul_of_pos_right hcalc (sq_pos_of_pos hQ)
  have he : (1 / 2 : ℝ) * (K / (A₀ * Real.log N)) * N ^ (1 - 2 * χ) * Q ^ 2 =
      (1 / 2 : ℝ) * ((A₀ * Real.log N)⁻¹ * (K * (N ^ (1 - 2 * χ) * Q ^ 2))) := by ring
  rw [he] at hstrict
  have hremain : (1 / 2 : ℝ) ≤ 1 - (Ctail * (M ^ 2)⁻¹ + Cavg * Real.log N * (p * Q)) := by
    linarith only [htail₁, htail₂]
  exact (hstrict.trans_le hhalf).trans_le (mul_le_mul_of_nonneg_right hremain hwpos)

set_option maxHeartbeats 1400000 in
/-- The angular window estimate with its mass margin discharged by the
pulse tail and the fixed lower bound on the turning parameter. -/
theorem localAngularWindow_eventually {T Tbar A₀ c C Cq : ℝ}
    (hT : 0 < T) (hTbar : 0 < Tbar) (hA : 0 < A₀)
    (hc : 0 < c) (hC : 0 < C) (hCq : 1 ≤ Cq) (params : LocalTestParams) :
    ∃ N₀ : ℝ, ∀ {k : ℕ} {P : GroupSystem k} (e : LocalEdge P)
      (F : PulseProfile P e.left e.right),
      N₀ ≤ P.N → 3 ≤ P.N → P.t₁ ≤ T →
      F.c = c → F.C = C → F.Cq = Cq → F.Q = e.initialScale →
      NoStrictPhysicalLocalTests P params T Tbar A₀ →
      P.N ^ (-(1 / 3 : ℝ) + params.nu) ≤ e.initialScale →
      P.N ^ (-params.chi) ≤ pulseTheta P.N F.p F.Q →
      (∑ f ∈ e.neighbors, f.localD ({t | |t - F.tau| ≤ P.N ^ (-params.nu) / 4} ∩
        Icc (-Tbar) T)) ≤ P.N ^ (-10 * params.chi) := by
  let qf := Cq * (1 + Real.log Cq) ^ 2
  let K := min ((4 * C ^ 2 * Cq ^ 2)⁻¹) (((8 * C ^ 3) * qf)⁻¹)
  let Ct := (Cq / c) ^ 2 * (1 + C * Cq) ^ 2 / K + qf * (c ^ 3)⁻¹ * ((8 * C ^ 3) * qf)
  let Ca := (2 / T) * (2 / c ^ 2) / K
  have hCq' : 0 < Cq := zero_lt_one.trans_le hCq
  have hqf : 0 < qf := by dsimp [qf]; positivity [Real.log_nonneg hCq]
  have hK : 0 < K := lt_min (by positivity) (by positivity)
  have hCt : 0 ≤ Ct := by dsimp only [Ct]; positivity
  have hCa : 0 ≤ Ca := by dsimp only [Ca]; positivity
  have hχ := params.chi_pos
  have hχν : params.chi < params.nu := by unfold LocalTestParams.chi; linarith [params.hnu_pos]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (localAngular_mass_margin params.hnu_pos hχ hχν hA hK hCt hCa)
  refine ⟨N₀, ?_⟩
  intro k P e F hlarge hN3 hs hFc hFC hFq hFQ htest hfast hangle
  have hqf_eq : F.qFactor = qf := by unfold PulseProfile.qFactor qf; rw [hFq]
  have hw := F.totalWeight_lower hT hA hN3 hs
  rw [hFC, hFq, hqf_eq] at hw
  have hw' : (A₀ * Real.log P.N)⁻¹ * (K * pulseAmp P.N F.p F.Q) ≤
      P.totalWeight e.left e.right T A₀ := hw
  obtain ⟨hwidth, hmargin⟩ := hN₀ P.N hlarge F.p F.Q _ F.p_pos F.hQ
    (hFQ.symm ▸ hfast) hangle hw'
  apply htest.angularWindow_from_pulse e F hT hTbar hA hN3 hs hfast hwidth
  rw [hFc, hFC, hFq, hqf_eq, ← hFQ]
  exact hmargin

end CoulombR3.Section2
