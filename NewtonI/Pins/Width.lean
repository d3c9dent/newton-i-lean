import NewtonI.Pins.Restrict
import NewtonI.Physical.Local
import NewtonI.Local.Window
import NewtonI.Local.Angular

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

open Trial Cover Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open Local
open scoped Classical

lemma d2_lt_two_nu (bg : Background) : d2 bg < 2 * nu bg := by
  have hnu := nu_pos bg
  have hanti := pinLevels_strictAnti bg
  have hpin : pinLevels bg ((Gcut bg) + 2) ≤ nuPin bg := by
    have : pinLevels bg ((Gcut bg) + 2) ≤ pinLevels bg 0 :=
      hanti.antitone (Nat.zero_le _)
    simpa [pinLevels_zero] using this
  have hle : d2 bg ≤ nu bg / 200000 := by
    refine (d2_le_pin bg).trans ?_
    have hnuPin : nuPin bg ≤ nu bg := min_le_left _ _
    exact div_le_div_of_nonneg_right (hpin.trans hnuPin) (by norm_num)
  have hlt : nu bg / 200000 < 2 * nu bg := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 200000)]
    nlinarith
  exact hle.trans_lt hlt

/-- Heavy isolated edges have width at most `N^{-2ν}`.
The loss `√41 C³` is absorbed by `N^{1/20}`, and `Q⁻¹` by `theta_upper`. -/
lemma heavy_width {A : Cover.Family} (R : Trial A) (s : R.Stopped) (e : Edge A.n)
    (hw : R.N ^ (7 / 10 : ℝ) < R.G.w e)
    (hconst : Real.sqrt 41 * R.C ^ 3 ≤ R.N ^ ((1 : ℝ) / 20))
    (hlam : 2 * R.L.lam ≤ (7 : ℝ) / 10)
    (hchi : 3 * R.L.chi ≤ (1 : ℝ) / 20)
    (hnu : 2 * R.L.nu ≤ (9 : ℝ) / 20) :
    R.G.h e ≤ R.N ^ (-(2 : ℝ) * R.L.nu) := by
  have hiso : R.G.isolated R.L e :=
    (R.proposition_local s).large e
      ((Real.rpow_le_rpow_of_exponent_le R.one hlam).trans hw.le)
  let U := R.uniform s hiso
  have hp := R.G.pp e
  have hQ := R.G.QQ e
  have hN := R.nn
  have hNpath : (R.G.path e).N = R.N := rfl
  have hcap : R.G.w e ≤
      41 * R.C ^ 6 * (R.N⁻¹ / (R.G.p e ^ 2 * R.G.Q e ^ 2)) := by
    simpa [Pulse.amp, Pulse.m, Pulse.N, hNpath] using U.weight_cap
  have hpQ : R.G.p e * R.G.Q e ≤
      Real.sqrt 41 * R.C ^ 3 * R.N ^ (-(17 : ℝ) / 20) := by
    have hsq : (R.G.p e * R.G.Q e) ^ 2 ≤
        41 * R.C ^ 6 * R.N ^ (-(17 : ℝ) / 10) := by
      have hmul : R.G.w e * (R.G.p e * R.G.Q e) ^ 2 ≤
          41 * R.C ^ 6 * R.N⁻¹ := by
        have := mul_le_mul_of_nonneg_right hcap (sq_nonneg (R.G.p e * R.G.Q e))
        refine this.trans_eq ?_
        field_simp [hp.ne', hQ.ne']
      have hlow : R.N ^ (7 / 10 : ℝ) * (R.G.p e * R.G.Q e) ^ 2 ≤
          41 * R.C ^ 6 * R.N⁻¹ :=
        (mul_le_mul_of_nonneg_right hw.le (sq_nonneg _)).trans hmul
      have hpow : 0 < R.N ^ (7 / 10 : ℝ) := Real.rpow_pos_of_pos hN _
      have hdiv : (R.G.p e * R.G.Q e) ^ 2 ≤
          (41 * R.C ^ 6 * R.N⁻¹) / R.N ^ (7 / 10 : ℝ) :=
        (le_div_iff₀' hpow).2 hlow
      refine hdiv.trans_eq ?_
      have hinv : (R.N ^ (7 / 10 : ℝ))⁻¹ = R.N ^ (-(7 : ℝ) / 10) := by
        rw [← Real.rpow_neg hN.le]
        ring_nf
      have hprod : R.N⁻¹ * R.N ^ (-(7 : ℝ) / 10) = R.N ^ (-(17 : ℝ) / 10) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hN]
        ring_nf
      rw [div_eq_mul_inv, hinv, mul_assoc, hprod]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (mul_nonneg hp.le hQ.le)] at hsqrt
    refine hsqrt.trans_eq ?_
    have hC : 0 ≤ R.C := by linarith [R.large]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 41)]
    have hC6 : Real.sqrt (R.C ^ 6) = R.C ^ 3 := by
      rw [show R.C ^ 6 = (R.C ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hC _)]
    have hroot : Real.sqrt (R.N ^ (-(17 : ℝ) / 10)) =
        R.N ^ (-(17 : ℝ) / 20) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]
      ring_nf
    rw [hC6, hroot]
  have hup := R.G.theta_upper R.L (R.sizes s) hiso
  have hQlow : R.N ^ (-(3 : ℝ) / 20 - 3 * R.L.chi / 2) ≤ R.G.Q e := by
    have hwle : R.N ^ (7 / 10 : ℝ) ≤
        R.N ^ (1 + 3 * R.L.chi) * R.G.Q e ^ 2 := hw.le.trans hup
    have hpos : 0 < R.N ^ (1 + 3 * R.L.chi) := Real.rpow_pos_of_pos hN _
    have hdiv : R.N ^ (7 / 10 : ℝ) / R.N ^ (1 + 3 * R.L.chi) ≤ R.G.Q e ^ 2 :=
      (div_le_iff₀ hpos).2 (by
        convert hwle using 1
        ring)
    have hsq : R.N ^ ((7 : ℝ) / 10 - (1 + 3 * R.L.chi)) ≤ R.G.Q e ^ 2 := by
      have heq : R.N ^ (7 / 10 : ℝ) / R.N ^ (1 + 3 * R.L.chi) =
          R.N ^ ((7 : ℝ) / 10 - (1 + 3 * R.L.chi)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hN.le, ← Real.rpow_add hN]
        ring_nf
      rwa [heq] at hdiv
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hQ.le] at hsqrt
    refine le_trans ?_ hsqrt
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]
    exact le_of_eq (by ring_nf)
  have hinv : (R.G.Q e)⁻¹ ≤ R.N ^ ((3 : ℝ) / 20 + 3 * R.L.chi / 2) := by
    have hpos : 0 < R.N ^ (-(3 : ℝ) / 20 - 3 * R.L.chi / 2) :=
      Real.rpow_pos_of_pos hN _
    refine (inv_anti₀ hpos hQlow).trans_eq ?_
    rw [← Real.rpow_neg hN.le]
    ring_nf
  have hh : R.G.h e = (R.G.p e * R.G.Q e) * ((R.G.Q e)⁻¹) ^ 2 := by
    change R.G.p e / R.G.Q e = _
    field_simp [hQ.ne']
  rw [hh]
  have hinv2 : ((R.G.Q e)⁻¹) ^ 2 ≤ R.N ^ ((3 : ℝ) / 10 + 3 * R.L.chi) := by
    have := pow_le_pow_left₀ (inv_nonneg.mpr hQ.le) hinv 2
    refine this.trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    ring_nf
  have hmul := mul_le_mul hpQ hinv2 (sq_nonneg _)
    (mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by linarith [R.large]) _))
      (Real.rpow_nonneg hN.le _))
  refine hmul.trans ?_
  have hstep :
      Real.sqrt 41 * R.C ^ 3 * R.N ^ (-(17 : ℝ) / 20) *
          R.N ^ ((3 : ℝ) / 10 + 3 * R.L.chi) ≤
        R.N ^ ((1 : ℝ) / 20) * R.N ^ (-(17 : ℝ) / 20) *
          R.N ^ ((3 : ℝ) / 10 + 3 * R.L.chi) := by
    gcongr
  refine hstep.trans ?_
  rw [← Real.rpow_add hN, ← Real.rpow_add hN]
  apply Real.rpow_le_rpow_of_exponent_le R.one
  nlinarith [hchi, hnu]

lemma angle_width {A : Cover.Family} (R : Trial A) (s : R.Stopped) (e : Edge A.n)
    (ha : R.G.angle R.L e)
    (hQ : R.N ^ (-(1 / 3 : ℝ) + R.L.nu) ≤ R.G.Q e) :
    R.G.h e ≤ R.N ^ (-(2 : ℝ) * R.L.nu) := by
  have hh := (R.window s ha hQ).1
  refine hh.trans ?_
  apply Real.rpow_le_rpow_of_exponent_le R.one
  have hrel : R.L.nu = 1000 * R.L.chi := Local.Edges.chi_rel R.L
  nlinarith [R.L.hnu_pos, hrel]

/-- An angle edge with a separated scale already has weight above `N^{-1/10}`. -/
lemma angle_weight {A : Cover.Family} (R : Trial A) (s : R.Stopped) (e : Edge A.n)
    (ha : R.G.angle R.L e)
    (hQ : R.N ^ (-(1 / 3 : ℝ) + R.L.nu) ≤ R.G.Q e)
    (_hconst : 2 * R.K ≤ R.N ^ ((1 : ℝ) / 3 + 2 * R.L.nu - 3 * R.L.chi +
      (1 : ℝ) / 10)) :
    R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e := by
  have hshape := (R.sizes s).profiles e ha.1
  have hK : 0 < R.K := lt_of_lt_of_le (by norm_num) (R.sizes s).one
  have hbase : R.G.A e ≤ R.K * R.G.w e := hshape.base
  have hheight : R.G.A e = R.N * R.G.Q e ^ 2 * R.G.θ e ^ 2 := R.G.height e
  have hθ : R.N ^ (-R.L.chi) ≤ R.G.θ e := ha.2
  have hQ2 : (R.N ^ (-(1 / 3 : ℝ) + R.L.nu)) ^ 2 ≤ R.G.Q e ^ 2 :=
    pow_le_pow_left₀ (Real.rpow_nonneg R.nn.le _) hQ 2
  have hθ2 : (R.N ^ (-R.L.chi)) ^ 2 ≤ R.G.θ e ^ 2 :=
    pow_le_pow_left₀ (Real.rpow_nonneg R.nn.le _) hθ 2
  have hlow : R.N * (R.N ^ (-(1 / 3 : ℝ) + R.L.nu)) ^ 2 *
      (R.N ^ (-R.L.chi)) ^ 2 ≤ R.G.A e := by
    rw [hheight]
    gcongr
  have hpow : R.N * (R.N ^ (-(1 / 3 : ℝ) + R.L.nu)) ^ 2 *
      (R.N ^ (-R.L.chi)) ^ 2 =
      R.N ^ ((1 : ℝ) / 3 + 2 * R.L.nu - 2 * R.L.chi) := by
    have hq2 : (R.N ^ (-(1 / 3 : ℝ) + R.L.nu)) ^ 2 =
        R.N ^ ((-(1 / 3 : ℝ) + R.L.nu) * 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul R.nn.le]
      norm_num
    have ht2 : (R.N ^ (-R.L.chi)) ^ 2 = R.N ^ ((-R.L.chi) * 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul R.nn.le]
      norm_num
    rw [hq2, ht2]
    have hN1 : R.N = R.N ^ (1 : ℝ) := (Real.rpow_one _).symm
    nth_rw 1 [hN1]
    rw [← Real.rpow_add R.nn, ← Real.rpow_add R.nn]
    congr 1
    ring
  have hw : R.N ^ ((1 : ℝ) / 3 + 2 * R.L.nu - 2 * R.L.chi) / R.K ≤ R.G.w e := by
    have hA : R.N ^ ((1 : ℝ) / 3 + 2 * R.L.nu - 2 * R.L.chi) ≤ R.K * R.G.w e := by
      rw [← hpow]
      exact hlow.trans hbase
    exact (div_le_iff₀ hK).2 (by convert hA using 1; ring)
  have hpay : R.N ^ (-(1 : ℝ) / 10) ≤
      R.N ^ ((1 : ℝ) / 3 + 2 * R.L.nu - 2 * R.L.chi) / R.K := by
    rw [le_div_iff₀ hK]
    have hK' : R.K ≤ R.N ^ ((1 : ℝ) / 3 + 2 * R.L.nu - 2 * R.L.chi +
        (1 : ℝ) / 10) := by
      have hKchi : R.K ≤ R.N ^ R.L.chi := (R.sizes s).small
      have hchi0 : 0 ≤ R.L.chi := by
        have := Local.Edges.chi_rel R.L
        have := R.L.hnu_pos
        linarith
      have hpowK : R.N ^ R.L.chi ≤
          R.N ^ ((1 : ℝ) / 3 + 2 * R.L.nu - 2 * R.L.chi + (1 : ℝ) / 10) := by
        apply Real.rpow_le_rpow_of_exponent_le R.one
        have hrel : R.L.nu = 1000 * R.L.chi := Local.Edges.chi_rel R.L
        nlinarith [R.L.hnu_pos, hchi0, hrel]
      exact hKchi.trans hpowK
    have := mul_le_mul_of_nonneg_left hK'
      (Real.rpow_nonneg R.nn.le (-(1 : ℝ) / 10))
    refine this.trans_eq ?_
    rw [← Real.rpow_add R.nn]
    congr 1
    ring
  exact hpay.trans hw

lemma centre_diam {A : Cover.Family} (R : Trial A) (e : Edge A.n) {d₂ : ℝ}
    {x y : ℝ} (hx : x ∉ centreBad R e d₂) (hy : y ∉ centreBad R e d₂) :
    |x - y| ≤ 2 * R.N ^ d₂ * R.G.h e := by
  have hx' : |x - R.G.τ e| ≤ R.N ^ d₂ * (R.G.path e).width (R.G.τ e) :=
    le_of_not_gt hx
  have hy' : |y - R.G.τ e| ≤ R.N ^ d₂ * (R.G.path e).width (R.G.τ e) :=
    le_of_not_gt hy
  have hw : (R.G.path e).width (R.G.τ e) = R.G.h e := rfl
  rw [hw] at hx' hy'
  have := abs_sub_le x (R.G.τ e) y
  linarith [abs_sub_comm y (R.G.τ e)]

lemma recent_diam {A : Cover.Family} (R : Trial A) (e : Edge A.n)
    {x y : ℝ}
    (hx : x ∉ recentBad R e) (hy : y ∉ recentBad R e) :
    |x - y| ≤ 2 * R.G.Δ := by
  have hx' : |x - recentCentre R e| ≤ R.G.Δ := le_of_not_gt hx
  have hy' : |y - recentCentre R e| ≤ R.G.Δ := le_of_not_gt hy
  have := abs_sub_le x (recentCentre R e) y
  linarith [abs_sub_comm y (recentCentre R e)]

end
end NewtonI.Physical
