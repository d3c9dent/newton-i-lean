import NewtonI.Pins.Powers
import NewtonI.Parameters.Choice

open Filter
open scoped Topology

namespace NewtonI.Physical
noncomputable section

/-- The pin scale sits below the standing Newton scale and below `α/200`. -/
lemma nuPin_le_nu (bg : Background) : nuPin bg ≤ nu bg := min_le_left _ _

lemma chiMin_lt_nu (bg : Background) : chiMin bg < nu bg := by
  unfold chiMin
  have := nu_pos bg
  linarith

/-- `χ_min` is smaller than the pin cut `α/200` as soon as
`λ < 10^5 α`, which holds because `λ < 10^{-8}` and `α` is a fixed
positive constant chosen before the pin list. -/
lemma chiMin_lt_alpha_cut (bg : Background)
    (h : lam bg < 10 ^ 5 * alpha bg) :
    chiMin bg < alpha bg / 200 := by
  unfold chiMin nu
  have hα := alpha_pos bg
  have : lam bg / (2 * 10 ^ 8 * 1000) < alpha bg / 200 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  convert this using 1
  ring

lemma pinLevels_le_nuPin (bg : Background) (i : ℕ) :
    pinLevels bg i ≤ nuPin bg := by
  induction i with
  | zero => exact le_of_eq (pinLevels_zero bg)
  | succ i ih =>
    exact (pinLevels_strictAnti bg (Nat.lt_succ_self i)).le.trans ih

/-- The §6 exception exponent is much smaller than the local `χ`. -/
lemma d2_le_chi_div_200 (bg : Background) : d2 bg ≤ chiMin bg / 200 := by
  have hle : d2 bg ≤ nu bg / 200000 := by
    refine (d2_le_pin bg).trans ?_
    have hpin : pinLevels bg ((Gcut bg) + 2) ≤ nu bg :=
      (pinLevels_le_nuPin bg ((Gcut bg) + 2)).trans (nuPin_le_nu bg)
    exact div_le_div_of_nonneg_right hpin (by norm_num)
  unfold chiMin
  linarith

/-- The finite pin list is fixed from `α` and `ν_pin` alone. It does not
depend on `ε`, so a later shrink of `ε` leaves the list unchanged. -/
lemma pinLevels_independent_eps (bg : Background) (_err : ℝ) (i : ℕ) :
    pinLevels bg i =
      CoulombR3.Section3.Pins.Powers.levels (Gcut bg) (alpha bg) (nuPin bg) i :=
  rfl

lemma eps_lt_chiMin (bg : Background) {err : ℝ} (herr : 0 < err) :
    eps bg err < chiMin bg / 1000 :=
  eps_chi bg herr

/-- `d₂` together with the local `χ` remains below `ν/2`. -/
lemma d2_add_chi_le_nu (bg : Background) : d2 bg + chiMin bg ≤ nu bg / 2 := by
  have hd := d2_le_chi_div_200 bg
  unfold chiMin at hd ⊢
  have hnu := nu_pos bg
  nlinarith

/-- Eventually the centre shrink `N^{d₂}N^{-3ν+χ}` is at most `N^{-ν}/8`. -/
lemma eventually_center_factor (bg : Background) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ) ^ (d2 bg) * (n:ℝ) ^ (-3*nu bg + chiMin bg)
        ≤ (n:ℝ) ^ (-nu bg) / 8 := by
  have hnu := nu_pos bg
  have hsum := d2_add_chi_le_nu bg
  have hN8 : ∀ᶠ n : ℕ in atTop, 8 ≤ (n:ℝ) ^ (3 * nu bg / 2) := by
    have ht := (tendsto_rpow_atTop (by positivity : 0 < 3 * nu bg / 2)).comp
      tendsto_natCast_atTop_atTop
    exact ht.eventually_ge_atTop 8
  filter_upwards [eventually_ge_atTop 1, hN8] with n hn1 hn8
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn1
  have hN1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have hbase : (n:ℝ) ^ (d2 bg) * (n:ℝ) ^ (-3*nu bg + chiMin bg) =
      (n:ℝ) ^ (d2 bg - 3*nu bg + chiMin bg) := by
    rw [← Real.rpow_add hN]
    congr 1
    ring
  have hexp : d2 bg - 3*nu bg + chiMin bg ≤ -(5*nu bg/2) := by linarith
  have hstep1 : (n:ℝ) ^ (d2 bg - 3*nu bg + chiMin bg) ≤ (n:ℝ) ^ (-(5*nu bg/2)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 hexp
  have hstep2 : (n:ℝ) ^ (-(5*nu bg/2)) = (n:ℝ) ^ (-nu bg) * (n:ℝ) ^ (-(3*nu bg/2)) := by
    rw [← Real.rpow_add hN]
    congr 1
    ring
  have hinv : (n:ℝ) ^ (-(3*nu bg/2)) ≤ 1/8 := by
    rw [Real.rpow_neg hN.le]
    have := (inv_le_inv₀ (by positivity : 0 < (n:ℝ) ^ (3*nu bg/2))
      (by norm_num : (0:ℝ) < 8)).mpr hn8
    simpa [one_div] using this
  calc (n:ℝ) ^ (d2 bg) * (n:ℝ) ^ (-3*nu bg + chiMin bg)
      = (n:ℝ) ^ (d2 bg - 3*nu bg + chiMin bg) := hbase
    _ ≤ (n:ℝ) ^ (-(5*nu bg/2)) := hstep1
    _ = (n:ℝ) ^ (-nu bg) * (n:ℝ) ^ (-(3*nu bg/2)) := hstep2
    _ ≤ (n:ℝ) ^ (-nu bg) * (1/8) := by gcongr
    _ = (n:ℝ) ^ (-nu bg) / 8 := by ring

/-- The local `χ` is much smaller than the parameter `a`. -/
lemma chiMin_lt_a (bg : Background) : chiMin bg < lam bg / 1000000 := by
  have hnu := nu_small bg
  have hlam := lam_pos bg
  unfold chiMin
  nlinarith

lemma neg_one_tenth_add_chi_div_800_lt_neg_chi_div_2 (bg : Background) :
    -(1:ℝ)/10 + chiMin bg / 800 < -chiMin bg / 2 := by
  have h := chiMin_small bg
  have hpos := chiMin_pos bg
  nlinarith

lemma neg_a_half_lt_neg_chi_half (bg : Background) :
    -(lam bg / 1000000)/2 < -chiMin bg / 2 := by
  have h := chiMin_lt_a bg
  nlinarith

lemma neg_three_hundredths_add_lam_div_25_lt_neg_chi_div_2 (bg : Background) :
    -(3:ℝ)/100 + lam bg / 25 < -chiMin bg / 2 := by
  have hlam := lam_small bg
  have hlam' : lam bg < 1 / 100000000 := by
    norm_num at hlam ⊢
    exact hlam
  have hchi := chiMin_small bg
  have hchi' : chiMin bg < 1 / 1000 := by
    norm_num at hchi ⊢
    exact hchi
  have hpos := chiMin_pos bg
  nlinarith

lemma neg_one_thousandth_lt_neg_chi_half (bg : Background) :
    -(1 / 1000 : ℝ) < -chiMin bg / 2 := by
  have h := chiMin_small bg
  nlinarith

/-- Eventual arithmetic: a fixed multiple of `N^e` is at most `N^{e'}`
whenever `e < e'`. -/
lemma eventually_const_mul_rpow_le {c e e' : ℝ} (h : e < e') :
    ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^e ≤ (n:ℝ)^e' := by
  have hpos : 0 < e' - e := by linarith
  have hpow := ((tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  filter_upwards [hpow, eventually_ge_atTop 1] with n hn hN1
  have hN : 0 < (n:ℝ) := by exact_mod_cast hN1
  calc c * (n:ℝ)^e ≤ (n:ℝ)^(e'-e) * (n:ℝ)^e :=
        mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hN.le e)
    _ = (n:ℝ)^e' := by
        rw [← Real.rpow_add hN]
        congr 1
        ring

/-- Eventually `log N ≤ N^δ` for every fixed `δ > 0`. -/
lemma eventually_log_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.log (n:ℝ) ≤ (n:ℝ)^δ := by
  have h2 : 0 < δ/2 := by positivity
  have hpow := ((tendsto_rpow_atTop h2).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2/δ)
  filter_upwards [hpow, eventually_ge_atTop 1] with n hn hN1
  have hN : 0 < (n:ℝ) := by exact_mod_cast hN1
  have hlog : Real.log (n:ℝ) = (2/δ) * Real.log ((n:ℝ)^(δ/2)) := by
    rw [Real.log_rpow hN]
    field_simp [hδ.ne']
  have hlog_le : Real.log ((n:ℝ)^(δ/2)) ≤ (n:ℝ)^(δ/2) :=
    Real.log_le_self (Real.rpow_nonneg hN.le _)
  calc Real.log (n:ℝ) = (2/δ) * Real.log ((n:ℝ)^(δ/2)) := hlog
    _ ≤ (2/δ) * (n:ℝ)^(δ/2) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ ≤ (n:ℝ)^(δ/2) * (n:ℝ)^(δ/2) := by
        exact mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hN.le _)
    _ = (n:ℝ)^δ := by
        rw [← Real.rpow_add hN]
        congr 1
        ring

/-- Eventual `log N * N^e ≤ N^{e'}`. -/
lemma eventually_log_mul_rpow_le (e e' : ℝ) (h : e < e') :
    ∀ᶠ n : ℕ in atTop, Real.log (n:ℝ) * (n:ℝ)^e ≤ (n:ℝ)^e' := by
  let δ := (e'-e)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  filter_upwards [eventually_log_le_rpow δ hδ, eventually_ge_atTop 1] with n hlog hN1
  have hN : 0 < (n:ℝ) := by exact_mod_cast hN1
  have hN1R : 1 ≤ (n:ℝ) := by exact_mod_cast hN1
  calc Real.log (n:ℝ) * (n:ℝ)^e ≤ (n:ℝ)^δ * (n:ℝ)^e :=
        mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hN.le e)
    _ = (n:ℝ)^(δ+e) := by
        rw [← Real.rpow_add hN]
    _ ≤ (n:ℝ)^e' := Real.rpow_le_rpow_of_exponent_le hN1R (by dsimp [δ]; linarith)

/-- Eventual `c * log N * N^e ≤ N^{e'}` for a fixed nonnegative `c`. -/
lemma eventually_const_mul_log_mul_rpow_le {c e e' : ℝ} (hc : 0 ≤ c) (h : e < e') :
    ∀ᶠ n : ℕ in atTop, c * Real.log (n:ℝ) * (n:ℝ)^e ≤ (n:ℝ)^e' := by
  let δ := (e'-e)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  filter_upwards [eventually_log_le_rpow δ hδ,
    eventually_const_mul_rpow_le (c:=c) (e:=e+δ) (e':=e') (by dsimp [δ]; linarith),
    eventually_ge_atTop 1] with n hlog hn hN1
  have hN : 0 < (n:ℝ) := by exact_mod_cast hN1
  calc c * Real.log (n:ℝ) * (n:ℝ)^e
      = c * (Real.log (n:ℝ) * (n:ℝ)^e) := by ring
    _ ≤ c * ((n:ℝ)^δ * (n:ℝ)^e) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hN.le e)) hc
    _ = c * (n:ℝ)^(δ+e) := by rw [← Real.rpow_add hN]
    _ = c * (n:ℝ)^(e+δ) := by rw [add_comm]
    _ ≤ (n:ℝ)^e' := hn

end
end NewtonI.Physical
