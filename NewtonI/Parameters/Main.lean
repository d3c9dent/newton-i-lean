import NewtonI.Parameters.Budget

open Filter
open scoped Topology
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

open CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open CoulombR3.Section3.Diagonal Passage Local Trial Cover Series
open NewtonI.Append NewtonI.Words Timing

/-- Simultaneous choice after `B` is known. `C9` may depend on that `B`. -/
theorem simultaneous_selection_cost (base : Background) {err CdaggerD : ℝ}
    (herr : 0 < err) (C9of : ℝ → ℝ) (hC9 : ∀ B, 1 ≤ B → 1 ≤ C9of B)
    (hCd : 2 ≤ CdaggerD) {large : ℝ → Prop} (ev : ∀ᶠ B in atTop, large B)
    (cost : ℝ → ℝ) :
    ∃ v : ℝ, ∃ ch : FixedChoice (base.withCost v) err herr,
      v = cost ch.c ∧
      large ch.B ∧ 1 ≤ C9of ch.B ∧
      ∀ n ≥ ch.N0,
        EventualFacts (base.withCost v) err (C9of ch.B) herr ch.B ch.c ch.A₀ CdaggerD n := by
  obtain ⟨B, extra, hB1, hGraphs, hBags, hScale, hSel, hSel2, hBdry, hExact, hB400, hBeps, hBk1, hB100⟩ :=
    exists_B_with base err herr ev
  let C9 := C9of B
  have hC9B : 1 ≤ C9 := hC9 B hB1
  obtain ⟨c0, hc0, hc0cut, hSelc⟩ := hSel
  obtain ⟨c02, hc02, _, hSel2c⟩ := hSel2
  obtain ⟨cE, hcE, hExactc⟩ := hExact
  let c := min (min (min 1 c0) c02) cE / 2
  have hc : 0 < c :=
    half_pos (lt_min (lt_min (lt_min (by norm_num) hc0) hc02) hcE)
  have hc1 : c ≤ 1 :=
    (half_le_self (by positivity)).trans
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hcc0 : c < c0 :=
    (half_lt_self (lt_min (lt_min (lt_min (by norm_num) hc0) hc02) hcE)).trans_le
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hcc02 : c < c02 :=
    (half_lt_self (lt_min (lt_min (lt_min (by norm_num) hc0) hc02) hcE)).trans_le
      ((min_le_left _ _).trans (min_le_right _ _))
  have hccE : c < cE :=
    (half_lt_self (lt_min (lt_min (lt_min (by norm_num) hc0) hc02) hcE)).trans_le
      (min_le_right _ _)
  let bg := base.withCost (cost c)
  have hExactN := hExactc c hc hccE
  let q := qChoice bg err herr
  let P := ranks bg err herr
  have hFits := settings_fits bg herr (C1choice_pos bg)
  have hdeg : q.κ * (jointPower (Binary.responsePower bg.T bg.H 0) : ℝ) <
      eps bg err / 4 := by
    simpa [q, qChoice, settings, Background.p] using kappa_joint bg herr
  have hTdiag : 0 < Tdiag C9 bg.T := Tdiag_pos
  obtain ⟨Amax, hAmax, hDiagEv⟩ :=
    proposition_diag_eventual P q (Hbg := bg.H) (Mbg := bg.M) (Ebg := bg.E)
      (Tbg := bg.T) (Tdiag := Tdiag C9 bg.T) (ν := nu bg)
      hc (eps_pos bg herr) (eps_le_one bg herr) stepK_nn hCd hTdiag hdeg
  let Aadmit1 := xi bg err * Real.exp (-12 / c) / (12 * bg.diagC)
  let Aadmit2 := Real.exp (-4 / c) / bg.diagC
  let Afact := (eps bg err / 2) /
    (max bg.T 1 * C8of bg err CdaggerD * Real.exp (244 / c))
  have hA1 : 0 < Aadmit1 := by
    have := xi_pos bg herr
    have := bg.diagC_pos
    positivity
  have hA2 : 0 < Aadmit2 := by
    have := bg.diagC_pos
    positivity
  have hAf : 0 < Afact := by
    have := eps_pos bg herr
    have := C8of_pos bg err (CdaggerD := CdaggerD)
    have := bg.hT
    positivity
  let A₀ := min 1 (min Amax (min Aadmit1 (min Aadmit2 Afact))) / 2
  have hA0 : 0 < A₀ :=
    half_pos (lt_min (by norm_num) (lt_min hAmax (lt_min hA1 (lt_min hA2 hAf))))
  have hA0le1 : A₀ ≤ 1 :=
    (half_le_self (by positivity)).trans (min_le_left _ _)
  have hA0max : A₀ ≤ Amax :=
    (half_le_self (by positivity)).trans
      ((min_le_right _ _).trans (min_le_left _ _))
  have hA0ad1 : A₀ ≤ Aadmit1 :=
    (half_le_self (by positivity)).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hA0ad2 : A₀ ≤ Aadmit2 :=
    (half_le_self (by positivity)).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
  have hA0fact : A₀ ≤ Afact :=
    (half_le_self (by positivity)).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
  have hAd := admits_of_bounds hc (xi_pos bg herr) bg.diagC_pos hA0 hA0ad1 hA0ad2
  let a0 : Arc.Parameters := ⟨1, A₀, by norm_num, hA0, hA0le1⟩
  have hReady0 := q.ready bg.T bg.H bg.M bg.L0 a0 bg.hT hFits
  have hDiagSize := diag_eventual (q := q) (p := bg.p) (p₁ := bg.pTube)
    hc hc1 (xi_pos bg herr) (xi_le_one bg herr) hFits
    (settings_diag_power bg herr (C1choice_pos bg)) bg.diagC
  have hLag := price_eventual (q := q) (p := bg.p) (aCyc_pos bg) (kappa_lag bg herr)
  have hExtra := eventually_extraConst stepK (kappa bg err) (kappa_pos bg herr)
  have hBoost1 := eventually_boost bg.boost (eps bg err / 2 - 2 * cf bg err)
    bg.boost_pos (by
      have := four_cf bg herr
      have := eps_pos bg herr
      have := cf_small bg herr
      linarith)
  have hBoost2 := eventually_boost bg.boost (zeta bg - deltaStar bg - 2 * cf bg err)
    bg.boost_pos (by
      have hζ := zeta_pos bg
      have hεζ := eps_zeta bg herr
      have hcf : cf bg err = eps bg err / 20 := rfl
      have hδs := deltaStar_pos bg
      have : deltaStar bg < zeta bg / 2 := by
        unfold deltaStar zeta
        have := lam_pos bg
        field_simp
        linarith
      have : 2 * cf bg err = eps bg err / 10 := by
        rw [hcf]
        ring
      linarith)
  have hPow2 := eventually_pow_two (eps bg err) (eps_pos bg herr)
  have hBlock := eventually_blockCount_pos
  have hInv := eventually_inv_log c hc
  have hCeilS := eventually_ceil_small c hc
  have hExpS := eventually_exp_small c (eps bg err / 16) hc (by
    have := eps_pos bg herr; positivity)
  have hCeilL := eventually_ceil_log (eps bg err / 16) (by
    have := eps_pos bg herr; positivity)
  have hDeepC : 0 <
      refSecant (K0 bg err) bg * (1 + CdaggerD) * A₀ * Real.exp (203 / c) := by
    have := refSecant_pos (K0 bg err) bg
    have : 0 ≤ CdaggerD := by linarith
    positivity
  have hDeep := eventually_boost
    (refSecant (K0 bg err) bg * (1 + CdaggerD) * A₀ * Real.exp (203 / c))
    (3 * eps bg err / 2) hDeepC (by have := eps_pos bg herr; positivity)
  have hAbsP := eventually_absorb_pos (dRank bg err) (eps bg err)
    (dRank_pos bg herr).le (eps_pos bg herr) (by
      have := dRank_eps bg herr
      have := eps_small bg herr
      linarith)
  have hAbsR := eventually_absorb_ret (eps bg err) (mu bg)
    (eps_pos bg herr) (mu_pos bg) (eps_mu bg herr) (mu_lt_26 bg)
  have hDiagN := hDiagEv A₀ hA0 hA0max
  have hGraphsN := hGraphs c hc
  have hSelN := hSelc c hc hcc0
  have hSel2N := hSel2c c hc hcc02
  have hFactOut := exterior_factorials (Rcut bg) (C₈ := C8of bg err CdaggerD) (C₉ := 1)
    (A := A₀) (c := c) (T := bg.T) (ε := eps bg err)
    (C8of_pos bg err (CdaggerD := CdaggerD)).le (by norm_num) hA0.le hc bg.hT.le
    (eps_pos bg herr) (eps_le_one bg herr) (by
      have hT : bg.T ≤ max bg.T 1 := le_max_left _ _
      have hC8 := (C8of_pos bg err (CdaggerD := CdaggerD)).le
      have hT : bg.T ≤ max bg.T 1 := le_max_left _ _
      have hmul : bg.T * C8of bg err CdaggerD * A₀ * Real.exp (244 / c) ≤
          max bg.T 1 * C8of bg err CdaggerD * Afact * Real.exp (244 / c) := by
        gcongr
      have hrew : max bg.T 1 * C8of bg err CdaggerD * Afact * Real.exp (244 / c) =
          eps bg err / 2 := by
        unfold Afact
        field_simp [ne_of_gt (C8of_pos bg err (CdaggerD := CdaggerD)),
          ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right bg.T 1))]
      linarith)
  have hCnt := eventually_scheme_count c (eps bg err) hc (eps_pos bg herr)
  have hSzm := eventually_scheme_size c hc hc1 (Rcut bg)
  have hScaleN := tendsto_natCast_atTop_atTop.eventually (hScale c hc)
  have hBagsN := tendsto_natCast_atTop_atTop.eventually (hBags c hc)
  have hFactN := tendsto_natCast_atTop_atTop.eventually hFactOut
  have hPrice := price_fits_num bg herr q (by simp [q, qChoice, settings])
  have hComp :
      complexity P.r (Mstop bg) (Sync.size P.g (bCyc bg)) ≤
        complexity (Rcut bg) (Mstop bg) (kCyc bg) := by
    simp [P, ranks_r bg err herr, ranks_g bg err herr, kCyc]
  have hall : ∀ᶠ n : ℕ in atTop,
      EventualFacts bg err C9 herr B c A₀ CdaggerD n := by
    filter_upwards [hReady0, hDiagSize, hLag, hExtra, hBoost1, hBoost2, hPow2,
      hBlock, hInv, hCeilS, hExpS, hCeilL, hDeep, hAbsP, hAbsR, hDiagN, hGraphsN, hSelN,
      hCnt, hSzm, hScaleN, hBagsN, hFactN, hBdry c hc]
      with n hRdy hSz hLg hEx hB1' hB2' hP2 hBl hIv hCs hEs hCl hDc hAp hAr hDn hGn hSn
        hCt hSm hSc hBg hFc hBd
    refine
      { ready := ⟨a0, rfl, hRdy⟩
        diagSize := hSz
        lag := hLg
        extra := hEx
        boostHalf := hB1'
        boostZeta := hB2'
        powTwo := hP2
        blocks := hBl
        invLog := hIv
        ceilSmall := hCs
        expSmall := hEs
        ceilLog := hCl
        deepCost := by
          convert hDc using 1
          ring
        graphs := hGn
        absorbPos := hAp
        absorbRet := hAr
        count := hCt
        size := hSm
        scale := Scale.mono_eps hSc (half_le_self (eps_pos bg herr).le)
        scaleHalf := hSc
        bags := hBg
        boundary := hBd
        family := ⟨?_⟩ }
    intro A hm hb R S hqR hqS hA0R
    have hNeq : R.N = n := by
      change (A.n : ℝ) = n
      exact_mod_cast hm.1
    have hKeq : R.K = Local.Edges.common (q.C bg.p n) := by
      simp [Trial.K, Trial.C, hqR, q, matches_profile hm, hm.1]
    have hLagR : R.lagCost (aCyc bg) := by
      unfold Trial.lagCost
      simpa [validCost, hKeq, hNeq] using hLg
    have hWord : R.wordC S stepK CdaggerD ≤ C8of bg err CdaggerD := by
      have hsec := R.secant_ref S (qChoice bg err herr) bg.H bg.M bg.E
        hqR hqS hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1
      have hK : (qChoice bg err herr).K = K0 bg err := rfl
      have href : R.secantC S = refSecant (K0 bg err) bg := by
        rw [hsec, hK]
        unfold refSecant
        ring
      unfold Trial.wordC C8of Trial.blockFactor
      rw [href]
      linarith
    have hNum := hDn hm.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.1 R S hqR hqS hA0R
    have hN1 : 1 < R.N := by
      have : 3 ≤ R.N := R.G.sample
      linarith
    have hL : 0 ≤ Real.log R.N := (Real.log_pos hN1).le
    have hFac :
        ∀ m ∈ Finset.Icc 1 ⌈c * Real.log R.N⌉₊,
          R.factWeight P c (C8of bg err CdaggerD) m ≤
            R.N ^ (if ⌈c * Real.log R.N⌉₊ ≤ m then (-40 : ℝ) else eps bg err) := by
      have hsum := hFc.2.1
      have hlast := hFc.2.2
      have hPr : P.r = (Rcut bg) := ranks_r bg err herr
      have := factWeight_of_sums (N := R.N) (c := c)
        (C₈ := C8of bg err CdaggerD) (A₀ := A₀)
        (T := A.T) (ε := eps bg err) (R := P.r) hN1
        (C8of_pos bg err (CdaggerD := CdaggerD)).le hA0.le hL
        (by simpa [hm.2.1] using bg.hT.le) (by
          simpa [hNeq, hPr, hm.2.1] using hsum)
        (by simpa [hNeq, hPr, hm.2.1] using hlast)
      intro m hmI
      simpa [Trial.factWeight, hqR, hA0R] using this m hmI
    exact ⟨hLagR, hWord, hFac, R.diagPack_of (ν := nu bg) S hNum⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hall
  refine ⟨cost c,
    { B := B, c := c, A₀ := A₀, N0 := N0
      hB := hB1, hc := hc, hc1 := hc1, hA := hA0, hA1 := hA0le1
      hRank := dRank_pos bg herr, hRankTree := dRank_lt_tree bg herr
      hTreeStar := (dTree_lt_star bg herr).le, hTree := dTree_lt_tenth bg herr
      hEpsZeta := eps_zeta bg herr, hTilt := ranks_tilt bg err herr
      hFits := hFits, hJoint := kappa_joint bg herr, hDepth := scale_depth bg herr
      hBeps := hBeps, hBk1 := hBk1, hB400 := hB400, hB100 := hB100, hAd := hAd
      hTen := ten_eps bg herr, hTwenty := twenty_eps_mu bg herr
      hMu := mu_le_one bg, hM := Mstop_pos bg, hMbd := Mstop_bound bg
      hPrice := hPrice, hComp := hComp
      hCut := hcc0.trans_le hc0cut
      hRetains := hSel2N
      hPins := hExactN }, rfl, extra, hC9B, ?_⟩
  intro n hn
  exact hN0 n hn

theorem simultaneous_selection_with (bg : Background) {err CdaggerD : ℝ}
    (herr : 0 < err) (C9of : ℝ → ℝ) (hC9 : ∀ B, 1 ≤ B → 1 ≤ C9of B)
    (hCd : 2 ≤ CdaggerD) {large : ℝ → Prop} (ev : ∀ᶠ B in atTop, large B) :
    ∃ ch : FixedChoice bg err herr,
      large ch.B ∧ 1 ≤ C9of ch.B ∧
      ∀ n ≥ ch.N0,
        EventualFacts bg err (C9of ch.B) herr ch.B ch.c ch.A₀ CdaggerD n := by
  obtain ⟨v,ch,hv,k⟩ := simultaneous_selection_cost bg herr C9of hC9 hCd ev
    (fun _ => bg.maskCost)
  subst v
  exact ⟨ch,k⟩

/-- Simultaneous choice after `B` is known. `C9` may depend on that `B`. -/
theorem simultaneous_selection_after_B (bg : Background) {err CdaggerD : ℝ}
    (herr : 0 < err) (C9of : ℝ → ℝ) (hC9 : ∀ B, 1 ≤ B → 1 ≤ C9of B)
    (hCd : 2 ≤ CdaggerD) :
    ∃ ch : FixedChoice bg err herr,
      1 ≤ C9of ch.B ∧
      ∀ n ≥ ch.N0,
        EventualFacts bg err (C9of ch.B) herr ch.B ch.c ch.A₀ CdaggerD n := by
  obtain ⟨ch, _, h⟩ := simultaneous_selection_with bg herr C9of hC9 hCd
    (Eventually.of_forall (fun _ => True.intro))
  exact ⟨ch,h⟩

/-- Simultaneous choice of every fixed parameter of §§5.4–5.5, followed by a
single threshold `N₀`. The parameters do not depend on `N`. -/
theorem simultaneous_selection (bg : Background) {err C9 CdaggerD : ℝ}
    (herr : 0 < err) (hC9 : 1 ≤ C9) (hCd : 2 ≤ CdaggerD) :
    ∃ ch : FixedChoice bg err herr,
      ∀ n ≥ ch.N0, EventualFacts bg err C9 herr ch.B ch.c ch.A₀ CdaggerD n := by
  obtain ⟨ch, _, h⟩ :=
    simultaneous_selection_after_B bg herr (fun _ => C9) (fun _ _ => hC9) hCd
  exact ⟨ch, h⟩

end
end NewtonI.Physical
