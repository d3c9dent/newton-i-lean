import NewtonI.Outside.Close
import NewtonI.Outside.Selected
import NewtonI.Outside.Solve

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

open CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open Passage Local Cover Series NewtonI.Append NewtonI.Words Timing
open NewtonI.Outside NewtonI.Outside.Scheme NewtonI.Linear
open Pair Weights Particles Prefix Trial
open scoped Classical Sym2

variable {A : Cover.Family} (R : Trial A) (S : Trial A)
variable {CdaggerD : ℝ}

lemma boostC_eq {bg : Background} {n : ℕ} (hm : Matches bg A n) :
    boostC A = bg.boost := by
  simp [boostC, incidenceC, Background.boost, hm.2.2.1, hm.2.2.2.1]

lemma smallTrees_mono {k : ℕ} {d d' : ℝ} (hd : d ≤ d')
    (h : R.smallTrees k d) : R.smallTrees k d' := by
  intro J hc ha hn
  exact (h J hc ha hn).trans
    (Real.rpow_le_rpow_of_exponent_le R.one (by linarith))

/-- Selected case of Proposition 5.4. -/
theorem outside_selected_labels (bg : Background) {err : ℝ} (herr : 0 < err)
    {B c A₀ : ℝ} {n : ℕ} {P : Ranks} {q : Settings}
    (hP : P = ranks bg err herr) (hq : q = qChoice bg err herr)
    (hc : 0 < c)
    (h10 : 10 * eps bg err ≤ 1)
    (h20 : 20 * eps bg err ≤ mu bg)
    (hmu1 : mu bg ≤ 1)
    (hMpos : 0 < Mstop bg)
    (hMbd : 40 ≤ (Mstop bg : ℝ) * (chiMin bg / 5))
    (hPrice : priceFits q bg.p stepK (dg bg err) (xi bg err)
      (eps bg err) (Rcut bg) (Mstop bg) (kCyc bg))
    (hComp : complexity P.r (Mstop bg) (Sync.size P.g (bCyc bg)) ≤
      complexity (Rcut bg) (Mstop bg) (kCyc bg))
    (hAd : Admits c (xi bg err) (bg.diagC * A₀))
    (hDiag : DiagSize q bg.p bg.pDiag c (xi bg err) bg.diagC n)
    (hExtra : extraConst stepK ≤ (n : ℝ) ^ kappa bg err)
    (hPow2 : (2 : ℝ) ≤ (n : ℝ) ^ eps bg err)
    (hBlock : 0 < blockCount (n : ℝ))
    (hCnt : (4 : ℝ) * (Nat.ceil (c * Real.log n) : ℝ) ≤ (n : ℝ) ^ eps bg err)
    (hSzm : Nat.ceil (c * Real.log n) + (Rcut bg) ≤ 200 * blockCount (n : ℝ))
    (hm : Matches bg A n) (hb : A.b = q.b n)
    (hqR : R.q = q) (hqS : S.q = q) (hA0R : R.P.a.A₀ = A₀)
    (hWord : R.wordC S stepK CdaggerD ≤ C8of bg err CdaggerD)
    (hFac : ∀ m ∈ Finset.Icc 1 ⌈c * Real.log R.N⌉₊,
      R.factWeight P c (C8of bg err CdaggerD) m ≤
        R.N ^ (if ⌈c * Real.log R.N⌉₊ ≤ m then (-40 : ℝ) else eps bg err))
    {H : (Complete A.n).Subgraph}
    (w : R.WordData S stepK CdaggerD (dg bg err))
    (tR : R.CycleData P.g (zeta bg) (dTree bg err) (aCyc bg) (bCyc bg))
    (tS : S.CycleData P.g (zeta bg) (dTree bg err) (aCyc bg) (bCyc bg))
    (hsc : Scale P.K P.r ⌈c * Real.log R.N⌉₊ P.δ R.N c B
      (complexity P.r (Mstop bg) (Sync.size P.g (bCyc bg))) (alpha bg) (eps bg err))
    (hstarR : R.starStop P c B (alpha bg) (xi bg err))
    (hstarS : S.starStop P c B (alpha bg) (xi bg err))
    (selR : Selected P.K P.g P.r P.δ (alpha bg) (eps bg err) P.ζ c B R.N
      (R.marked P.ν) H R.eventW R.partW)
    (selS : Selected P.K P.g P.r P.δ (alpha bg) (eps bg err) P.ζ c B S.N
      (S.marked P.ν) H S.eventW S.partW)
    (HR HS : Chart A) (hHR : HR.1.sub = H) (hHS : HS.1.sub = H)
    (hBR : R.Boundary P c B (alpha bg) (eps bg err) HR)
    (hBS : S.Boundary P c B (alpha bg) (eps bg err) HS)
    (hx : R.ExteriorLabels S H.verts)
    (zin : Fin A.n → ℝ → R3)
    (hmeas : ∀ i ∈ H.verts, Measurable (zin i))
    (hbnd : ∀ i ∈ H.verts, ∀ t ∈ R.commonSet S, ‖zin i t‖ ≤ 1) :
    ∃ U : R.Exterior S H,
      (∀ i ∈ H.verts, U.z i = zin i) ∧
      (∀ i t, t ∈ R.commonSet S →
        ‖U.z i t‖ₑ ≤ (R.scheme S P H c (Mstop bg) (xi bg err) false).net.sol
          (R.word S stepK) i t) ∧
      (∀ i t, t ∈ R.commonSet S →
        ‖U.z i t‖ₑ ≤ ENNReal.ofReal (R.N ^ (2 : ℝ))) ∧
      Network.For ((R.scheme S P H c (Mstop bg) (xi bg err) false).net.sol
          (R.word S stepK))
        (R.commonTime S) (ENNReal.ofReal (R.N ^ (2 : ℝ))) ∧
      (R.scheme S P H c (Mstop bg) (xi bg err) false).net.reflux
        (R.word S stepK)
        ((R.scheme S P H c (Mstop bg) (xi bg err) false).net.sol (R.word S stepK))
        (R.commonTime S) ≤
        ENNReal.ofReal (R.N ^ (-min (alpha bg) (R.L.chi / 5) / 2)) := by
  subst hP hq
  have hN1 : 1 < R.N := by
    have : 3 ≤ R.N := R.G.sample
    linarith
  have hNS : 1 < S.N := by
    change 1 < (A.n : ℝ)
    have : 3 ≤ R.N := R.G.sample
    have : R.N = (A.n : ℝ) := rfl
    linarith
  have hcertR := R.selected_certificate (P := ranks bg err herr) (H := H)
    (c := c) (B := B) (α := alpha bg) (ε := eps bg err)
    hN1 (alpha_pos bg) (eps_zeta bg herr) selR HR hHR hBR
  have hcertS := S.selected_certificate (P := ranks bg err herr) (H := H)
    (c := c) (B := B) (α := alpha bg) (ε := eps bg err)
    hNS (alpha_pos bg) (eps_zeta bg herr) selS HS hHS hBS
  have hnuR : (ranks bg err herr).ν = R.L.nu := by
    simp [Trial.L, hqR, qChoice, settings, testParams, ranks]
  have hnuS : (ranks bg err herr).ν = S.L.nu := by
    simp [Trial.L, hqS, qChoice, settings, testParams, ranks]
  have hLnu : R.L.nu = S.L.nu := by
    simp [Trial.L, hqR, hqS, qChoice, settings, testParams]
  have hchiR : R.L.chi = chiMin bg := by
    simp [Trial.L, hqR, qChoice, settings, test_chi]
  have hcl := R.crossLight_of_boundary S (P := ranks bg err herr) (c := c) (B := B)
    (α := alpha bg) (ε := eps bg err) HR HS hHR hHS hBR hBS
    (by
      have : R.L.nu = nu bg := by simp [Trial.L, hqR, qChoice, settings, testParams]
      simpa [this] using eps_nu bg herr)
    (by
      have : S.L.nu = nu bg := by simp [Trial.L, hqS, qChoice, settings, testParams]
      simpa [this] using eps_nu bg herr)
  have hang : 2 * eps bg err < 1 / 3 - 3 * R.L.chi := by
    simpa [hchiR] using eps_hang bg herr
  have hr : ∀ i j, i ∈ H.verts → j ∉ H.verts → s(i, j) ∈ R.regularSet S := by
    intro i j hi hj
    obtain ⟨hb, hbS, hw, _⟩ := hcl i j hi hj
    exact R.regular_of_light S w hb hbS hw hang
  have hF := marked_sdiff_selected_labels R S (P := ranks bg err herr) (H := H)
    (c := c) (B := B) (α := alpha bg) (ε := eps bg err)
    w.left w.right hnuR hnuS rfl hLnu hx
    (by
      have : R.L.nu = nu bg := by simp [Trial.L, hqR, qChoice, settings, testParams]
      simpa [this] using eps_nu bg herr)
    (by
      have : S.L.nu = nu bg := by simp [Trial.L, hqS, qChoice, settings, testParams]
      simpa [this] using eps_nu bg herr)
    (by
      have : R.L.nu = nu bg := by simp [Trial.L, hqR, qChoice, settings, testParams]
      simpa [this, ranks] using zeta_nu bg)
    (by
      have : S.L.nu = nu bg := by simp [Trial.L, hqS, qChoice, settings, testParams]
      simpa [this, ranks] using zeta_nu bg)
    (by
      have := eps_zeta bg herr
      have := alpha_pos bg
      change 2 * eps bg err - alpha bg < zeta bg
      linarith)
    HR HS hHR hHS hBR hBS
  have hagree := binary_sdiff_selected_labels R S (P := ranks bg err herr) (H := H)
    (c := c) (B := B) (α := alpha bg) (ε := eps bg err)
    w.left w.right hnuR hnuS hx
    (by
      have : R.L.nu = nu bg := by simp [Trial.L, hqR, qChoice, settings, testParams]
      simpa [this] using eps_nu bg herr)
    (by
      have : S.L.nu = nu bg := by simp [Trial.L, hqS, qChoice, settings, testParams]
      simpa [this] using eps_nu bg herr)
    (by
      have : R.L.nu = nu bg := by simp [Trial.L, hqR, qChoice, settings, testParams]
      simpa [this, ranks] using zeta_nu bg)
    (by
      have : S.L.nu = nu bg := by simp [Trial.L, hqS, qChoice, settings, testParams]
      simpa [this, ranks] using zeta_nu bg)
    (by
      have := eps_zeta bg herr
      have := alpha_pos bg
      change 2 * eps bg err - alpha bg < zeta bg
      linarith)
    HR HS hHR hHS hBR hBS
  exact outside_of_selection_labels R S bg herr rfl rfl hc h10 h20 hmu1 hMpos hMbd hPrice hComp
    hAd hDiag hExtra hPow2 hBlock hCnt hSzm hm hb hqR hqS hA0R hWord hFac
    w tR tS hagree hr (fun _ => hcertR.2.1) (fun _ => hcertR.2.2.1) (fun _ => hcertS.2.2.1)
    hF hsc hcertR.1 hcertS.1 (fun _ => hcertR.2.2.2) (fun _ => hcertS.2.2.2)
    (fun h => by cases h) (fun h => by cases h) hstarR hstarS hx zin hmeas hbnd

/-- Deep case of Proposition 5.4. -/
theorem outside_deep_labels (bg : Background) {err : ℝ} (herr : 0 < err)
    {B c A₀ : ℝ} {n : ℕ} {P : Ranks} {q : Settings}
    (hP : P = ranks bg err herr) (hq : q = qChoice bg err herr)
    (hc : 0 < c)
    (h10 : 10 * eps bg err ≤ 1)
    (h20 : 20 * eps bg err ≤ mu bg)
    (hmu1 : mu bg ≤ 1)
    (hMpos : 0 < Mstop bg)
    (hMbd : 40 ≤ (Mstop bg : ℝ) * (chiMin bg / 5))
    (hPrice : priceFits q bg.p stepK (dg bg err) (xi bg err)
      (eps bg err) (Rcut bg) (Mstop bg) (kCyc bg))
    (hComp : complexity P.r (Mstop bg) (Sync.size P.g (bCyc bg)) ≤
      complexity (Rcut bg) (Mstop bg) (kCyc bg))
    (hAd : Admits c (xi bg err) (bg.diagC * A₀))
    (hDiag : DiagSize q bg.p bg.pDiag c (xi bg err) bg.diagC n)
    (hExtra : extraConst stepK ≤ (n : ℝ) ^ kappa bg err)
    (hPow2 : (2 : ℝ) ≤ (n : ℝ) ^ eps bg err)
    (hBlock : 0 < blockCount (n : ℝ))
    (hCnt : (4 : ℝ) * (Nat.ceil (c * Real.log n) : ℝ) ≤ (n : ℝ) ^ eps bg err)
    (hSzm : Nat.ceil (c * Real.log n) + (Rcut bg) ≤ 200 * blockCount (n : ℝ))
    (hm : Matches bg A n) (hb : A.b = q.b n)
    (hqR : R.q = q) (hqS : S.q = q) (hA0R : R.P.a.A₀ = A₀)
    (hWord : R.wordC S stepK CdaggerD ≤ C8of bg err CdaggerD)
    (hFac : ∀ m ∈ Finset.Icc 1 ⌈c * Real.log R.N⌉₊,
      R.factWeight P c (C8of bg err CdaggerD) m ≤
        R.N ^ (if ⌈c * Real.log R.N⌉₊ ≤ m then (-40 : ℝ) else eps bg err))
    {H : (Complete A.n).Subgraph}
    (w : R.WordData S stepK CdaggerD (dg bg err))
    (tR : R.CycleData P.g (zeta bg) (dTree bg err) (aCyc bg) (bCyc bg))
    (tS : S.CycleData P.g (zeta bg) (dTree bg err) (aCyc bg) (bCyc bg))
    (hsc : Scale P.K P.r ⌈c * Real.log R.N⌉₊ P.δ R.N c B
      (complexity P.r (Mstop bg) (Sync.size P.g (bCyc bg))) (alpha bg) (eps bg err))
    (hrR : R.rankControl P c B) (hrS : S.rankControl P c B)
    (hstarR : R.starStop P c B (alpha bg) (xi bg err))
    (hstarS : S.starStop P c B (alpha bg) (xi bg err))
    (hdR : R.DeepSet H) (hdS : S.DeepSet H)
    (htreeR : R.smallTrees 2 (dTree bg err)) (htreeS : S.smallTrees 2 (dTree bg err))
    (hboost : bg.boost * Real.log R.N ≤ R.N ^ (eps bg err / 2 - 2 * cf bg err))
    (hboostζ : bg.boost * Real.log R.N ≤
      R.N ^ (zeta bg - deltaStar bg - 2 * cf bg err))
    (hx : R.ExteriorLabels S H.verts)
    (zin : Fin A.n → ℝ → R3)
    (hmeas : ∀ i ∈ H.verts, Measurable (zin i))
    (hbnd : ∀ i ∈ H.verts, ∀ t ∈ R.commonSet S, ‖zin i t‖ ≤ 1) :
    ∃ U : R.Exterior S H,
      (∀ i ∈ H.verts, U.z i = zin i) ∧
      (∀ i t, t ∈ R.commonSet S →
        ‖U.z i t‖ₑ ≤ (R.scheme S P H c (Mstop bg) (xi bg err) true).net.sol
          (R.word S stepK) i t) ∧
      (∀ i t, t ∈ R.commonSet S →
        ‖U.z i t‖ₑ ≤ ENNReal.ofReal (R.N ^ (2 : ℝ))) ∧
      Network.For ((R.scheme S P H c (Mstop bg) (xi bg err) true).net.sol
          (R.word S stepK))
        (R.commonTime S) (ENNReal.ofReal (R.N ^ (2 : ℝ))) ∧
      (R.scheme S P H c (Mstop bg) (xi bg err) true).net.reflux
        (R.word S stepK)
        ((R.scheme S P H c (Mstop bg) (xi bg err) true).net.sol (R.word S stepK))
        (R.commonTime S) ≤
        ENNReal.ofReal (R.N ^ (-min (alpha bg) (R.L.chi / 5) / 2)) := by
  subst hP hq
  have hcR : R.q.c ≤ 1 / 10 := by
    simpa [hqR, qChoice, settings] using cf_tenth bg herr
  have hcS : S.q.c ≤ 1 / 10 := by
    simpa [hqS, qChoice, settings] using cf_tenth bg herr
  have hcfR : R.q.c = cf bg err := by simp [hqR, qChoice, settings]
  have hcfS : S.q.c = cf bg err := by simp [hqS, qChoice, settings]
  have hδR : R.L.deltaStar = deltaStar bg := by
    simp [Trial.L, hqR, qChoice, settings, testParams]
  have hδS : S.L.deltaStar = deltaStar bg := by
    simp [Trial.L, hqS, qChoice, settings, testParams]
  have hboostC : boostC A = bg.boost := boostC_eq hm
  have hNeq : R.N = S.N := rfl
  have htreeRstar : R.smallTrees 2 R.L.deltaStar := by
    simpa [hδR] using smallTrees_mono R (dTree_lt_star bg herr).le htreeR
  have htreeSstar : S.smallTrees 2 S.L.deltaStar := by
    simpa [hδS] using smallTrees_mono S (dTree_lt_star bg herr).le htreeS
  have hpairsR := R.pairs_of_deep (P := ranks bg err herr) (H := H)
    w.left w.tl hcR (by simp [Trial.L, hqR, qChoice, settings, testParams, ranks])
    htreeRstar (by simpa [hcfR] using two_cf bg herr)
    (by simpa [hboostC, hcfR, hqR, qChoice, settings] using
      (show boostC A * Real.log R.N ≤ R.N ^ (eps bg err - 2 * cf bg err) from by
        have hε := eps_pos bg herr
        have hcf := cf_pos bg herr
        have hmono : R.N ^ (eps bg err / 2 - 2 * cf bg err) ≤
            R.N ^ (eps bg err - 2 * cf bg err) :=
          Real.rpow_le_rpow_of_exponent_le R.one (by linarith)
        simpa [hboostC] using hboost.trans hmono))
    (by simpa [hboostC, hcfR, hδR, ranks] using hboostζ) hdR
  have hpairsS := S.pairs_of_deep (P := ranks bg err herr) (H := H)
    w.right w.tr hcS (by simp [Trial.L, hqS, qChoice, settings, testParams, ranks])
    htreeSstar (by simpa [hcfS] using two_cf bg herr)
    (by
      have hε := eps_pos bg herr
      have hmono : S.N ^ (eps bg err / 2 - 2 * cf bg err) ≤
          S.N ^ (eps bg err - 2 * cf bg err) :=
        Real.rpow_le_rpow_of_exponent_le S.one (by linarith)
      have : bg.boost * Real.log S.N ≤ S.N ^ (eps bg err / 2 - 2 * cf bg err) := by
        simpa [show S.N = R.N from rfl] using hboost
      simpa [hboostC, hcfS] using (this.trans hmono))
    (by simpa [hboostC, hcfS, hδS, ranks, show S.N = R.N from rfl] using hboostζ) hdS
  have hnuR : (ranks bg err herr).ν = R.L.nu := by
    simp [Trial.L, hqR, qChoice, settings, testParams, ranks]
  have hnuS : (ranks bg err herr).ν = S.L.nu := by
    simp [Trial.L, hqS, qChoice, settings, testParams, ranks]
  have hLnu : R.L.nu = S.L.nu := by
    simp [Trial.L, hqR, hqS, qChoice, settings, testParams]
  have hchiR : R.L.chi = chiMin bg := by
    simp [Trial.L, hqR, qChoice, settings, test_chi]
  have hcl := R.crossLight_of_deep S (δtree := dTree bg err)
    w.left w.right w.tl w.tr hcR hcS hdR hdS
    (by simpa [hcfR] using four_cf bg herr)
    (by simpa [hcfS] using four_cf bg herr)
    htreeR htreeS
    (dTree_eps bg herr)
    (by simpa [hboostC, hcfR] using hboost)
    (by simpa [hboostC, hcfS, show S.N = R.N from rfl] using hboost)
    (by
      have : R.L.nu = nu bg := by simp [Trial.L, hqR, qChoice, settings, testParams]
      simpa [this] using eps_nu bg herr)
    (by
      have : S.L.nu = nu bg := by simp [Trial.L, hqS, qChoice, settings, testParams]
      simpa [this] using eps_nu bg herr)
  have hang : 2 * eps bg err < 1 / 3 - 3 * R.L.chi := by
    simpa [hchiR] using eps_hang bg herr
  have hr : ∀ i j, i ∈ H.verts → j ∉ H.verts → s(i, j) ∈ R.regularSet S := by
    intro i j hi hj
    obtain ⟨hb, hbS, hw, _⟩ := hcl i j hi hj
    exact R.regular_of_light S w hb hbS hw hang
  have hF := marked_sdiff_deep_labels R S (P := ranks bg err herr) (H := H)
    w.left w.right w.tl w.tr hcR hcS hnuR hnuS rfl hLnu hx
    (by
      have : R.L.nu = nu bg := by simp [Trial.L, hqR, qChoice, settings, testParams]
      simpa [this, ranks] using zeta_nu bg)
    (by
      have : S.L.nu = nu bg := by simp [Trial.L, hqS, qChoice, settings, testParams]
      simpa [this, ranks] using zeta_nu bg)
    htreeRstar htreeSstar
    (by simpa [hboostC, hcfR, hδR, ranks] using hboostζ)
    (by simpa [hboostC, hcfS, hδS, ranks, show S.N = R.N from rfl] using hboostζ)
    hdR hdS
  have hagree := binary_sdiff_deep_labels R S (P := ranks bg err herr) (H := H)
    w.left w.right w.tl w.tr hcR hcS hnuR hnuS hx
    (by
      have : R.L.nu = nu bg := by simp [Trial.L, hqR, qChoice, settings, testParams]
      simpa [this, ranks] using zeta_nu bg)
    (by
      have : S.L.nu = nu bg := by simp [Trial.L, hqS, qChoice, settings, testParams]
      simpa [this, ranks] using zeta_nu bg)
    htreeRstar htreeSstar
    (by simpa [hboostC, hcfR, hδR, ranks] using hboostζ)
    (by simpa [hboostC, hcfS, hδS, ranks, show S.N = R.N from rfl] using hboostζ)
    hdR hdS
  exact outside_of_selection_labels R S bg herr rfl rfl hc h10 h20 hmu1 hMpos hMbd hPrice hComp
    hAd hDiag hExtra hPow2 hBlock hCnt hSzm hm hb hqR hqS hA0R hWord hFac
    w tR tS hagree hr (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    hF hsc hrR hrS (fun h => by cases h) (fun h => by cases h)
    (fun _ => hpairsR) (fun _ => hpairsS) hstarR hstarS hx zin hmeas hbnd

/- Specializations to identical exterior phases. -/
theorem outside_selected (bg : Background) {err : ℝ} (herr : 0 < err)
    {B c A₀ : ℝ} {n : ℕ} {P : Ranks} {q : Settings}
    (hP : P = ranks bg err herr) (hq : q = qChoice bg err herr)
    (hc : 0 < c)
    (h10 : 10 * eps bg err ≤ 1)
    (h20 : 20 * eps bg err ≤ mu bg)
    (hmu1 : mu bg ≤ 1)
    (hMpos : 0 < Mstop bg)
    (hMbd : 40 ≤ (Mstop bg : ℝ) * (chiMin bg / 5))
    (hPrice : priceFits q bg.p stepK (dg bg err) (xi bg err)
      (eps bg err) (Rcut bg) (Mstop bg) (kCyc bg))
    (hComp : complexity P.r (Mstop bg) (Sync.size P.g (bCyc bg)) ≤
      complexity (Rcut bg) (Mstop bg) (kCyc bg))
    (hAd : Admits c (xi bg err) (bg.diagC * A₀))
    (hDiag : DiagSize q bg.p bg.pDiag c (xi bg err) bg.diagC n)
    (hExtra : extraConst stepK ≤ (n : ℝ) ^ kappa bg err)
    (hPow2 : (2 : ℝ) ≤ (n : ℝ) ^ eps bg err)
    (hBlock : 0 < blockCount (n : ℝ))
    (hCnt : (4 : ℝ) * (Nat.ceil (c * Real.log n) : ℝ) ≤ (n : ℝ) ^ eps bg err)
    (hSzm : Nat.ceil (c * Real.log n) + (Rcut bg) ≤ 200 * blockCount (n : ℝ))
    (hm : Matches bg A n) (hb : A.b = q.b n)
    (hqR : R.q = q) (hqS : S.q = q) (hA0R : R.P.a.A₀ = A₀)
    (hWord : R.wordC S stepK CdaggerD ≤ C8of bg err CdaggerD)
    (hFac : ∀ m ∈ Finset.Icc 1 ⌈c * Real.log R.N⌉₊,
      R.factWeight P c (C8of bg err CdaggerD) m ≤
        R.N ^ (if ⌈c * Real.log R.N⌉₊ ≤ m then (-40 : ℝ) else eps bg err))
    {H : (Complete A.n).Subgraph}
    (w : R.WordData S stepK CdaggerD (dg bg err))
    (tR : R.CycleData P.g (zeta bg) (dTree bg err) (aCyc bg) (bCyc bg))
    (tS : S.CycleData P.g (zeta bg) (dTree bg err) (aCyc bg) (bCyc bg))
    (hsc : Scale P.K P.r ⌈c * Real.log R.N⌉₊ P.δ R.N c B
      (complexity P.r (Mstop bg) (Sync.size P.g (bCyc bg))) (alpha bg) (eps bg err))
    (hstarR : R.starStop P c B (alpha bg) (xi bg err))
    (hstarS : S.starStop P c B (alpha bg) (xi bg err))
    (selR : Selected P.K P.g P.r P.δ (alpha bg) (eps bg err) P.ζ c B R.N
      (R.marked P.ν) H R.eventW R.partW)
    (selS : Selected P.K P.g P.r P.δ (alpha bg) (eps bg err) P.ζ c B S.N
      (S.marked P.ν) H S.eventW S.partW)
    (HR HS : Chart A) (hHR : HR.1.sub = H) (hHS : HS.1.sub = H)
    (hBR : R.Boundary P c B (alpha bg) (eps bg err) HR)
    (hBS : S.Boundary P c B (alpha bg) (eps bg err) HS)
    (hx : ∀ i, i ∉ H.verts → R.P.x i = S.P.x i)
    (zin : Fin A.n → ℝ → R3)
    (hmeas : ∀ i ∈ H.verts, Measurable (zin i))
    (hbnd : ∀ i ∈ H.verts, ∀ t ∈ R.commonSet S, ‖zin i t‖ ≤ 1) :
    ∃ U : R.Exterior S H,
      (∀ i ∈ H.verts, U.z i = zin i) ∧
      (∀ i t, t ∈ R.commonSet S →
        ‖U.z i t‖ₑ ≤ (R.scheme S P H c (Mstop bg) (xi bg err) false).net.sol
          (R.word S stepK) i t) ∧
      (∀ i t, t ∈ R.commonSet S →
        ‖U.z i t‖ₑ ≤ ENNReal.ofReal (R.N ^ (2 : ℝ))) ∧
      Network.For ((R.scheme S P H c (Mstop bg) (xi bg err) false).net.sol
          (R.word S stepK))
        (R.commonTime S) (ENNReal.ofReal (R.N ^ (2 : ℝ))) ∧
      (R.scheme S P H c (Mstop bg) (xi bg err) false).net.reflux
        (R.word S stepK)
        ((R.scheme S P H c (Mstop bg) (xi bg err) false).net.sol (R.word S stepK))
        (R.commonTime S) ≤
        ENNReal.ofReal (R.N ^ (-min (alpha bg) (R.L.chi / 5) / 2)) :=
  outside_selected_labels (CdaggerD := CdaggerD) R S bg herr hP hq hc h10 h20 hmu1 hMpos hMbd hPrice
    hComp hAd hDiag hExtra hPow2 hBlock hCnt hSzm hm hb hqR hqS hA0R hWord hFac w tR tS hsc hstarR hstarS
    selR selS HR HS hHR hHS hBR hBS (Trial.ext_init R S H.verts hx) zin hmeas hbnd

theorem outside_deep (bg : Background) {err : ℝ} (herr : 0 < err)
    {B c A₀ : ℝ} {n : ℕ} {P : Ranks} {q : Settings}
    (hP : P = ranks bg err herr) (hq : q = qChoice bg err herr)
    (hc : 0 < c)
    (h10 : 10 * eps bg err ≤ 1)
    (h20 : 20 * eps bg err ≤ mu bg)
    (hmu1 : mu bg ≤ 1)
    (hMpos : 0 < Mstop bg)
    (hMbd : 40 ≤ (Mstop bg : ℝ) * (chiMin bg / 5))
    (hPrice : priceFits q bg.p stepK (dg bg err) (xi bg err)
      (eps bg err) (Rcut bg) (Mstop bg) (kCyc bg))
    (hComp : complexity P.r (Mstop bg) (Sync.size P.g (bCyc bg)) ≤
      complexity (Rcut bg) (Mstop bg) (kCyc bg))
    (hAd : Admits c (xi bg err) (bg.diagC * A₀))
    (hDiag : DiagSize q bg.p bg.pDiag c (xi bg err) bg.diagC n)
    (hExtra : extraConst stepK ≤ (n : ℝ) ^ kappa bg err)
    (hPow2 : (2 : ℝ) ≤ (n : ℝ) ^ eps bg err)
    (hBlock : 0 < blockCount (n : ℝ))
    (hCnt : (4 : ℝ) * (Nat.ceil (c * Real.log n) : ℝ) ≤ (n : ℝ) ^ eps bg err)
    (hSzm : Nat.ceil (c * Real.log n) + (Rcut bg) ≤ 200 * blockCount (n : ℝ))
    (hm : Matches bg A n) (hb : A.b = q.b n)
    (hqR : R.q = q) (hqS : S.q = q) (hA0R : R.P.a.A₀ = A₀)
    (hWord : R.wordC S stepK CdaggerD ≤ C8of bg err CdaggerD)
    (hFac : ∀ m ∈ Finset.Icc 1 ⌈c * Real.log R.N⌉₊,
      R.factWeight P c (C8of bg err CdaggerD) m ≤
        R.N ^ (if ⌈c * Real.log R.N⌉₊ ≤ m then (-40 : ℝ) else eps bg err))
    {H : (Complete A.n).Subgraph}
    (w : R.WordData S stepK CdaggerD (dg bg err))
    (tR : R.CycleData P.g (zeta bg) (dTree bg err) (aCyc bg) (bCyc bg))
    (tS : S.CycleData P.g (zeta bg) (dTree bg err) (aCyc bg) (bCyc bg))
    (hsc : Scale P.K P.r ⌈c * Real.log R.N⌉₊ P.δ R.N c B
      (complexity P.r (Mstop bg) (Sync.size P.g (bCyc bg))) (alpha bg) (eps bg err))
    (hrR : R.rankControl P c B) (hrS : S.rankControl P c B)
    (hstarR : R.starStop P c B (alpha bg) (xi bg err))
    (hstarS : S.starStop P c B (alpha bg) (xi bg err))
    (hdR : R.DeepSet H) (hdS : S.DeepSet H)
    (htreeR : R.smallTrees 2 (dTree bg err)) (htreeS : S.smallTrees 2 (dTree bg err))
    (hboost : bg.boost * Real.log R.N ≤ R.N ^ (eps bg err / 2 - 2 * cf bg err))
    (hboostζ : bg.boost * Real.log R.N ≤
      R.N ^ (zeta bg - deltaStar bg - 2 * cf bg err))
    (hx : ∀ i, i ∉ H.verts → R.P.x i = S.P.x i)
    (zin : Fin A.n → ℝ → R3)
    (hmeas : ∀ i ∈ H.verts, Measurable (zin i))
    (hbnd : ∀ i ∈ H.verts, ∀ t ∈ R.commonSet S, ‖zin i t‖ ≤ 1) :
    ∃ U : R.Exterior S H,
      (∀ i ∈ H.verts, U.z i = zin i) ∧
      (∀ i t, t ∈ R.commonSet S →
        ‖U.z i t‖ₑ ≤ (R.scheme S P H c (Mstop bg) (xi bg err) true).net.sol
          (R.word S stepK) i t) ∧
      (∀ i t, t ∈ R.commonSet S →
        ‖U.z i t‖ₑ ≤ ENNReal.ofReal (R.N ^ (2 : ℝ))) ∧
      Network.For ((R.scheme S P H c (Mstop bg) (xi bg err) true).net.sol
          (R.word S stepK))
        (R.commonTime S) (ENNReal.ofReal (R.N ^ (2 : ℝ))) ∧
      (R.scheme S P H c (Mstop bg) (xi bg err) true).net.reflux
        (R.word S stepK)
        ((R.scheme S P H c (Mstop bg) (xi bg err) true).net.sol (R.word S stepK))
        (R.commonTime S) ≤
        ENNReal.ofReal (R.N ^ (-min (alpha bg) (R.L.chi / 5) / 2)) :=
  outside_deep_labels (CdaggerD := CdaggerD) R S bg herr hP hq hc h10 h20 hmu1 hMpos hMbd hPrice hComp
    hAd hDiag hExtra hPow2 hBlock hCnt hSzm hm hb hqR hqS hA0R hWord hFac w tR tS hsc hrR hrS hstarR
    hstarS hdR hdS htreeR htreeS hboost hboostζ (Trial.ext_init R S H.verts hx) zin hmeas hbnd

end
end NewtonI.Physical
