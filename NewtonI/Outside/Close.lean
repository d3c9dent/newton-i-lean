import NewtonI.Outside.Direct
import NewtonI.Parameters.Main
import NewtonI.Outside.Setup
import NewtonI.Outside.Dual

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

open CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open Passage Local Cover Series NewtonI.Append NewtonI.Words Timing
open NewtonI.Outside NewtonI.Outside.Scheme
open Pair Weights Particles Prefix Trial
open scoped Classical Sym2

variable {A : Cover.Family} (R : Trial A) (S : Trial A)
variable {CdaggerD : ℝ}

/-- Numerical closure of Proposition 5.4 at already selected parameters. -/
theorem outside_of_selection_labels (bg : Background) {err : ℝ} (herr : 0 < err)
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
    {H : (Complete A.n).Subgraph} {deep : Bool}
    (w : R.WordData S stepK CdaggerD (dg bg err))
    (tR : R.CycleData P.g (zeta bg) (dTree bg err) (aCyc bg) (bCyc bg))
    (tS : S.CycleData P.g (zeta bg) (dTree bg err) (aCyc bg) (bCyc bg))
    (hagree : ∀ e, ¬ e.IsDiag → e ∉ H.edgeSet →
      (e ∈ R.binarySet ↔ e ∈ S.binarySet))
    (hr : ∀ i j, i ∈ H.verts → j ∉ H.verts → s(i, j) ∈ R.regularSet S)
    (hconn : deep = false → H.Connected)
    (hrank : deep = false → exteriorRank (R.marked P.ν) H < P.g)
    (hrankS : deep = false → exteriorRank (S.marked P.ν) H < P.g)
    (hF : R.marked P.ν \ H.edgeSet.toFinset = S.marked P.ν \ H.edgeSet.toFinset)
    (hsc : Scale P.K P.r ⌈c * Real.log R.N⌉₊ P.δ R.N c B
      (complexity P.r (Mstop bg) (Sync.size P.g (bCyc bg))) (alpha bg) (eps bg err))
    (hrR : R.rankControl P c B) (hrS : S.rankControl P c B)
    (hwitR : deep = false → Witness P.K P.r P.δ R.N (R.N ^ P.ζ) c B
      (alpha bg) (eps bg err) H (R.marked P.ν) R.eventW R.partW)
    (hwitS : deep = false → Witness P.K P.r P.δ S.N (S.N ^ P.ζ) c B
      (alpha bg) (eps bg err) H (S.marked P.ν) S.eventW S.partW)
    (hpairsR : deep = true → Pairs H (R.marked P.ν) (R.N ^ P.ζ) (R.N ^ (1 - eps bg err)) R.eventW)
    (hpairsS : deep = true → Pairs H (S.marked P.ν) (S.N ^ P.ζ) (S.N ^ (1 - eps bg err)) S.eventW)
    (hstarR : R.starStop P c B (alpha bg) (xi bg err))
    (hstarS : S.starStop P c B (alpha bg) (xi bg err))
    (hx : R.ExteriorLabels S H.verts)
    (zin : Fin A.n → ℝ → R3)
    (hmeas : ∀ i ∈ H.verts, Measurable (zin i))
    (hbnd : ∀ i ∈ H.verts, ∀ t ∈ R.commonSet S, ‖zin i t‖ ≤ 1) :
    ∃ U : R.Exterior S H,
      (∀ i ∈ H.verts, U.z i = zin i) ∧
      (∀ i t, t ∈ R.commonSet S →
        ‖U.z i t‖ₑ ≤ (R.scheme S P H c (Mstop bg) (xi bg err) deep).net.sol
          (R.word S stepK) i t) ∧
      (∀ i t, t ∈ R.commonSet S →
        ‖U.z i t‖ₑ ≤ ENNReal.ofReal (R.N ^ (2 : ℝ))) ∧
      Network.For ((R.scheme S P H c (Mstop bg) (xi bg err) deep).net.sol
          (R.word S stepK))
        (R.commonTime S) (ENNReal.ofReal (R.N ^ (2 : ℝ))) ∧
      (R.scheme S P H c (Mstop bg) (xi bg err) deep).net.reflux
        (R.word S stepK)
        ((R.scheme S P H c (Mstop bg) (xi bg err) deep).net.sol (R.word S stepK))
        (R.commonTime S) ≤
        ENNReal.ofReal (R.N ^ (-min (alpha bg) (R.L.chi / 5) / 2)) := by
  subst hP hq
  have hNeq : R.N = n := by
    change (A.n : ℝ) = n
    exact_mod_cast hm.1
  have hN1 : 1 < R.N := by
    have : 3 ≤ R.N := R.G.sample
    linarith
  have hlog : 0 < Real.log R.N := Real.log_pos hN1
  have hchi : R.L.chi = chiMin bg := by
    simp [Trial.L, hqR, qChoice, settings, test_chi]
  have hnu : (ranks bg err herr).ν = R.L.nu := by
    simp [Trial.L, hqR, qChoice, settings, testParams, ranks]
  have hmu : min (alpha bg) (R.L.chi / 5) = mu bg := by
    simp [hchi, mu]
  have hval := R.scheme_valid S (P := ranks bg err herr) (H := H) (d := c)
    (M := Mstop bg) (ξ := xi bg err) (deep := deep) hnu (xi_pos bg herr).le
    (R.word_matching_local S w hagree) hr hconn
  have hlim := R.limits_scheme S (P := ranks bg err herr) (H := H) (d := c)
    (M := Mstop bg) (ξ := xi bg err) (deep := deep) hc hMpos hlog hrank
  have hsz :
      (R.scheme S (ranks bg err herr) H c (Mstop bg) (xi bg err) deep).r.n +
        (ranks bg err herr).r ≤ 200 * blockCount R.N := by
    simpa [scheme, rules, ranks_r bg err herr, hNeq] using hSzm
  have hcst : extraConst stepK ≤ A.b := by
    simpa [hb, Settings.b, qChoice, settings] using hExtra
  have hf :
      priceFits R.q (profilePower A) stepK (dg bg err) (xi bg err) (eps bg err)
        (ranks bg err herr).r (Mstop bg)
        (Sync.size (ranks bg err herr).g (bCyc bg)) := by
    simpa [hqR, matches_profile hm, ranks_r bg err herr, ranks_g bg err herr,
      kCyc] using hPrice
  have hC :
      complexity (ranks bg err herr).r (Mstop bg)
        (Sync.size (ranks bg err herr).g (bCyc bg)) ≤
        complexity (ranks bg err herr).r (Mstop bg)
          (Sync.size (ranks bg err herr).g (bCyc bg)) :=
    le_rfl
  have hAllow : Allowance R.N c (xi bg err) := by
    simpa [hNeq] using hDiag.1
  have hpow : A.b ^ diagPower A ≤ R.N ^ (xi bg err / 8) := by
    simpa [hb, Settings.b, matches_diagPower hm, hNeq] using hDiag.2.2.1
  have hAdR : Admits c (xi bg err) (diagCost A * R.P.a.A₀) := by
    simpa [matches_diagCost hm, hA0R] using hAd
  have hAdS : Admits c (xi bg err) (diagCost A * S.P.a.A₀) := by
    simpa [w.cost] using hAdR
  have hnA : A.n = n := hm.1
  have hdiagR : R.diagSize c (xi bg err) := by
    simpa [diagSize, hqR, matches_profile hm, matches_diagPower hm,
      matches_diagCost hm, hnA, hNeq] using hDiag
  have hdiagS : S.diagSize c (xi bg err) := by
    simpa [diagSize, hqS, matches_profile hm, matches_diagPower hm,
      matches_diagCost hm, hnA, show S.N = (n : ℝ) by
        change (A.n : ℝ) = n
        exact_mod_cast hm.1] using hDiag
  have readyR := R.diag_ready w.left hnu hstarR hAdR hdiagR
  have readyS := S.diag_ready w.right (by
      simp [Trial.L, hqS, qChoice, settings, testParams, ranks]) hstarS hAdS hdiagS
  have hcnt :
      (4 : ℝ) * ((R.scheme S (ranks bg err herr) H c (Mstop bg)
        (xi bg err) deep).r.n : ℝ) ≤ R.N ^ eps bg err := by
    simpa [scheme, rules, hNeq] using hCnt
  have hMchi : 40 ≤ (Mstop bg : ℝ) * (R.L.chi / 5) := by
    simpa [hchi] using hMbd
  have htwo : 2 ≤ R.N ^ eps bg err := by
    simpa [hNeq] using hPow2
  have hblock : 0 < blockCount R.N := by
    simpa [hNeq] using hBlock
  exact R.outside_signed_direct_labels S
    (xi_pos bg herr).le (by unfold stepK; norm_num) readyR readyS hAllow hpow hx
    zin hmeas hbnd w tR tS hagree hval hlim (R.common_short S) hsz hcst hf hC
    (R.weights_of S hval hlim hsc (alpha_pos bg) (eps_le_one bg herr) R.one hrR hwitR hpairsR)
    (weights_of_right R S
      (cert_valid R S (by
          simp [Trial.L, hqS, qChoice, settings, testParams, ranks])
        (xi_pos bg herr).le hagree (R.word_matching_local S w hagree) hr hconn)
      (cert_limits R S hc hMpos hlog hrankS) hsc (alpha_pos bg) (eps_le_one bg herr)
      S.one rfl hrS hwitS hpairsS)
    hF hrankS hblock stepK_nn hWord hlog.le rfl hFac hN1 (alpha_pos bg).le
    (eps_pos bg herr) (eps_eighth bg herr) hMchi hcnt R.one h10
    (by simpa [hmu] using mu_pos bg) (by simpa [hmu] using hmu1)
    (by simpa [hmu] using h20) htwo

/- Specializations to identical exterior phases. -/
theorem outside_of_selection (bg : Background) {err : ℝ} (herr : 0 < err)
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
    {H : (Complete A.n).Subgraph} {deep : Bool}
    (w : R.WordData S stepK CdaggerD (dg bg err))
    (tR : R.CycleData P.g (zeta bg) (dTree bg err) (aCyc bg) (bCyc bg))
    (tS : S.CycleData P.g (zeta bg) (dTree bg err) (aCyc bg) (bCyc bg))
    (hagree : ∀ e, ¬ e.IsDiag → e ∉ H.edgeSet →
      (e ∈ R.binarySet ↔ e ∈ S.binarySet))
    (hr : ∀ i j, i ∈ H.verts → j ∉ H.verts → s(i, j) ∈ R.regularSet S)
    (hconn : deep = false → H.Connected)
    (hrank : deep = false → exteriorRank (R.marked P.ν) H < P.g)
    (hrankS : deep = false → exteriorRank (S.marked P.ν) H < P.g)
    (hF : R.marked P.ν \ H.edgeSet.toFinset = S.marked P.ν \ H.edgeSet.toFinset)
    (hsc : Scale P.K P.r ⌈c * Real.log R.N⌉₊ P.δ R.N c B
      (complexity P.r (Mstop bg) (Sync.size P.g (bCyc bg))) (alpha bg) (eps bg err))
    (hrR : R.rankControl P c B) (hrS : S.rankControl P c B)
    (hwitR : deep = false → Witness P.K P.r P.δ R.N (R.N ^ P.ζ) c B
      (alpha bg) (eps bg err) H (R.marked P.ν) R.eventW R.partW)
    (hwitS : deep = false → Witness P.K P.r P.δ S.N (S.N ^ P.ζ) c B
      (alpha bg) (eps bg err) H (S.marked P.ν) S.eventW S.partW)
    (hpairsR : deep = true → Pairs H (R.marked P.ν) (R.N ^ P.ζ) (R.N ^ (1 - eps bg err)) R.eventW)
    (hpairsS : deep = true → Pairs H (S.marked P.ν) (S.N ^ P.ζ) (S.N ^ (1 - eps bg err)) S.eventW)
    (hstarR : R.starStop P c B (alpha bg) (xi bg err))
    (hstarS : S.starStop P c B (alpha bg) (xi bg err))
    (hx : ∀ i, i ∉ H.verts → R.P.x i = S.P.x i)
    (zin : Fin A.n → ℝ → R3)
    (hmeas : ∀ i ∈ H.verts, Measurable (zin i))
    (hbnd : ∀ i ∈ H.verts, ∀ t ∈ R.commonSet S, ‖zin i t‖ ≤ 1) :
    ∃ U : R.Exterior S H,
      (∀ i ∈ H.verts, U.z i = zin i) ∧
      (∀ i t, t ∈ R.commonSet S →
        ‖U.z i t‖ₑ ≤ (R.scheme S P H c (Mstop bg) (xi bg err) deep).net.sol
          (R.word S stepK) i t) ∧
      (∀ i t, t ∈ R.commonSet S →
        ‖U.z i t‖ₑ ≤ ENNReal.ofReal (R.N ^ (2 : ℝ))) ∧
      Network.For ((R.scheme S P H c (Mstop bg) (xi bg err) deep).net.sol
          (R.word S stepK))
        (R.commonTime S) (ENNReal.ofReal (R.N ^ (2 : ℝ))) ∧
      (R.scheme S P H c (Mstop bg) (xi bg err) deep).net.reflux
        (R.word S stepK)
        ((R.scheme S P H c (Mstop bg) (xi bg err) deep).net.sol (R.word S stepK))
        (R.commonTime S) ≤
        ENNReal.ofReal (R.N ^ (-min (alpha bg) (R.L.chi / 5) / 2)) :=
  outside_of_selection_labels (CdaggerD := CdaggerD) R S bg herr hP hq hc h10 h20 hmu1 hMpos hMbd hPrice
    hComp hAd hDiag hExtra hPow2 hBlock hCnt hSzm hm hb hqR hqS hA0R hWord hFac w tR tS hagree hr hconn
    hrank hrankS hF hsc hrR hrS hwitR hwitS hpairsR hpairsS hstarR hstarS (Trial.ext_init R S H.verts hx)
    zin hmeas hbnd

end
end NewtonI.Physical
