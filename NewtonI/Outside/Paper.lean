import NewtonI.Outside.Entries
import NewtonI.Diagonal.Eventual

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

open CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open Passage Local Cover Series NewtonI.Append NewtonI.Words Timing
open NewtonI.Outside NewtonI.Outside.Scheme NewtonI.Linear NewtonI.Linear.System
open Pair Weights Particles Prefix Trial
open scoped Classical Sym2

variable {A : Cover.Family} (R : Trial A) (S : Trial A)
variable {CdaggerD : ℝ}
variable {H : (Complete A.n).Subgraph}

/-- Exterior phase of a signed solution. -/
def exteriorPhase (U : R.Exterior S H) (t : ℝ) :
    ExtVec (A := A) H × ExtVec (A := A) H :=
  (fun i => U.z i.1 t, fun i => U.v i.1 t)

lemma exteriorPhase_cont (U : R.Exterior S H) :
    ContinuousOn (exteriorPhase R S U) (R.commonSet S) := by
  refine ContinuousOn.prodMk ?_ ?_
  · exact continuousOn_pi.2 fun i => Exterior.cz_ext (R := R) (S := S) U i.2
  · exact continuousOn_pi.2 fun i => Exterior.cv_ext (R := R) (S := S) U i.2

lemma fill_exterior (U : R.Exterior S H) (zin : Fin A.n → ℝ → R3)
    (hz : ∀ i ∈ H.verts, U.z i = zin i) (t : ℝ) :
    fillCfg (H := H) (fun j => zin j t) (fun i => U.z i.1 t) = fun j => U.z j t := by
  funext j
  by_cases hj : j ∈ H.verts
  · simp [fillCfg, hj, hz j hj]
  · simp [fillCfg, hj]

/-- Any exterior solution with the prescribed measured signals is a mild
solution of the exterior phase equation. -/
lemma exterior_mild (U : R.Exterior S H) (zin : Fin A.n → ℝ → R3)
    (hz : ∀ i ∈ H.verts, U.z i = zin i)
    (hm : ∀ i ∈ H.verts, Measurable (zin i))
    (hb : ∀ i ∈ H.verts, ∀ t ∈ R.commonSet S, ‖zin i t‖ ≤ 1) :
    Mild (R.commonTime S) (extPhase R S (H := H))
      (fun t => ((0 : ExtVec (A := A) H), extG R S (H := H) (fun j => zin j t) t))
      (exteriorPhase R S U) := by
  refine ⟨exteriorPhase_cont R S U, ?_⟩
  intro t ht
  have hpos : ∀ i : OutV (A := A) H,
      U.z i.1 t = ∫ u in Icc (0 : ℝ) t, U.v i.1 u :=
    fun i => (U.motion i.1 i.2).pos t ht
  have hvel : ∀ i : OutV (A := A) H,
      U.v i.1 t = ∫ u in Icc (0 : ℝ) t,
        ∑ j : Fin A.n, if i.1 = j then 0 else
          R.signed S (R.label s(i.1, j)) u (U.z i.1 u - U.z j u) :=
    fun i => (U.motion i.1 i.2).vel t ht
  have hforce (u : ℝ) (i : OutV (A := A) H) :
      (∑ j : Fin A.n, if i.1 = j then 0 else
          R.signed S (R.label s(i.1, j)) u (U.z i.1 u - U.z j u)) =
        (extL R S (H := H) u (fun k => U.z k.1 u) +
          extG R S (H := H) (fun j => zin j u) u) i := by
    have hfill := fill_exterior R S U zin hz u
    have hsplit := congrFun (R.extAcc_split S H (fun j => zin j u)
      (fun k => U.z k.1 u) u) i
    have hacc : extAcc R S H (fun j => zin j u) (fun k => U.z k.1 u) u i =
        ∑ j : Fin A.n, if i.1 = j then 0 else
          R.signed S (R.label s(i.1, j)) u (U.z i.1 u - U.z j u) := by
      simp [extAcc, hfill]
    exact hacc.symm.trans hsplit
  have hφc := (exteriorPhase_cont R S U).mono (Icc_subset_Icc_right ht.2)
  have hA := (R.extPhase_cont S (H := H)).mono (Icc_subset_Icc_right ht.2)
  have hg : IntegrableOn (fun u =>
      ((0 : ExtVec (A := A) H), extG R S H (fun j => zin j u) u)) (Icc (0 : ℝ) t) :=
    (integrableOn_const (μ := volume) (s := Icc (0 : ℝ) t)
      (C := (0 : ExtVec (A := A) H))
      (hs := isCompact_Icc.measure_lt_top.ne)).prodMk
      ((R.extG_int S (H := H) (zin := fun t i => zin i t)
        (fun j hj => hm j hj) hb).mono_set (Icc_subset_Icc_right ht.2))
  have hsum := (apply_int hA hφc.integrableOn_Icc).add hg
  apply Prod.ext
  · funext i
    change U.z i.1 t = _
    rw [hpos i]
    change _ = (∫ u in Icc (0 : ℝ) t,
      ((fun u => extPhase R S H u (exteriorPhase R S U u)) +
        fun u => ((0 : ExtVec (A := A) H), extG R S H (fun j => zin j u) u)) u).1 i
    let F := fun u =>
      ((fun u => extPhase R S H u (exteriorPhase R S U u)) +
        fun u => ((0 : ExtVec (A := A) H), extG R S H (fun j => zin j u) u)) u
    have hf : (∫ u in Icc (0 : ℝ) t, F u).1 = ∫ u in Icc (0 : ℝ) t, (F u).1 :=
      ((ContinuousLinearMap.fst ℝ (ExtVec (A := A) H) (ExtVec (A := A) H)).integral_comp_comm
        hsum).symm
    change _ = (∫ u in Icc (0 : ℝ) t, F u).1 i
    rw [hf]
    change _ = (ContinuousLinearMap.proj (R := ℝ) i) (∫ u in Icc (0 : ℝ) t, (F u).1)
    have hproj :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OutV (A := A) H => R3) i).integral_comp_comm
        hsum.fst
    rw [← hproj]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    simp [F, exteriorPhase, extPhase, phase_apply]
  · funext i
    change U.v i.1 t = _
    rw [hvel i]
    change _ = (∫ u in Icc (0 : ℝ) t,
      ((fun u => extPhase R S H u (exteriorPhase R S U u)) +
        fun u => ((0 : ExtVec (A := A) H), extG R S H (fun j => zin j u) u)) u).2 i
    let F := fun u =>
      ((fun u => extPhase R S H u (exteriorPhase R S U u)) +
        fun u => ((0 : ExtVec (A := A) H), extG R S H (fun j => zin j u) u)) u
    have hf : (∫ u in Icc (0 : ℝ) t, F u).2 = ∫ u in Icc (0 : ℝ) t, (F u).2 :=
      ((ContinuousLinearMap.snd ℝ (ExtVec (A := A) H) (ExtVec (A := A) H)).integral_comp_comm
        hsum).symm
    change _ = (∫ u in Icc (0 : ℝ) t, F u).2 i
    rw [hf]
    change _ = (ContinuousLinearMap.proj (R := ℝ) i) (∫ u in Icc (0 : ℝ) t, (F u).2)
    have hproj :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OutV (A := A) H => R3) i).integral_comp_comm
        hsum.snd
    rw [← hproj]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    simpa [F, exteriorPhase, extPhase, phase_apply] using hforce u i

/-- Exterior solutions with the same bounded measurable signals agree on the
common prefix. -/
theorem exterior_unique (zin : Fin A.n → ℝ → R3)
    (hm : ∀ i ∈ H.verts, Measurable (zin i))
    (hb : ∀ i ∈ H.verts, ∀ t ∈ R.commonSet S, ‖zin i t‖ ≤ 1)
    (U V : R.Exterior S H)
    (hU : ∀ i ∈ H.verts, U.z i = zin i)
    (hV : ∀ i ∈ H.verts, V.z i = zin i) :
    ∀ i t, t ∈ R.commonSet S → U.z i t = V.z i t := by
  have hg : IntegrableOn
      (fun t => ((0 : ExtVec (A := A) H), extG R S (H := H) (fun j => zin j t) t))
      (R.commonSet S) :=
    (integrableOn_const (μ := volume) (s := R.commonSet S)
      (C := (0 : ExtVec (A := A) H))
      (hs := isCompact_Icc.measure_lt_top.ne)).prodMk
      (R.extG_int S (H := H) (zin := fun t i => zin i t) (fun j hj => hm j hj) hb)
  let P := Frame.build (R.common_zero S) (R.extPhase_cont S (H := H))
  have hUV := (exterior_mild R S U zin hU hm hb).unique hg P
    (exterior_mild R S V zin hV hm hb)
  intro i t ht
  by_cases hi : i ∈ H.verts
  · simp [hU i hi, hV i hi]
  · exact congrFun (congrArg Prod.fst (hUV ht)) ⟨i, hi⟩

/-- Common exterior majorant, independent of the measured signals. -/
def outsideMajorant (H : (Complete A.n).Subgraph) (P : Ranks) (d : ℝ) (M : ℕ) (ξ : ℝ)
    (deep : Bool) (i : Fin A.n) (t : ℝ) : ℝ :=
  ((R.scheme S P H d M ξ deep).net.sol (R.word S stepK) i t).toReal

lemma outsideMajorant_meas (H : (Complete A.n).Subgraph) (P : Ranks) (d : ℝ) (M : ℕ)
    (ξ : ℝ) (deep : Bool) (i : Fin A.n) :
    Measurable (outsideMajorant R S H P d M ξ deep i) :=
  ((R.scheme S P H d M ξ deep).net.sol_meas (fun l => R.word_meas S stepK l) i).ennreal_toReal

lemma enorm_le_majorant {H : (Complete A.n).Subgraph} {P : Ranks} {d ξ : ℝ} {M : ℕ}
    {deep : Bool}
    {i : Fin A.n} {t : ℝ} {z : R3} {Y : ℝ}
    (hY : 0 ≤ Y)
    (hz : ‖z‖ₑ ≤ (R.scheme S P H d M ξ deep).net.sol (R.word S stepK) i t)
    (hsol : (R.scheme S P H d M ξ deep).net.sol (R.word S stepK) i t ≤
      ENNReal.ofReal Y) :
    ‖z‖ ≤ outsideMajorant R S H P d M ξ deep i t := by
  have hfin : (R.scheme S P H d M ξ deep).net.sol (R.word S stepK) i t ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsol
  have := (ENNReal.toReal_le_toReal (by simp) hfin).2 hz
  simpa [outsideMajorant, ENNReal.toReal_ofReal (norm_nonneg z)] using this

/-- Real form of the selected exterior proposition. -/
theorem p_outside_selected_labels (bg : Background) {err : ℝ} (herr : 0 < err)
    {H : (Complete A.n).Subgraph}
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
    (hx : R.ExteriorLabels S H.verts) :
    (∀ i, Measurable (outsideMajorant R S H P c (Mstop bg) (xi bg err) false i)) ∧
    (∀ i t, t ∈ R.commonSet S →
      outsideMajorant R S H P c (Mstop bg) (xi bg err) false i t ≤ R.N ^ (2 : ℝ)) ∧
    ((R.scheme S P H c (Mstop bg) (xi bg err) false).net.reflux (R.word S stepK)
        ((R.scheme S P H c (Mstop bg) (xi bg err) false).net.sol (R.word S stepK))
        (R.commonTime S)).toReal ≤
      R.N ^ (-min (alpha bg) (R.L.chi / 5) / 2) ∧
    ∀ zin : Fin A.n → ℝ → R3,
      (∀ i ∈ H.verts, Measurable (zin i)) →
      (∀ i ∈ H.verts, ∀ t ∈ R.commonSet S, ‖zin i t‖ ≤ 1) →
      ∃ U : R.Exterior S H,
        (∀ i ∈ H.verts, U.z i = zin i) ∧
        (∀ V : R.Exterior S H, (∀ i ∈ H.verts, V.z i = zin i) →
          ∀ i t, t ∈ R.commonSet S → U.z i t = V.z i t) ∧
        ∀ i t, t ∈ R.commonSet S →
          ‖U.z i t‖ ≤ outsideMajorant R S H P c (Mstop bg) (xi bg err) false i t := by
  let zin0 : Fin A.n → ℝ → R3 := fun _ _ => 0
  obtain ⟨U0, _, _, _, hFor, hRef⟩ :=
    outside_selected_labels R S bg herr hP hq hc h10 h20 hmu1 hMpos hMbd hPrice hComp hAd hDiag
      hExtra hPow2 hBlock hCnt hSzm hm hb hqR hqS hA0R hWord hFac (H := H) w tR tS hsc
      hstarR hstarS selR selS HR HS hHR hHS hBR hBS hx zin0
      (fun _ _ => measurable_const)
      (fun i _ t _ => by simp [zin0])
  refine ⟨fun i => outsideMajorant_meas R S H P c (Mstop bg) (xi bg err) false i, ?_, ?_, ?_⟩
  · intro i t ht
    have hle := hFor i t ht
    have hfin : (R.scheme S P H c (Mstop bg) (xi bg err) false).net.sol
        (R.word S stepK) i t ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).2 hle
    simpa [outsideMajorant, ENNReal.toReal_ofReal (Real.rpow_nonneg R.nn.le _)] using this
  · have hfin : (R.scheme S P H c (Mstop bg) (xi bg err) false).net.reflux
        (R.word S stepK)
        ((R.scheme S P H c (Mstop bg) (xi bg err) false).net.sol (R.word S stepK))
        (R.commonTime S) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hRef
    have := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).2 hRef
    simpa [ENNReal.toReal_ofReal (Real.rpow_nonneg R.nn.le _)] using this
  · intro zin hmeas hbnd
    obtain ⟨U, hU, hsol, _, _, _⟩ :=
      outside_selected_labels R S bg herr hP hq hc h10 h20 hmu1 hMpos hMbd hPrice hComp hAd hDiag
        hExtra hPow2 hBlock hCnt hSzm hm hb hqR hqS hA0R hWord hFac (H := H) w tR tS hsc
        hstarR hstarS selR selS HR HS hHR hHS hBR hBS hx zin hmeas hbnd
    refine ⟨U, hU, ?_, ?_⟩
    · intro V hV i t ht
      exact exterior_unique R S zin hmeas hbnd U V hU hV i t ht
    · intro i t ht
      exact enorm_le_majorant R S (H := H) (Real.rpow_nonneg R.nn.le _) (hsol i t ht) (hFor i t ht)

/-- Real form of the deep exterior proposition. -/
theorem p_outside_deep_labels (bg : Background) {err : ℝ} (herr : 0 < err)
    {H : (Complete A.n).Subgraph}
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
    (hx : R.ExteriorLabels S H.verts) :
    (∀ i, Measurable (outsideMajorant R S H P c (Mstop bg) (xi bg err) true i)) ∧
    (∀ i t, t ∈ R.commonSet S →
      outsideMajorant R S H P c (Mstop bg) (xi bg err) true i t ≤ R.N ^ (2 : ℝ)) ∧
    ((R.scheme S P H c (Mstop bg) (xi bg err) true).net.reflux (R.word S stepK)
        ((R.scheme S P H c (Mstop bg) (xi bg err) true).net.sol (R.word S stepK))
        (R.commonTime S)).toReal ≤
      R.N ^ (-min (alpha bg) (R.L.chi / 5) / 2) ∧
    ∀ zin : Fin A.n → ℝ → R3,
      (∀ i ∈ H.verts, Measurable (zin i)) →
      (∀ i ∈ H.verts, ∀ t ∈ R.commonSet S, ‖zin i t‖ ≤ 1) →
      ∃ U : R.Exterior S H,
        (∀ i ∈ H.verts, U.z i = zin i) ∧
        (∀ V : R.Exterior S H, (∀ i ∈ H.verts, V.z i = zin i) →
          ∀ i t, t ∈ R.commonSet S → U.z i t = V.z i t) ∧
        ∀ i t, t ∈ R.commonSet S →
          ‖U.z i t‖ ≤ outsideMajorant R S H P c (Mstop bg) (xi bg err) true i t := by
  let zin0 : Fin A.n → ℝ → R3 := fun _ _ => 0
  obtain ⟨U0, _, _, _, hFor, hRef⟩ :=
    outside_deep_labels R S bg herr hP hq hc h10 h20 hmu1 hMpos hMbd hPrice hComp hAd hDiag
      hExtra hPow2 hBlock hCnt hSzm hm hb hqR hqS hA0R hWord hFac (H := H) w tR tS hsc
      hrR hrS hstarR hstarS hdR hdS htreeR htreeS hboost hboostζ hx zin0
      (fun _ _ => measurable_const) (fun i _ t _ => by simp [zin0])
  refine ⟨fun i => outsideMajorant_meas R S H P c (Mstop bg) (xi bg err) true i, ?_, ?_, ?_⟩
  · intro i t ht
    have hle := hFor i t ht
    have hfin : (R.scheme S P H c (Mstop bg) (xi bg err) true).net.sol
        (R.word S stepK) i t ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).2 hle
    simpa [outsideMajorant, ENNReal.toReal_ofReal (Real.rpow_nonneg R.nn.le _)] using this
  · have hfin : (R.scheme S P H c (Mstop bg) (xi bg err) true).net.reflux
        (R.word S stepK)
        ((R.scheme S P H c (Mstop bg) (xi bg err) true).net.sol (R.word S stepK))
        (R.commonTime S) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hRef
    have := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).2 hRef
    simpa [ENNReal.toReal_ofReal (Real.rpow_nonneg R.nn.le _)] using this
  · intro zin hmeas hbnd
    obtain ⟨U, hU, hsol, _, _, _⟩ :=
      outside_deep_labels R S bg herr hP hq hc h10 h20 hmu1 hMpos hMbd hPrice hComp hAd hDiag
        hExtra hPow2 hBlock hCnt hSzm hm hb hqR hqS hA0R hWord hFac (H := H) w tR tS hsc
        hrR hrS hstarR hstarS hdR hdS htreeR htreeS hboost hboostζ hx zin hmeas hbnd
    refine ⟨U, hU, ?_, ?_⟩
    · intro V hV i t ht
      exact exterior_unique R S zin hmeas hbnd U V hU hV i t ht
    · intro i t ht
      exact enorm_le_majorant R S (H := H) (Real.rpow_nonneg R.nn.le _) (hsol i t ht) (hFor i t ht)

/- Specializations to identical exterior phases. -/
theorem p_outside_selected (bg : Background) {err : ℝ} (herr : 0 < err)
    {H : (Complete A.n).Subgraph}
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
    (hx : ∀ i, i ∉ H.verts → R.P.x i = S.P.x i) :
    (∀ i, Measurable (outsideMajorant R S H P c (Mstop bg) (xi bg err) false i)) ∧
    (∀ i t, t ∈ R.commonSet S →
      outsideMajorant R S H P c (Mstop bg) (xi bg err) false i t ≤ R.N ^ (2 : ℝ)) ∧
    ((R.scheme S P H c (Mstop bg) (xi bg err) false).net.reflux (R.word S stepK)
        ((R.scheme S P H c (Mstop bg) (xi bg err) false).net.sol (R.word S stepK))
        (R.commonTime S)).toReal ≤
      R.N ^ (-min (alpha bg) (R.L.chi / 5) / 2) ∧
    ∀ zin : Fin A.n → ℝ → R3,
      (∀ i ∈ H.verts, Measurable (zin i)) →
      (∀ i ∈ H.verts, ∀ t ∈ R.commonSet S, ‖zin i t‖ ≤ 1) →
      ∃ U : R.Exterior S H,
        (∀ i ∈ H.verts, U.z i = zin i) ∧
        (∀ V : R.Exterior S H, (∀ i ∈ H.verts, V.z i = zin i) →
          ∀ i t, t ∈ R.commonSet S → U.z i t = V.z i t) ∧
        ∀ i t, t ∈ R.commonSet S →
          ‖U.z i t‖ ≤ outsideMajorant R S H P c (Mstop bg) (xi bg err) false i t :=
  p_outside_selected_labels (CdaggerD := CdaggerD) R S bg herr hP hq hc h10 h20 hmu1 hMpos hMbd hPrice
    hComp hAd hDiag hExtra hPow2 hBlock hCnt hSzm hm hb hqR hqS hA0R hWord hFac w tR tS hsc hstarR hstarS
    selR selS HR HS hHR hHS hBR hBS (Trial.ext_init R S H.verts hx)

theorem p_outside_deep (bg : Background) {err : ℝ} (herr : 0 < err)
    {H : (Complete A.n).Subgraph}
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
    (hx : ∀ i, i ∉ H.verts → R.P.x i = S.P.x i) :
    (∀ i, Measurable (outsideMajorant R S H P c (Mstop bg) (xi bg err) true i)) ∧
    (∀ i t, t ∈ R.commonSet S →
      outsideMajorant R S H P c (Mstop bg) (xi bg err) true i t ≤ R.N ^ (2 : ℝ)) ∧
    ((R.scheme S P H c (Mstop bg) (xi bg err) true).net.reflux (R.word S stepK)
        ((R.scheme S P H c (Mstop bg) (xi bg err) true).net.sol (R.word S stepK))
        (R.commonTime S)).toReal ≤
      R.N ^ (-min (alpha bg) (R.L.chi / 5) / 2) ∧
    ∀ zin : Fin A.n → ℝ → R3,
      (∀ i ∈ H.verts, Measurable (zin i)) →
      (∀ i ∈ H.verts, ∀ t ∈ R.commonSet S, ‖zin i t‖ ≤ 1) →
      ∃ U : R.Exterior S H,
        (∀ i ∈ H.verts, U.z i = zin i) ∧
        (∀ V : R.Exterior S H, (∀ i ∈ H.verts, V.z i = zin i) →
          ∀ i t, t ∈ R.commonSet S → U.z i t = V.z i t) ∧
        ∀ i t, t ∈ R.commonSet S →
          ‖U.z i t‖ ≤ outsideMajorant R S H P c (Mstop bg) (xi bg err) true i t :=
  p_outside_deep_labels (CdaggerD := CdaggerD) R S bg herr hP hq hc h10 h20 hmu1 hMpos hMbd hPrice hComp
    hAd hDiag hExtra hPow2 hBlock hCnt hSzm hm hb hqR hqS hA0R hWord hFac w tR tS hsc hrR hrS hstarR
    hstarS hdR hdS htreeR htreeS hboost hboostζ (Trial.ext_init R S H.verts hx)

end
end NewtonI.Physical
