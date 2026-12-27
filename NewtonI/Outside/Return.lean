import NewtonI.Outside.Paper

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open Passage Local Cover Series NewtonI.Append NewtonI.Words Timing
open NewtonI.Outside NewtonI.Outside.Scheme NewtonI.Outside.Network
open Pair Weights Particles Prefix Trial
open scoped Classical Sym2

variable {A : Cover.Family} (R : Trial A) (S : Trial A)
variable {CdaggerD : ℝ}
variable {H : (Complete A.n).Subgraph}

lemma word_toReal_stepK {l : PairId A.n} {t : ℝ} (ht : t ∈ R.commonSet S) :
    (R.word S stepK l t).toReal = R.kernel S (R.label l) (S.label l) t := by
  rw [R.word_eval S stepK l ht, ENNReal.toReal_ofReal
    (mul_nonneg stepK_nn (R.bare_nn S l t))]
  simp [stepK]

lemma returning_scheme {P : Ranks} {d ξ : ℝ} {M : ℕ} {deep : Bool}
    {e : PairId A.n} {j : Fin A.n} :
    j ∈ (R.scheme S P H d M ξ deep).net.returning e ↔
      j ∉ H.verts ∧ ∃ i ∈ H.verts, e = s(i, j) := by
  constructor
  · intro hj
    have hback := (Finset.mem_filter.mp hj).2
    refine ⟨hback.1, ?_⟩
    obtain ⟨i, hi, he⟩ := hback.2
    exact ⟨i, hi, he⟩
  · intro ⟨hj, i, hi, he⟩
    refine Finset.mem_filter.mpr ⟨?_, ⟨hj, i, hi, he⟩⟩
    simp [he]

lemma crossing_returning {P : Ranks} {d ξ : ℝ} {M : ℕ} {deep : Bool}
    {i j : Fin A.n} (hi : i ∈ H.verts) (hj : j ∉ H.verts) :
    j ∈ (R.scheme S P H d M ξ deep).net.returning s(i, j) :=
  (returning_scheme R S).2 ⟨hj, i, hi, rfl⟩

lemma returning_interior {P : Ranks} {d ξ : ℝ} {M : ℕ} {deep : Bool}
    {i j : Fin A.n} (hj : j ∉ H.verts)
    (h : j ∈ (R.scheme S P H d M ξ deep).net.returning s(i, j)) :
    i ∈ H.verts := by
  obtain ⟨_, i', hi', he⟩ := (returning_scheme R S).1 h
  rcases Sym2.eq_iff.mp he with ⟨hi'eq, _⟩ | ⟨hij, hji⟩
  · rwa [hi'eq]
  · exact (hj (hji ▸ hi')).elim

lemma reflux_eq_cross_sum {P : Ranks} {d ξ : ℝ} {M : ℕ} {deep : Bool}
    (X : Signal (Fin A.n)) :
    (R.scheme S P H d M ξ deep).net.reflux (R.word S stepK) X (R.commonTime S) =
      ∑ i ∈ H.verts.toFinset, ∑ j : Fin A.n,
        if j ∈ H.verts then 0 else
          ∫⁻ t in R.commonSet S, R.word S stepK s(i, j) t * X j t := by
  classical
  unfold Network.reflux
  let f : PairId A.n → Fin A.n → ℝ≥0∞ := fun e j =>
    ∫⁻ t in R.commonSet S, R.word S stepK e t * X j t
  change ∑ e : PairId A.n,
      ∑ j ∈ (R.scheme S P H d M ξ deep).net.returning e, f e j =
    ∑ i ∈ H.verts.toFinset, ∑ j : Fin A.n,
      if j ∈ H.verts then 0 else f s(i, j) j
  have hL :
      ∑ e : PairId A.n,
          ∑ j ∈ (R.scheme S P H d M ξ deep).net.returning e, f e j =
        ∑ e : PairId A.n, ∑ j : Fin A.n,
          if j ∈ (R.scheme S P H d M ξ deep).net.returning e then f e j else 0 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hL, Finset.sum_comm]
  have hR :
      ∑ i ∈ H.verts.toFinset, ∑ j : Fin A.n,
          (if j ∈ H.verts then 0 else f s(i, j) j) =
        ∑ j : Fin A.n, ∑ i ∈ H.verts.toFinset,
          if j ∈ H.verts then 0 else f s(i, j) j :=
    Finset.sum_comm
  rw [hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ H.verts
  · refine (Finset.sum_eq_zero fun e _ => ?_).trans ?_
    · have : j ∉ (R.scheme S P H d M ξ deep).net.returning e := by
        intro h
        exact ((returning_scheme R S).1 h).1 hj
      simp [this]
    · simp [hj]
  · simp [hj]
    refine Eq.symm ?_
    let t := Finset.univ.filter fun e : PairId A.n =>
      j ∈ (R.scheme S P H d M ξ deep).net.returning e
    have ht :
        ∑ e : PairId A.n,
            (if j ∈ (R.scheme S P H d M ξ deep).net.returning e then f e j else 0) =
          ∑ e ∈ t, f e j := by
      simp [t, Finset.sum_filter]
    rw [ht]
    refine Finset.sum_nbij (fun i => (s(i, j) : PairId A.n)) ?_ ?_ ?_ ?_
    · intro i hi
      have hiH : i ∈ H.verts := Set.mem_toFinset.mp hi
      simp [t, crossing_returning R S hiH hj]
    · intro i hi i' hi' he
      have hiH : i ∈ H.verts := Set.mem_toFinset.mp hi
      rcases Sym2.eq_iff.mp he with ⟨hii, _⟩ | ⟨hij, _⟩
      · exact hii
      · exact (hj (hij ▸ hiH)).elim
    · intro e he
      have hret : j ∈ (R.scheme S P H d M ξ deep).net.returning e :=
        (Finset.mem_filter.mp he).2
      obtain ⟨_, i, hi, rfl⟩ := (returning_scheme R S).1 hret
      exact ⟨i, Set.mem_toFinset.mpr hi, rfl⟩
    · intro i hi
      rfl

lemma integrable_cross_majorant {P : Ranks} {d ξ : ℝ} {M : ℕ} {deep : Bool}
    (hFor : For ((R.scheme S P H d M ξ deep).net.sol (R.word S stepK))
      (R.commonTime S) (ENNReal.ofReal (R.N ^ (2 : ℝ))))
    {i j : Fin A.n} :
    IntegrableOn (fun t =>
        R.bare S s(i, j) t *
          outsideMajorant R S H P d M ξ deep j t)
      (R.commonSet S) volume := by
  have hcont := R.bare_cont S s(i, j)
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hkerMeas : Measurable ((R.commonSet S).piecewise (R.bare S s(i, j)) 0) :=
    hcont.measurable_piecewise continuous_zero.continuousOn measurableSet_Icc
  have hmeas : AEStronglyMeasurable (fun t =>
      (R.commonSet S).piecewise (R.bare S s(i, j)) 0 t *
        outsideMajorant R S H P d M ξ deep j t)
      (volume.restrict (R.commonSet S)) :=
    (hkerMeas.mul (outsideMajorant_meas R S H P d M ξ deep j)).aestronglyMeasurable
  have hintP : IntegrableOn (fun t =>
      (R.commonSet S).piecewise (R.bare S s(i, j)) 0 t *
        outsideMajorant R S H P d M ξ deep j t)
      (R.commonSet S) volume := by
    refine IntegrableOn.of_bound measure_Icc_lt_top hmeas (max C 0 * R.N ^ (2 : ℝ)) ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => ?_)
    have hker : 0 ≤ R.bare S s(i, j) t := R.bare_nn S _ _
    have hX : 0 ≤ outsideMajorant R S H P d M ξ deep j t := ENNReal.toReal_nonneg
    have hXb : outsideMajorant R S H P d M ξ deep j t ≤ R.N ^ (2 : ℝ) := by
      have hfin : (R.scheme S P H d M ξ deep).net.sol (R.word S stepK) j t ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hFor j t ht)
      have := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).2 (hFor j t ht)
      simpa [outsideMajorant, ENNReal.toReal_ofReal (Real.rpow_nonneg R.nn.le _)] using this
    have hleC : R.bare S s(i, j) t ≤ C := hC ⟨t, ht, rfl⟩
    rw [Set.piecewise_eq_of_mem (R.commonSet S) (R.bare S s(i, j)) 0 ht]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hker hX)]
    exact mul_le_mul (hleC.trans (le_max_left _ _)) hXb hX (le_max_right _ _)
  refine hintP.congr_fun (fun t ht => ?_) measurableSet_Icc
  simp [Set.piecewise_eq_of_mem (R.commonSet S) (R.bare S s(i, j)) 0 ht]

lemma lintegral_cross_eq_integral {P : Ranks} {d ξ : ℝ} {M : ℕ} {deep : Bool}
    (hFor : For ((R.scheme S P H d M ξ deep).net.sol (R.word S stepK))
      (R.commonTime S) (ENNReal.ofReal (R.N ^ (2 : ℝ))))
    {i j : Fin A.n} :
    (∫⁻ t in R.commonSet S,
        R.word S stepK s(i, j) t *
          (R.scheme S P H d M ξ deep).net.sol (R.word S stepK) j t) =
      ENNReal.ofReal
        (∫ t in R.commonSet S,
          R.bare S s(i, j) t *
            outsideMajorant R S H P d M ξ deep j t) := by
  have hint := integrable_cross_majorant R S (H := H) hFor (i := i) (j := j)
  have hnn : ∀ t ∈ R.commonSet S,
      0 ≤ R.bare S s(i, j) t *
        outsideMajorant R S H P d M ξ deep j t := fun t _ =>
    mul_nonneg (R.bare_nn S _ _) ENNReal.toReal_nonneg
  rw [ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hnn))]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have hfin : (R.scheme S P H d M ξ deep).net.sol (R.word S stepK) j t ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hFor j t ht)
  rw [R.word_eval S stepK s(i, j) ht]
  simp only [stepK, one_mul]
  rw [ENNReal.ofReal_mul (R.bare_nn S s(i, j) t)]
  congr 1
  exact (ENNReal.ofReal_toReal hfin).symm

/-- The network return integral equals the paper's real crossing integral. -/
theorem reflux_toReal_eq_return {P : Ranks} {d ξ : ℝ} {M : ℕ} {deep : Bool}
    (hFor : For ((R.scheme S P H d M ξ deep).net.sol (R.word S stepK))
      (R.commonTime S) (ENNReal.ofReal (R.N ^ (2 : ℝ))))
    (_hfin : (R.scheme S P H d M ξ deep).net.reflux (R.word S stepK)
      ((R.scheme S P H d M ξ deep).net.sol (R.word S stepK))
      (R.commonTime S) ≠ ⊤) :
    ((R.scheme S P H d M ξ deep).net.reflux (R.word S stepK)
        ((R.scheme S P H d M ξ deep).net.sol (R.word S stepK))
        (R.commonTime S)).toReal =
      ∫ t in R.commonSet S,
        ∑ i ∈ H.verts.toFinset, ∑ j : Fin A.n,
          if j ∈ H.verts then 0 else
            R.bare S s(i, j) t *
              outsideMajorant R S H P d M ξ deep j t := by
  let X := (R.scheme S P H d M ξ deep).net.sol (R.word S stepK)
  have hsum := reflux_eq_cross_sum R S (H := H) (P := P) (d := d) (ξ := ξ)
    (M := M) (deep := deep) X
  have hterm : ∀ i ∈ H.verts.toFinset, ∀ j : Fin A.n,
      (if j ∈ H.verts then (0 : ℝ≥0∞) else
        ∫⁻ t in R.commonSet S, R.word S stepK s(i, j) t * X j t) ≠ ⊤ := by
    intro i hi j
    split_ifs with hj
    · simp
    · have := lintegral_cross_eq_integral R S (H := H) hFor (i := i) (j := j)
      rw [this]
      exact ENNReal.ofReal_ne_top
  have hto :
      ((∑ i ∈ H.verts.toFinset, ∑ j : Fin A.n,
          if j ∈ H.verts then (0 : ℝ≥0∞) else
            ∫⁻ t in R.commonSet S, R.word S stepK s(i, j) t * X j t)).toReal =
        ∑ i ∈ H.verts.toFinset, ∑ j : Fin A.n,
          if j ∈ H.verts then (0 : ℝ) else
            ∫ t in R.commonSet S,
              R.bare S s(i, j) t *
                outsideMajorant R S H P d M ξ deep j t := by
    rw [ENNReal.toReal_sum (fun i hi =>
      ENNReal.sum_ne_top.2 fun j _ => hterm i hi j)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ENNReal.toReal_sum (fun j _ => hterm i hi j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · simp
    · rw [lintegral_cross_eq_integral R S (H := H) hFor]
      exact ENNReal.toReal_ofReal (integral_nonneg fun t =>
        mul_nonneg (R.bare_nn S _ _) ENNReal.toReal_nonneg)
  have hswap :
      ∑ i ∈ H.verts.toFinset, ∑ j : Fin A.n,
          (if j ∈ H.verts then (0 : ℝ) else
            ∫ t in R.commonSet S,
              R.bare S s(i, j) t *
                outsideMajorant R S H P d M ξ deep j t) =
        ∫ t in R.commonSet S,
          ∑ i ∈ H.verts.toFinset, ∑ j : Fin A.n,
            if j ∈ H.verts then 0 else
              R.bare S s(i, j) t *
                outsideMajorant R S H P d M ξ deep j t := by
    have hint : ∀ i ∈ H.verts.toFinset, ∀ j : Fin A.n,
        IntegrableOn (fun t =>
          if j ∈ H.verts then (0 : ℝ) else
            R.bare S s(i, j) t *
              outsideMajorant R S H P d M ξ deep j t)
          (R.commonSet S) volume := by
      intro i _ j
      split_ifs with hj
      · exact integrableOn_zero
      · exact integrable_cross_majorant R S (H := H) hFor
    rw [integral_finsetSum _ fun i hi =>
      integrable_finsetSum _ fun j _ => hint i hi j]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum _ fun j _ => hint i hi j]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hsum, hto, hswap]

lemma return_integral_eq_kernel {P : Ranks} {d ξ : ℝ} {M : ℕ} {deep : Bool} :
    (∫ t in R.commonSet S,
        ∑ i ∈ H.verts.toFinset, ∑ j : Fin A.n,
          if j ∈ H.verts then 0 else
            R.bare S s(i, j) t *
              outsideMajorant R S H P d M ξ deep j t) =
      ∫ t in R.commonSet S,
        ∑ i ∈ H.verts.toFinset, ∑ j : Fin A.n,
          if j ∈ H.verts then 0 else
            R.kernel S (R.label s(i, j)) (S.label s(i, j)) t *
              outsideMajorant R S H P d M ξ deep j t :=
  rfl

/-- Paper return bound in real form, selected case. -/
theorem p_outside_selected_real_labels (bg : Background) {err : ℝ} (herr : 0 < err)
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
    (∫ t in R.commonSet S,
        ∑ i ∈ H.verts.toFinset, ∑ j : Fin A.n,
          if j ∈ H.verts then 0 else
            R.kernel S (R.label s(i, j)) (S.label s(i, j)) t *
              outsideMajorant R S H P c (Mstop bg) (xi bg err) false j t) ≤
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
  obtain ⟨hmeas, hbd, href, hsol⟩ :=
    p_outside_selected_labels R S bg herr hP hq hc h10 h20 hmu1 hMpos hMbd hPrice hComp
      hAd hDiag hExtra hPow2 hBlock hCnt hSzm hm hb hqR hqS hA0R hWord hFac
      w tR tS hsc hstarR hstarS selR selS HR HS hHR hHS hBR hBS hx
  obtain ⟨_, _, _, _, hFor, hRef⟩ :=
    outside_selected_labels R S bg herr hP hq hc h10 h20 hmu1 hMpos hMbd hPrice hComp
      hAd hDiag hExtra hPow2 hBlock hCnt hSzm hm hb hqR hqS hA0R hWord hFac
      (H := H) w tR tS hsc hstarR hstarS selR selS HR HS hHR hHS hBR hBS hx
      (fun _ _ => (0 : R3)) (fun _ _ => measurable_const)
      (fun _ _ _ _ => by simp)
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hRef
  have heq := reflux_toReal_eq_return R S (H := H) hFor hfin
  refine ⟨hmeas, hbd, ?_, hsol⟩
  rw [← return_integral_eq_kernel R S (H := H), ← heq]
  exact href

/-- Paper return bound in real form, deep case. -/
theorem p_outside_deep_real_labels (bg : Background) {err : ℝ} (herr : 0 < err)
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
    (∫ t in R.commonSet S,
        ∑ i ∈ H.verts.toFinset, ∑ j : Fin A.n,
          if j ∈ H.verts then 0 else
            R.kernel S (R.label s(i, j)) (S.label s(i, j)) t *
              outsideMajorant R S H P c (Mstop bg) (xi bg err) true j t) ≤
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
  obtain ⟨hmeas, hbd, href, hsol⟩ :=
    p_outside_deep_labels R S bg herr hP hq hc h10 h20 hmu1 hMpos hMbd hPrice hComp
      hAd hDiag hExtra hPow2 hBlock hCnt hSzm hm hb hqR hqS hA0R hWord hFac
      w tR tS hsc hrR hrS hstarR hstarS hdR hdS htreeR htreeS hboost hboostζ hx
  obtain ⟨_, _, _, _, hFor, hRef⟩ :=
    outside_deep_labels R S bg herr hP hq hc h10 h20 hmu1 hMpos hMbd hPrice hComp
      hAd hDiag hExtra hPow2 hBlock hCnt hSzm hm hb hqR hqS hA0R hWord hFac
      (H := H) w tR tS hsc hrR hrS hstarR hstarS hdR hdS htreeR htreeS hboost
      hboostζ hx (fun _ _ => (0 : R3)) (fun _ _ => measurable_const)
      (fun _ _ _ _ => by simp)
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hRef
  have heq := reflux_toReal_eq_return R S (H := H) hFor hfin
  refine ⟨hmeas, hbd, ?_, hsol⟩
  rw [← return_integral_eq_kernel R S (H := H), ← heq]
  exact href

/- Specializations to identical exterior phases. -/
theorem p_outside_selected_real (bg : Background) {err : ℝ} (herr : 0 < err)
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
    (∫ t in R.commonSet S,
        ∑ i ∈ H.verts.toFinset, ∑ j : Fin A.n,
          if j ∈ H.verts then 0 else
            R.kernel S (R.label s(i, j)) (S.label s(i, j)) t *
              outsideMajorant R S H P c (Mstop bg) (xi bg err) false j t) ≤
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
  p_outside_selected_real_labels (CdaggerD := CdaggerD) R S bg herr hP hq hc h10 h20 hmu1 hMpos hMbd
    hPrice hComp hAd hDiag hExtra hPow2 hBlock hCnt hSzm hm hb hqR hqS hA0R hWord hFac w tR tS hsc hstarR
    hstarS selR selS HR HS hHR hHS hBR hBS (Trial.ext_init R S H.verts hx)

theorem p_outside_deep_real (bg : Background) {err : ℝ} (herr : 0 < err)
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
    (∫ t in R.commonSet S,
        ∑ i ∈ H.verts.toFinset, ∑ j : Fin A.n,
          if j ∈ H.verts then 0 else
            R.kernel S (R.label s(i, j)) (S.label s(i, j)) t *
              outsideMajorant R S H P c (Mstop bg) (xi bg err) true j t) ≤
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
  p_outside_deep_real_labels (CdaggerD := CdaggerD) R S bg herr hP hq hc h10 h20 hmu1 hMpos hMbd hPrice
    hComp hAd hDiag hExtra hPow2 hBlock hCnt hSzm hm hb hqR hqS hA0R hWord hFac w tR tS hsc hrR hrS
    hstarR hstarS hdR hdS htreeR htreeS hboost hboostζ (Trial.ext_init R S H.verts hx)

end
end NewtonI.Physical
