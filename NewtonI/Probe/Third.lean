import NewtonI.Probe.Second
 
/-! Newton-I, §3.2. Adapted from CoulombR3.Section1.ProbeConcentration.
The characteristics follow the attractive field. -/
open scoped BigOperators Classical ENNReal
open MeasureTheory ProbabilityTheory Set
open CoulombR3.Section1
namespace NewtonI
universe u
set_option maxHeartbeats 1500000

open CoulombR3.Section1.Prob
set_option maxHeartbeats 1200000 in
/-- Mean bound `E[R ∫ r^{-3}] = O(R h L)`. -/
lemma pull_probeThirdVar_mean_le (B : NewtonBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : NewtonSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        R * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt R →
        0 ≤ s → s ≤ B.T →
        ∀ {k : ℕ} (TG : Net.TestGroup k) (i : Fin k),
          IsPullMember B N k_star R s TG i →
          ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
          ∀ j : Fin N,
            (∫ ω, pull_probeThirdVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω) ∂S.P) ≤
              C * R * probeLog N * probeH N := by
  let C_ap := probeCap k_star
  have hC_ap_pos := probeCap_pos k_star
  let P : ℝ := max (pull_probeShellConst B C_ap) 0
  have hP_nonneg : 0 ≤ P := le_max_right _ _
  let C : ℝ := 8 * P * B.Cf + 1
  have hBcoef : 0 ≤ P * B.Cf := mul_nonneg hP_nonneg B.hCf.le
  have h8Bcoef : 0 ≤ 8 * P * B.Cf :=
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hP_nonneg) B.hCf.le
  have hCpos : 0 < C := by
    dsimp [C]
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro N hN Ω _ S R s hR0 hR1 hRlow hRL2 h0s hsB k TG i hIs a b h0a hab hbs hlen j
  have : IsProbabilityMeasure S.P := S.hP
  have hIs0 : IsPullMember B N k_star R s TG i := hIs
  rcases hIs with ⟨hk, hnet⟩
  rcases hnet with ⟨hTN, hTt, hInfo, hg⟩
  let X : ℝ → R3 := TG.x i
  let X' : ℝ → R3 := TG.v i
  have hX : ContinuousOn X (Icc a b) := by
    have h : ContinuousOn (TG.x i) (Icc (0 : ℝ) s) := by
      simpa [Net.GroupSystem.J, TG.ht₀, hTt] using TG.hx_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hX' : ContinuousOn X' (Icc a b) := by
    have h : ContinuousOn (TG.v i) (Icc (0 : ℝ) s) := by
      simpa [Net.GroupSystem.J, TG.ht₀, hTt] using TG.hv_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hsub : Icc a b ⊆ Icc (0 : ℝ) B.T :=
    fun t ht => ⟨h0a.trans ht.1, (ht.2.trans hbs).trans hsB⟩
  have hTGbound : ∀ t ∈ Icc a b, ‖TG.x i t‖ ≤ C_ap := by
    intro t ht
    have htJ : t ∈ TG.J := by
      have ht0s : t ∈ Icc (0 : ℝ) s := ⟨h0a.trans ht.1, ht.2.trans hbs⟩
      simpa [Net.GroupSystem.J, TG.ht₀, hTt] using ht0s
    exact hInfo.position t htJ
  have hXbdd : ∀ t ∈ Icc a b, ‖TG.x i t‖ ≤ C_ap := hTGbound
  have hlog_nonneg : 0 ≤ Real.log (1 / R) := by
    have h1R : (1 : ℝ) ≤ 1 / R := by
      rw [le_div_iff₀ hR0]
      linarith
    exact Real.log_nonneg h1R
  have h1log_nonneg : 0 ≤ 1 + Real.log (1 / R) := by linarith
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  let K : ℕ := probeShellK R
  let Qk : ℕ → ℝ := fun k => probeShellQ k
  let Ck : ℕ → Ω → ℝ := fun k ω => ∫ t in Icc a b,
      NewtonSample.probeShellCutIntegrand S X X' j R (Qk k) 2 3 (ω, t)
  have hcongr_shell : ∀ (Q : ℝ) (ν : ℕ) {t : ℝ}, t ∈ Icc a b → ∀ ω : Ω,
      NewtonSample.probeShellCutIntegrand S X X' j R Q 2 ν (ω, t) =
        NewtonSample.probeShellCutIntegrand S Xe X'e j R Q 2 ν (ω, t) := by
    intro Q ν t ht ω
    have hXeq : Xe t = X t := extendByZero_eq ht
    have hX'eq : X'e t = X' t := extendByZero_eq ht
    have hB_eq : probeB R X'e (fun u => S.U j u ω) t =
        probeB R X' (fun u => S.U j u ω) t := by simp [probeB, hX'eq]
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t =
        probeR X (fun u => S.Y j u ω) t := by simp [probeR, hXeq]
    have hD_eq : probeD R X'e (fun u => S.U j u ω) t =
        probeD R X' (fun u => S.U j u ω) t := by
      simp only [probeD]
      rw [probeB_congr_point hX'eq]
    simp [NewtonSample.probeShellCutIntegrand, NewtonSample.probeCutIntegrand,
      hB_eq, hR_eq, hD_eq]
  have hthird_decomp : ∀ ω : Ω,
      pull_probeThirdVar B X X' R (Icc a b) (S.Z j ω) = R * ∑ k ∈ Finset.range (K + 1), Ck k ω := by
    intro ω
    have hraw := pull_probeRawIntegral_eq_cutIntegral S X X' j R 3 hR0 hsub hX hX' ω
    have hthird_eq : pull_probeThirdVar B X X' R (Icc a b) (S.Z j ω) =
        R * probeRawIntegral X (fun u => S.Y j u ω) (Icc a b ∩
          {t | probeD R X' (fun u => S.U j u ω) t / 2 ≤
            probeR X (fun u => S.Y j u ω) t}) 3 := by
      simp [pull_probeThirdVar, NewtonSample.Y, NewtonSample.U]
    have hshellsum : ∀ t : ℝ,
        NewtonSample.probeCutIntegrand S Xe X'e j R 2 3 (ω, t) =
          ∑ k ∈ Finset.range (K + 1),
            NewtonSample.probeShellCutIntegrand S Xe X'e j R (Qk k) 2 3 (ω, t) := by
      intro t
      exact pull_probeShell_sum_eq B S Xe X'e j R 3 ω t hR0 hR1
    have hIntExt : ∀ k ∈ Finset.range (K + 1),
        IntegrableOn (fun t : ℝ => NewtonSample.probeShellCutIntegrand S Xe X'e j R
            (Qk k) 2 3 (ω, t)) (Icc a b) volume := by
      intro k hk
      have hIntOrig := pull_integrableOn_probeShellCutIntegrand S X X' j R (Qk k) 2 3
        hR0 (by norm_num) hX hX' ω
      refine hIntOrig.congr_fun (fun t ht => hcongr_shell (Qk k) 3 ht ω) measurableSet_Icc
    have hcut_sum : (∫ t in Icc a b,
          NewtonSample.probeCutIntegrand S Xe X'e j R 2 3 (ω, t)) =
        ∑ k ∈ Finset.range (K + 1),
          ∫ t in Icc a b, NewtonSample.probeShellCutIntegrand S Xe X'e j R
            (Qk k) 2 3 (ω, t) := by
      have hfun : (fun t : ℝ => NewtonSample.probeCutIntegrand S Xe X'e j R 2 3 (ω, t)) =
          fun t : ℝ => ∑ k ∈ Finset.range (K + 1),
            NewtonSample.probeShellCutIntegrand S Xe X'e j R (Qk k) 2 3 (ω, t) := by
        funext t
        exact hshellsum t
      rw [hfun]
      exact integral_finsetSum (μ := volume.restrict (Icc a b)) (s := Finset.range (K + 1))
        (f := fun k t => NewtonSample.probeShellCutIntegrand S Xe X'e j R
            (Qk k) 2 3 (ω, t)) (fun k hk => hIntExt k hk)
    have hExtToOrig : ∀ k,
        (∫ t in Icc a b, NewtonSample.probeShellCutIntegrand S Xe X'e j R
            (Qk k) 2 3 (ω, t)) =
          ∫ t in Icc a b, NewtonSample.probeShellCutIntegrand S X X' j R
            (Qk k) 2 3 (ω, t) := by
      intro k
      exact (setIntegral_congr_fun measurableSet_Icc
        (fun t ht => hcongr_shell (Qk k) 3 ht ω)).symm
    rw [hthird_eq, hraw, hcut_sum]
    congr 1
    exact Finset.sum_congr rfl (fun k hk => hExtToOrig k)
  have hQk_ge : ∀ k ≤ K, Real.sqrt R ≤ Qk k := by
    intro k hk
    have hpow : probeShellQ K ≤ probeShellQ k := by
      unfold probeShellQ
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    exact (probeShellK_Q_ge hR0 hR1).trans hpow
  have hQk_ge' : ∀ k ∈ Finset.range (K + 1), Real.sqrt R ≤ Qk k := by
    intro k hk
    exact hQk_ge k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hCk_meas : ∀ k ∈ Finset.range (K + 1), Measurable (Ck k) := by
    intro k hk
    simpa [Ck, Qk] using pull_measurable_probeShellCutIntegral (S := S) (X := X) (X' := X')
      (j := j) (R := R) (Q := Qk k) (c := 2) (ν := 3) (a := a) (b := b) hX hX'
  have hCk_norm : ∀ k ∈ Finset.range (K + 1), ∀ ω : Ω,
      ‖Ck k ω‖ ≤ (b - a) * (2 / R) ^ 3 := by
    intro k hk ω
    simpa [Ck, Qk] using pull_norm_probeShellCutIntegral_le S X X' j R (Qk k) 2 3
      hR0 (by norm_num) hab hX hX' ω
  have hCk_int : ∀ k ∈ Finset.range (K + 1), Integrable (Ck k) S.P := by
    intro k hk
    refine Integrable.of_bound (hCk_meas k hk).aestronglyMeasurable
      ((b - a) * (2 / R) ^ 3) ?_
    filter_upwards with ω
    exact hCk_norm k hk ω
  have hShell_k : ∀ k ∈ Finset.range (K + 1),
      (∫ ω, Ck k ω ∂S.P) ≤
        P * B.Cf * (b - a) * (Qk k) ^ 3 * (1 + Real.log (1 / R)) := by
    intro k hk
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hQpow : 0 ≤ (Qk k) ^ 3 := pow_nonneg (probeShellQ_pos k).le 3
    let coef : ℝ := B.Cf * (b - a) * (Qk k) ^ 3 * (1 + Real.log (1 / R))
    have hcoef : 0 ≤ coef := by
      dsimp [coef]
      exact mul_nonneg (mul_nonneg (mul_nonneg B.hCf.le hba) hQpow) h1log_nonneg
    have hP : pull_probeShellConst B C_ap ≤ P := le_max_left _ _
    have h := NewtonSample.integral_probeShellCutIntegrand_le
      (B := B) (N := N) (Ω := Ω) S X X' j (R := R) (Q := Qk k) (a := a) (b := b)
      (Cx := C_ap) hR0 hR1 (hQk_ge' k hk) (probeShellQ_le_one k) hab hsub hX hX'
      hC_ap_pos.le hXbdd
    have h' : (∫ ω, Ck k ω ∂S.P) ≤
        pull_probeShellConst B C_ap * B.Cf * (b - a) * (Qk k) ^ 3 *
          (1 + Real.log (1 / R)) := by
      simpa [Ck, Qk, X, X'] using h
    calc (∫ ω, Ck k ω ∂S.P)
        ≤ pull_probeShellConst B C_ap * B.Cf * (b - a) * (Qk k) ^ 3 *
            (1 + Real.log (1 / R)) := h'
      _ = pull_probeShellConst B C_ap * coef := by dsimp [coef]; ring
      _ ≤ P * coef := mul_le_mul_of_nonneg_right hP hcoef
      _ = P * B.Cf * (b - a) * (Qk k) ^ 3 * (1 + Real.log (1 / R)) := by
          dsimp [coef]; ring
  have hS_Q_le : (∑ k ∈ Finset.range (K + 1), Qk k) ≤ 2 := by
    simpa [Qk, probeShellQ] using probeSumRangeHalfPow (K + 1)
  have hQ3_le : (∑ k ∈ Finset.range (K + 1), (Qk k) ^ 3) ≤ 2 := by
    refine (Finset.sum_le_sum ?_).trans hS_Q_le
    intro k hk
    exact pow_le_of_le_one (probeShellQ_pos k).le (probeShellQ_le_one k) (by norm_num)
  have hlog_bound : 1 + Real.log (1 / R) ≤ 2 * probeLog N := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlogN : Real.log ((N : ℝ) ^ (-(1 / 2 : ℝ))) =
        -(1 / 2 : ℝ) * Real.log (N : ℝ) := by
      rw [Real.log_rpow hNpos]
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hNpos (-(1 / 2 : ℝ))) hRlow
    have hlogR : -(1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log R := by
      rwa [hlogN] at hlog
    have hlog_inv : Real.log (1 / R) = -Real.log R := by
      rw [one_div, Real.log_inv]
    have hL : probeLog N = Real.log (N : ℝ) := rfl
    have hLge : 1 ≤ probeLog N := pull_probeLog_ge_one hN
    rw [hlog_inv, hL]
    linarith
  have hIntSum : (∫ ω, (∑ k ∈ Finset.range (K + 1), Ck k ω) ∂S.P) =
      ∑ k ∈ Finset.range (K + 1), (∫ ω, Ck k ω ∂S.P) :=
    integral_finsetSum (Finset.range (K + 1)) (fun k hk => hCk_int k hk)
  have hE_decomp : (∫ ω, pull_probeThirdVar B X X' R (Icc a b) (S.Z j ω) ∂S.P) =
      R * ∫ ω, (∑ k ∈ Finset.range (K + 1), Ck k ω) ∂S.P := by
    rw [show (fun ω : Ω => pull_probeThirdVar B X X' R (Icc a b) (S.Z j ω)) =
        fun ω : Ω => R * ∑ k ∈ Finset.range (K + 1), Ck k ω from funext hthird_decomp]
    rw [integral_const_mul]
  have hsum_le : (∫ ω, (∑ k ∈ Finset.range (K + 1), Ck k ω) ∂S.P) ≤
      P * B.Cf * (b - a) * (1 + Real.log (1 / R)) *
        ∑ k ∈ Finset.range (K + 1), (Qk k) ^ 3 := by
    have hfactor : (∑ k ∈ Finset.range (K + 1),
          P * B.Cf * (b - a) * (Qk k) ^ 3 * (1 + Real.log (1 / R))) =
        P * B.Cf * (b - a) * (1 + Real.log (1 / R)) *
          ∑ k ∈ Finset.range (K + 1), (Qk k) ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k hk
      ring
    rw [hIntSum]
    calc ∑ k ∈ Finset.range (K + 1), (∫ ω, Ck k ω ∂S.P)
        ≤ ∑ k ∈ Finset.range (K + 1),
            P * B.Cf * (b - a) * (Qk k) ^ 3 * (1 + Real.log (1 / R)) :=
          Finset.sum_le_sum hShell_k
      _ = _ := hfactor
  calc (∫ ω, pull_probeThirdVar B X X' R (Icc a b) (S.Z j ω) ∂S.P)
      = R * ∫ ω, (∑ k ∈ Finset.range (K + 1), Ck k ω) ∂S.P := hE_decomp
    _ ≤ R * (P * B.Cf * (b - a) * (1 + Real.log (1 / R)) *
          ∑ k ∈ Finset.range (K + 1), (Qk k) ^ 3) :=
        mul_le_mul_of_nonneg_left hsum_le hR0.le
    _ ≤ R * (P * B.Cf * (2 * probeH N) * (2 * probeLog N) * 2) := by
        have hba_le : b - a ≤ 2 * probeH N := hlen
        have h1 : P * B.Cf * (b - a) * (1 + Real.log (1 / R)) *
              ∑ k ∈ Finset.range (K + 1), (Qk k) ^ 3 ≤
            P * B.Cf * (2 * probeH N) * (2 * probeLog N) * 2 := by
          have hH : 0 ≤ 2 * probeH N :=
            mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (probeH_pos (by omega : 1 < N)).le
          have hL : 0 ≤ 2 * probeLog N :=
            mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (probeLog_pos (by omega : 1 < N)).le
          have hQ3 : 0 ≤ ∑ k ∈ Finset.range (K + 1), (Qk k) ^ 3 := by
            refine Finset.sum_nonneg ?_
            intro k hk
            exact pow_nonneg (probeShellQ_pos k).le 3
          have h1' : P * B.Cf * (b - a) ≤ P * B.Cf * (2 * probeH N) :=
            mul_le_mul_of_nonneg_left hba_le hBcoef
          have h2 : P * B.Cf * (b - a) * (1 + Real.log (1 / R)) ≤
              P * B.Cf * (2 * probeH N) * (1 + Real.log (1 / R)) :=
            mul_le_mul_of_nonneg_right h1' h1log_nonneg
          have h3 : P * B.Cf * (2 * probeH N) * (1 + Real.log (1 / R)) ≤
              P * B.Cf * (2 * probeH N) * (2 * probeLog N) :=
            mul_le_mul_of_nonneg_left hlog_bound (mul_nonneg hBcoef hH)
          have h4 : P * B.Cf * (b - a) * (1 + Real.log (1 / R)) ≤
              P * B.Cf * (2 * probeH N) * (2 * probeLog N) := h2.trans h3
          calc P * B.Cf * (b - a) * (1 + Real.log (1 / R)) *
                ∑ k ∈ Finset.range (K + 1), (Qk k) ^ 3
              ≤ P * B.Cf * (2 * probeH N) * (2 * probeLog N) *
                  ∑ k ∈ Finset.range (K + 1), (Qk k) ^ 3 :=
                mul_le_mul_of_nonneg_right h4 hQ3
            _ ≤ P * B.Cf * (2 * probeH N) * (2 * probeLog N) * 2 :=
                mul_le_mul_of_nonneg_left hQ3_le (by
                  exact mul_nonneg (mul_nonneg hBcoef hH) hL)
        exact mul_le_mul_of_nonneg_left h1 hR0.le
    _ = 8 * P * B.Cf * R * probeLog N * probeH N := by ring
    _ ≤ C * R * probeLog N * probeH N := by
        have hle : 8 * P * B.Cf ≤ C := by
          dsimp [C]
          linarith
        have hleR : 8 * P * B.Cf * R ≤ C * R :=
          mul_le_mul_of_nonneg_right hle hR0.le
        have hleRL : 8 * P * B.Cf * R * probeLog N ≤ C * R * probeLog N :=
          mul_le_mul_of_nonneg_right hleR (probeLog_pos (by omega : 1 < N)).le
        exact mul_le_mul_of_nonneg_right hleRL (probeH_pos (by omega : 1 < N)).le
set_option maxHeartbeats 1200000 in
/-- Integrability of a fixed-time full cut integrand on a bounded interval. -/
lemma pull_integrableOn_probeCutIntegrand
    {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R : ℝ) (ν : ℕ) {a b : ℝ}
    (hR : 0 < R)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) (ω : Ω) :
    IntegrableOn (fun t : ℝ =>
      NewtonSample.probeCutIntegrand S (extendByZero X a b)
        (extendByZero X' a b) j R 2 ν (ω, t)) (Icc a b) volume := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX
  have hX'e : Measurable X'e := measurable_extendByZero hX'
  have hjoint : Measurable
      (NewtonSample.probeCutIntegrand S Xe X'e j R 2 ν) :=
    NewtonSample.measurable_probeCutIntegrand S Xe X'e j R 2 ν hXe hX'e
  have hv : Measurable (fun t : ℝ => (ω, t)) := measurable_const.prodMk measurable_id
  have hmeas : Measurable (fun t : ℝ =>
      NewtonSample.probeCutIntegrand S Xe X'e j R 2 ν (ω, t)) :=
    hjoint.comp hv
  have hIccfin : volume (Icc a b) < ⊤ := measure_Icc_lt_top
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact hIccfin
  have h : Integrable (fun t : ℝ =>
      NewtonSample.probeCutIntegrand S Xe X'e j R 2 ν (ω, t))
      (volume.restrict (Icc a b)) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((2 / R) ^ ν) ?_
    filter_upwards with t
    exact NewtonSample.norm_probeCutIntegrand_le S Xe X'e j hR (by norm_num) ν (ω, t)
  simpa [Xe, X'e, IntegrableOn] using h

set_option maxHeartbeats 1200000 in
/-- Uniform bound on `pull_probeAVar`. -/
lemma pull_norm_probeAVar_le
    {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R : ℝ) {a b : ℝ} (hR : 0 < R) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T)
    (hab : a ≤ b) (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) (ω : Ω) :
    ‖pull_probeAVar B X X' R (Icc a b) (S.Z j ω)‖ ≤ (b - a) * (2 / R) ^ 2 := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hA := pull_probeAVar_eq_cutIntegral S X X' j R hR hsub hX hX' ω
  rw [hA]
  have hint := pull_integrableOn_probeCutIntegrand S X X' j R 2 hR hX hX' ω
  have hint' : IntegrableOn (fun t : ℝ =>
      NewtonSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t)) (Icc a b) volume := by
    simpa [Xe, X'e] using hint
  have hint_norm := hint'.norm
  have hIccfin : volume (Icc a b) < ⊤ := measure_Icc_lt_top
  have hint_const : IntegrableOn (fun _ : ℝ => (2 / R) ^ 2) (Icc a b) volume :=
    integrableOn_const (s := Icc a b) hIccfin.ne
  have hmono := integral_mono hint_norm hint_const
    (fun t => NewtonSample.norm_probeCutIntegrand_le S Xe X'e j hR (by norm_num) 2 (ω, t))
  calc ‖∫ t in Icc a b,
          NewtonSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t)‖
      = ‖∫ t, NewtonSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t)
            ∂(volume.restrict (Icc a b))‖ := rfl
    _ ≤ ∫ t, ‖NewtonSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t)‖
          ∂(volume.restrict (Icc a b)) := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (2 / R) ^ 2 ∂(volume.restrict (Icc a b)) := hmono
    _ = (b - a) * (2 / R) ^ 2 := by
        rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
          Real.volume_real_Icc_of_le hab]

set_option maxHeartbeats 1200000 in
/-- Pointwise comparison of the third moment observable with the `A` observable. -/
lemma pull_probeThirdVar_le_two_probeAVar
    {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R : ℝ) {a b : ℝ} (hR : 0 < R) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) (ω : Ω) :
    pull_probeThirdVar B X X' R (Icc a b) (S.Z j ω) ≤
      2 * pull_probeAVar B X X' R (Icc a b) (S.Z j ω) := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hthird_eq : pull_probeThirdVar B X X' R (Icc a b) (S.Z j ω) =
      R * ∫ t in Icc a b, NewtonSample.probeCutIntegrand S Xe X'e j R 2 3 (ω, t) := by
    have hraw := pull_probeRawIntegral_eq_cutIntegral S X X' j R 3 hR hsub hX hX' ω
    unfold pull_probeThirdVar
    change R * probeRawIntegral X (fun u => S.Y j u ω) (Icc a b ∩
        {t | probeD R X' (fun u => S.U j u ω) t / 2 ≤
          probeR X (fun u => S.Y j u ω) t}) 3 =
      R * ∫ t in Icc a b, NewtonSample.probeCutIntegrand S Xe X'e j R 2 3 (ω, t)
    rw [hraw]
  have hA_eq : pull_probeAVar B X X' R (Icc a b) (S.Z j ω) =
      ∫ t in Icc a b, NewtonSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t) :=
    pull_probeAVar_eq_cutIntegral S X X' j R hR hsub hX hX' ω
  have hpoint : ∀ t : ℝ, R * NewtonSample.probeCutIntegrand S Xe X'e j R 2 3 (ω, t) ≤
      2 * NewtonSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t) := by
    intro t
    unfold NewtonSample.probeCutIntegrand
    by_cases hc : probeD R X'e (fun u => S.U j u ω) t / 2 ≤
        probeR Xe (fun u => S.Y j u ω) t
    · rw [ite_eq_left hc, ite_eq_left hc]
      have hdpos := le_probeD hR X'e (fun u => S.U j u ω) t
      have hrpos : 0 < probeR Xe (fun u => S.Y j u ω) t := by
        have hdpos' : 0 < probeD R X'e (fun u => S.U j u ω) t :=
          lt_of_lt_of_le hR hdpos
        have : 0 < probeD R X'e (fun u => S.U j u ω) t / 2 := by linarith
        linarith
      have hRle : R ≤ 2 * probeR Xe (fun u => S.Y j u ω) t := by
        linarith [le_probeD hR X'e (fun u => S.U j u ω) t, hc]
      have hinv : R * (probeR Xe (fun u => S.Y j u ω) t ^ 3)⁻¹ ≤
          2 * (probeR Xe (fun u => S.Y j u ω) t ^ 2)⁻¹ := by
        field_simp [ne_of_gt hrpos]
        nlinarith [hRle]
      -- match the post-`rw` goal
      simpa using hinv
    · simp [hc]
  have hint3 := pull_integrableOn_probeCutIntegrand S X X' j R 3 hR hX hX' ω
  have hint2 := pull_integrableOn_probeCutIntegrand S X X' j R 2 hR hX hX' ω
  have hint3' : IntegrableOn (fun t : ℝ =>
      NewtonSample.probeCutIntegrand S Xe X'e j R 2 3 (ω, t)) (Icc a b) volume := by
    simpa [Xe, X'e] using hint3
  have hint2' : IntegrableOn (fun t : ℝ =>
      NewtonSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t)) (Icc a b) volume := by
    simpa [Xe, X'e] using hint2
  have hmono : (∫ t in Icc a b, R *
        NewtonSample.probeCutIntegrand S Xe X'e j R 2 3 (ω, t)) ≤
      ∫ t in Icc a b, 2 * NewtonSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t) :=
    integral_mono (hint3'.const_mul R) (hint2'.const_mul 2) hpoint
  rw [hthird_eq, hA_eq]
  calc R * ∫ t in Icc a b, NewtonSample.probeCutIntegrand S Xe X'e j R 2 3 (ω, t)
      = ∫ t in Icc a b, R * NewtonSample.probeCutIntegrand S Xe X'e j R 2 3 (ω, t) := by
          rw [integral_const_mul]
    _ ≤ ∫ t in Icc a b, 2 * NewtonSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t) := hmono
    _ = 2 * ∫ t in Icc a b, NewtonSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t) := by
          rw [integral_const_mul]

set_option maxHeartbeats 1200000 in
/-- The squared third-moment observable is dominated by `4` times the squared `A` observable. -/
lemma pull_probeThirdVar_sq_integral_le
    {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R : ℝ) {a b : ℝ} (hR : 0 < R) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T)
    (hab : a ≤ b) (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    (∫ ω, (pull_probeThirdVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P) ≤
      4 * ∫ ω, (pull_probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P := by
  classical
  have : IsProbabilityMeasure S.P := S.hP
  have hA_meas : Measurable (fun ω : Ω => pull_probeAVar B X X' R (Icc a b) (S.Z j ω)) := by
    simpa [Function.comp_def] using
      (pull_measurable_probeAVar B X X' R hX hX').comp (S.hZ_meas j)
  have hA_bound : ∀ ω : Ω,
      ‖pull_probeAVar B X X' R (Icc a b) (S.Z j ω)‖ ≤ (b - a) * (2 / R) ^ 2 :=
    fun ω => pull_norm_probeAVar_le S X X' j R hR hsub hab hX hX' ω
  have hA2_int : Integrable (fun ω : Ω =>
      (pull_probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2) S.P := by
    refine Integrable.of_bound (hA_meas.pow_const 2).aestronglyMeasurable
      (((b - a) * (2 / R) ^ 2) ^ 2) ?_
    filter_upwards with ω
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hA_bound ω) 2
  have hthird_nonneg : ∀ ω : Ω,
      0 ≤ pull_probeThirdVar B X X' R (Icc a b) (S.Z j ω) := by
    intro ω
    unfold pull_probeThirdVar
    refine mul_nonneg hR.le ?_
    unfold probeRawIntegral
    refine integral_nonneg (fun t => ?_)
    exact inv_nonneg.mpr (pow_nonneg (probeR_nonneg X (fun u => (B.Φ u (S.Z j ω)).1) t) 3)
  have hthird_sq_le : ∀ ω : Ω,
      (pull_probeThirdVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ≤
        4 * (pull_probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 := by
    intro ω
    have hle := pull_probeThirdVar_le_two_probeAVar S X X' j R hR hsub hX hX' ω
    have hsq := pow_le_pow_left₀ (hthird_nonneg ω) hle 2
    calc (pull_probeThirdVar B X X' R (Icc a b) (S.Z j ω)) ^ 2
        ≤ (2 * pull_probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 := hsq
      _ = 4 * (pull_probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 := by ring
  have hUpper_int : Integrable (fun ω : Ω =>
      4 * (pull_probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2) S.P :=
    hA2_int.const_mul 4
  have hmono : (∫ ω, (pull_probeThirdVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P) ≤
      ∫ ω, 4 * (pull_probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P :=
    integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun ω => sq_nonneg _) hUpper_int
      (Filter.Eventually.of_forall hthird_sq_le)
  calc (∫ ω, (pull_probeThirdVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P)
      ≤ ∫ ω, 4 * (pull_probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P := hmono
    _ = 4 * ∫ ω, (pull_probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P := by
        rw [integral_const_mul]

/-- **Mean and second moment of `R ∫_{J' ∩ {r ≥ d/2}} r^{-3}`**; both are `O(R L h)` and
`O(h L)` respectively. -/
lemma pull_probeThirdVar_mean_and_second (B : NewtonBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : NewtonSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        R * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt R →
        0 ≤ s → s ≤ B.T →
        ∀ {k : ℕ} (TG : Net.TestGroup k) (i : Fin k),
          IsPullMember B N k_star R s TG i →
          ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
          ∀ j : Fin N,
            (∫ ω, pull_probeThirdVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω) ∂S.P ≤
                C * R * probeLog N * probeH N) ∧
            (∫ ω, (pull_probeThirdVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P ≤
                C * probeH N * probeLog N) := by
  obtain ⟨Cm, hCm_pos, hCm⟩ := pull_probeThirdVar_mean_le B k_star
  obtain ⟨CA, hCA_pos, hCA⟩ := pull_probeAVar_mean_and_second B k_star
  let C : ℝ := max Cm (4 * CA) + 1
  have hCpos : 0 < C := by
    have hmax : 0 < max Cm (4 * CA) := lt_of_lt_of_le hCm_pos (le_max_left Cm (4 * CA))
    dsimp [C]
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro N hN Ω _ S R s hR0 hR1 hRlow hRL2 h0s hsB k TG i hIs a b h0a hab hbs hlen j
  have hIs0 : IsPullMember B N k_star R s TG i := hIs
  rcases hIs with ⟨hk, hnet⟩
  rcases hnet with ⟨hTN, hTt, hInfo, hg⟩
  let X : ℝ → R3 := TG.x i
  let X' : ℝ → R3 := TG.v i
  have hX : ContinuousOn X (Icc a b) := by
    have h : ContinuousOn (TG.x i) (Icc (0 : ℝ) s) := by
      simpa [Net.GroupSystem.J, TG.ht₀, hTt] using TG.hx_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hX' : ContinuousOn X' (Icc a b) := by
    have h : ContinuousOn (TG.v i) (Icc (0 : ℝ) s) := by
      simpa [Net.GroupSystem.J, TG.ht₀, hTt] using TG.hv_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hsub : Icc a b ⊆ Icc (0 : ℝ) B.T :=
    fun t ht => ⟨h0a.trans ht.1, (ht.2.trans hbs).trans hsB⟩
  have hmean := hCm hN S R s hR0 hR1 hRlow hRL2 h0s hsB TG i hIs0 a b h0a hab hbs hlen j
  have hA := hCA hN S R s hR0 hR1 hRlow hRL2 h0s hsB TG i hIs0 a b h0a hab hbs hlen j
  constructor
  · refine hmean.trans ?_
    have hle : Cm ≤ C := by
      have hmax : Cm ≤ max Cm (4 * CA) := le_max_left Cm (4 * CA)
      dsimp [C]
      linarith
    have hleR : Cm * R ≤ C * R := mul_le_mul_of_nonneg_right hle hR0.le
    have hleRL : Cm * R * probeLog N ≤ C * R * probeLog N :=
      mul_le_mul_of_nonneg_right hleR (probeLog_pos (by omega : 1 < N)).le
    exact mul_le_mul_of_nonneg_right hleRL (probeH_pos (by omega : 1 < N)).le
  · have hsq := pull_probeThirdVar_sq_integral_le S X X' j R hR0 hsub hab hX hX'
    calc (∫ ω, (pull_probeThirdVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P)
        ≤ 4 * ∫ ω, (pull_probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P := hsq
      _ ≤ 4 * (CA * probeH N * probeLog N) := by
          exact mul_le_mul_of_nonneg_left hA.2 (by norm_num : (0 : ℝ) ≤ 4)
      _ = (4 * CA) * probeH N * probeLog N := by ring
      _ ≤ C * probeH N * probeLog N := by
          have hle : 4 * CA ≤ C := by
            have hmax : 4 * CA ≤ max Cm (4 * CA) := le_max_right Cm (4 * CA)
            dsimp [C]
            linarith
          have hH : 0 ≤ probeH N := (probeH_pos (by omega : 1 < N)).le
          have hL : 0 ≤ probeLog N := (probeLog_pos (by omega : 1 < N)).le
          have hleH : 4 * CA * probeH N ≤ C * probeH N :=
            mul_le_mul_of_nonneg_right hle hH
          exact mul_le_mul_of_nonneg_right hleH hL

end NewtonI
