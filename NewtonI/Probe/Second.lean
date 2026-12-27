import NewtonI.Probe.Parts
import NewtonI.Probe.HitTail
 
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
/-- Second moment bound `E A^2 = O(h L)`. -/
lemma pull_probeAVar_second_le (B : NewtonBackground) (k_star : ℕ) :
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
            (∫ ω, (pull_probeAVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P) ≤
              C * probeH N * probeLog N := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := pull_probeShell_pointwise_sq B k_star
  let C_ap := probeCap k_star
  have hC_ap_pos := probeCap_pos k_star
  let P : ℝ := max (pull_probeShellConst B C_ap) 0
  let C : ℝ := 128 * C₀ * P * B.Cf + 1
  have hP_nonneg : 0 ≤ P := le_max_right _ _
  have hCpre : 0 ≤ 128 * C₀ * P * B.Cf :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₀_pos.le) hP_nonneg) B.hCf.le
  have hCpre8 : 0 ≤ 8 * C₀ * P * B.Cf :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₀_pos.le) hP_nonneg) B.hCf.le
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
  let K : ℕ := probeShellK R
  let Qk : ℕ → ℝ := fun k => probeShellQ k
  let Ak : ℕ → Ω → ℝ := fun k ω => ∫ t in Icc a b,
      NewtonSample.probeShellCutIntegrand S X X' j R (Qk k) 2 2 (ω, t)
  let Ck : ℕ → Ω → ℝ := fun k ω => ∫ t in Icc a b,
      NewtonSample.probeShellCutIntegrand S X X' j R (Qk k) 2 3 (ω, t)
  let Afun : Ω → ℝ := fun ω => pull_probeAVar B X X' R (Icc a b) (S.Z j ω)
  have hA_decomp : ∀ ω : Ω, Afun ω = ∑ k ∈ Finset.range (K + 1), Ak k ω := by
    intro ω
    have hA_cut := pull_probeAVar_eq_cutIntegral S X X' j R hR0 hsub hX hX' ω
    have hshellsum : ∀ t : ℝ,
        NewtonSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t) =
          ∑ k ∈ Finset.range (K + 1),
            NewtonSample.probeShellCutIntegrand S Xe X'e j R (Qk k) 2 2 (ω, t) := by
      intro t
      exact pull_probeShell_sum_eq B S Xe X'e j R 2 ω t hR0 hR1
    have hIntExt : ∀ k ∈ Finset.range (K + 1),
        IntegrableOn (fun t : ℝ => NewtonSample.probeShellCutIntegrand S Xe X'e j R
            (Qk k) 2 2 (ω, t)) (Icc a b) volume := by
      intro k hk
      have hIntOrig := pull_integrableOn_probeShellCutIntegrand S X X' j R (Qk k) 2 2
        hR0 (by norm_num) hX hX' ω
      refine hIntOrig.congr_fun (fun t ht => hcongr_shell (Qk k) 2 ht ω) measurableSet_Icc
    have hcut_sum : (∫ t in Icc a b,
          NewtonSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t)) =
        ∑ k ∈ Finset.range (K + 1),
          ∫ t in Icc a b, NewtonSample.probeShellCutIntegrand S Xe X'e j R
            (Qk k) 2 2 (ω, t) := by
      have hfun : (fun t : ℝ => NewtonSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t)) =
          fun t : ℝ => ∑ k ∈ Finset.range (K + 1),
            NewtonSample.probeShellCutIntegrand S Xe X'e j R (Qk k) 2 2 (ω, t) := by
        funext t
        exact hshellsum t
      rw [hfun]
      exact integral_finsetSum (μ := volume.restrict (Icc a b)) (s := Finset.range (K + 1))
        (f := fun k t => NewtonSample.probeShellCutIntegrand S Xe X'e j R
            (Qk k) 2 2 (ω, t)) (fun k hk => hIntExt k hk)
    have hExtToOrig : ∀ k,
        (∫ t in Icc a b, NewtonSample.probeShellCutIntegrand S Xe X'e j R
            (Qk k) 2 2 (ω, t)) =
          ∫ t in Icc a b, NewtonSample.probeShellCutIntegrand S X X' j R
            (Qk k) 2 2 (ω, t) := by
      intro k
      exact (setIntegral_congr_fun measurableSet_Icc
        (fun t ht => hcongr_shell (Qk k) 2 ht ω)).symm
    change pull_probeAVar B X X' R (Icc a b) (S.Z j ω) = _
    rw [hA_cut, hcut_sum]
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
  have hSq_k : ∀ k ∈ Finset.range (K + 1), ∀ ω : Ω,
      (Ak k ω) ^ 2 ≤ (8 * C₀ / Qk k) * Ck k ω := by
    intro k hk ω
    by_cases hs0 : s = 0
    · have hb_le0 : b ≤ 0 := by simpa [hs0] using hbs
      have hb0 : b = 0 := le_antisymm hb_le0 (h0a.trans hab)
      have ha0 : a = 0 := le_antisymm (by simpa [hb0] using hab) h0a
      have hIcc0 : volume (Icc a b) = 0 := by
        rw [ha0, hb0]
        simp
      have hAk0 : Ak k ω = 0 := by
        simpa [Ak] using setIntegral_measure_zero
          (fun t : ℝ => NewtonSample.probeShellCutIntegrand S X X' j R (Qk k) 2 2
            (ω, t)) hIcc0
      have hCk0 : Ck k ω = 0 := by
        simpa [Ck] using setIntegral_measure_zero
          (fun t : ℝ => NewtonSample.probeShellCutIntegrand S X X' j R (Qk k) 2 3
            (ω, t)) hIcc0
      rw [hAk0, hCk0]
      simp
    · have hs_pos : 0 < s := lt_of_le_of_ne h0s (Ne.symm hs0)
      exact hC₀ hN S R s hR0 hR1 hs_pos hsB hRlow TG i hIs0 j a b h0a hab hbs hlen
        (Q := Qk k) (probeShellQ_pos k) (probeShellQ_le_one k) (hQk_ge' k hk) ω
  have hAk_meas : ∀ k ∈ Finset.range (K + 1), Measurable (Ak k) := by
    intro k hk
    simpa [Ak, Qk] using pull_measurable_probeShellCutIntegral (S := S) (X := X) (X' := X')
      (j := j) (R := R) (Q := Qk k) (c := 2) (ν := 2) (a := a) (b := b) hX hX'
  have hCk_meas : ∀ k ∈ Finset.range (K + 1), Measurable (Ck k) := by
    intro k hk
    simpa [Ck, Qk] using pull_measurable_probeShellCutIntegral (S := S) (X := X) (X' := X')
      (j := j) (R := R) (Q := Qk k) (c := 2) (ν := 3) (a := a) (b := b) hX hX'
  have hAk_norm : ∀ k ∈ Finset.range (K + 1), ∀ ω : Ω,
      ‖Ak k ω‖ ≤ (b - a) * (2 / R) ^ 2 := by
    intro k hk ω
    simpa [Ak, Qk] using pull_norm_probeShellCutIntegral_le S X X' j R (Qk k) 2 2
      hR0 (by norm_num) hab hX hX' ω
  have hCk_norm : ∀ k ∈ Finset.range (K + 1), ∀ ω : Ω,
      ‖Ck k ω‖ ≤ (b - a) * (2 / R) ^ 3 := by
    intro k hk ω
    simpa [Ck, Qk] using pull_norm_probeShellCutIntegral_le S X X' j R (Qk k) 2 3
      hR0 (by norm_num) hab hX hX' ω
  have hAk2_int : ∀ k ∈ Finset.range (K + 1),
      Integrable (fun ω : Ω => (Ak k ω) ^ 2) S.P := by
    intro k hk
    have hmeas2 : Measurable (fun ω : Ω => (Ak k ω) ^ 2) := (hAk_meas k hk).pow_const 2
    refine Integrable.of_bound hmeas2.aestronglyMeasurable
      (((b - a) * (2 / R) ^ 2) ^ 2) ?_
    filter_upwards with ω
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hAk_norm k hk ω) 2
  have hCk_int : ∀ k ∈ Finset.range (K + 1), Integrable (Ck k) S.P := by
    intro k hk
    refine Integrable.of_bound (hCk_meas k hk).aestronglyMeasurable
      ((b - a) * (2 / R) ^ 3) ?_
    filter_upwards with ω
    exact hCk_norm k hk ω
  have hShell_k : ∀ k ∈ Finset.range (K + 1),
      (∫ ω, Ck k ω ∂S.P) ≤
        pull_probeShellConst B C_ap * B.Cf * (b - a) * (Qk k) ^ 3 *
          (1 + Real.log (1 / R)) := by
    intro k hk
    have h := NewtonSample.integral_probeShellCutIntegrand_le
      (B := B) (N := N) (Ω := Ω) S X X' j (R := R) (Q := Qk k) (a := a) (b := b)
      (Cx := C_ap) hR0 hR1 (hQk_ge' k hk) (probeShellQ_le_one k) hab hsub hX hX'
      hC_ap_pos.le hXbdd
    simpa [Ck, Qk, X, X'] using h
  have hShell_k' : ∀ k ∈ Finset.range (K + 1),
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
    calc (∫ ω, Ck k ω ∂S.P)
        ≤ pull_probeShellConst B C_ap * B.Cf * (b - a) * (Qk k) ^ 3 *
            (1 + Real.log (1 / R)) := hShell_k k hk
      _ = pull_probeShellConst B C_ap * coef := by dsimp [coef]; ring
      _ ≤ P * coef := mul_le_mul_of_nonneg_right hP hcoef
      _ = P * B.Cf * (b - a) * (Qk k) ^ 3 * (1 + Real.log (1 / R)) := by
          dsimp [coef]; ring
  have hQk_pos : ∀ k, 0 < Qk k := fun k => probeShellQ_pos k
  have hE_k : ∀ k ∈ Finset.range (K + 1),
      (∫ ω, (Ak k ω) ^ 2 ∂S.P) ≤ (8 * C₀ / Qk k) * (∫ ω, Ck k ω ∂S.P) := by
    intro k hk
    have hupper : Integrable (fun ω : Ω => (8 * C₀ / Qk k) * Ck k ω) S.P :=
      (hCk_int k hk).const_mul (8 * C₀ / Qk k)
    have hmono := integral_mono (hAk2_int k hk) hupper (fun ω => hSq_k k hk ω)
    calc (∫ ω, (Ak k ω) ^ 2 ∂S.P)
        ≤ ∫ ω, (8 * C₀ / Qk k) * Ck k ω ∂S.P := hmono
      _ = (8 * C₀ / Qk k) * (∫ ω, Ck k ω ∂S.P) := by
          rw [integral_const_mul]
  have hS_Q_pos : 0 < ∑ k ∈ Finset.range (K + 1), Qk k := by
    refine Finset.sum_pos (fun k _ => probeShellQ_pos k) ?_
    exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
  have hS_Q_le : (∑ k ∈ Finset.range (K + 1), Qk k) ≤ 2 := by
    simpa [Qk, probeShellQ] using probeSumRangeHalfPow (K + 1)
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
  have hcs : ∀ ω : Ω, (Afun ω) ^ 2 ≤
      (∑ k ∈ Finset.range (K + 1), Qk k) *
        ∑ k ∈ Finset.range (K + 1), (Ak k ω) ^ 2 / Qk k := by
    intro ω
    have hsum : Afun ω = ∑ k ∈ Finset.range (K + 1), Ak k ω := hA_decomp ω
    have h := Finset.sq_sum_div_le_sum_sq_div (s := Finset.range (K + 1))
      (f := fun k => Ak k ω) (g := fun k => Qk k) (fun k _ => probeShellQ_pos k)
    have h2 : (∑ k ∈ Finset.range (K + 1), Ak k ω) ^ 2 ≤
        (∑ k ∈ Finset.range (K + 1), Qk k) *
          ∑ k ∈ Finset.range (K + 1), (Ak k ω) ^ 2 / Qk k := by
      have := (div_le_iff₀ hS_Q_pos).mp h
      rwa [mul_comm] at this
    simpa [hsum] using h2
  have hAfun_meas : Measurable Afun := by
    simpa [Afun, Function.comp_def, X, X'] using
      (pull_measurable_probeAVar B X X' R hX hX').comp (S.hZ_meas j)
  have hAfun_bound : ∀ ω : Ω, ‖Afun ω‖ ≤ (K + 1) * ((b - a) * (2 / R) ^ 2) := by
    intro ω
    rw [hA_decomp ω]
    calc ‖∑ k ∈ Finset.range (K + 1), Ak k ω‖
        ≤ ∑ k ∈ Finset.range (K + 1), ‖Ak k ω‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (K + 1), (b - a) * (2 / R) ^ 2 :=
          Finset.sum_le_sum (fun k hk => hAk_norm k hk ω)
      _ = (K + 1) * ((b - a) * (2 / R) ^ 2) := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hAfun_sq_int : Integrable (fun ω : Ω => (Afun ω) ^ 2) S.P := by
    have hmeas2 : Measurable (fun ω : Ω => (Afun ω) ^ 2) := hAfun_meas.pow_const 2
    refine Integrable.of_bound hmeas2.aestronglyMeasurable
      (((K + 1) * ((b - a) * (2 / R) ^ 2)) ^ 2) ?_
    filter_upwards with ω
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hAfun_bound ω) 2
  have hT_int : Integrable (fun ω : Ω =>
      ∑ k ∈ Finset.range (K + 1), (Ak k ω) ^ 2 / Qk k) S.P := by
    exact integrable_finsetSum (Finset.range (K + 1))
      (fun k hk => (hAk2_int k hk).div_const (Qk k))
  have hUpper_int : Integrable (fun ω : Ω =>
      (∑ k ∈ Finset.range (K + 1), Qk k) *
        ∑ k ∈ Finset.range (K + 1), (Ak k ω) ^ 2 / Qk k) S.P :=
    hT_int.const_mul (∑ k ∈ Finset.range (K + 1), Qk k)
  have hmono : (∫ ω, (Afun ω) ^ 2 ∂S.P) ≤
      ∫ ω, (∑ k ∈ Finset.range (K + 1), Qk k) *
        ∑ k ∈ Finset.range (K + 1), (Ak k ω) ^ 2 / Qk k ∂S.P :=
    integral_mono hAfun_sq_int hUpper_int hcs
  have hsum_int : (∫ ω, (∑ k ∈ Finset.range (K + 1), Qk k) *
        ∑ k ∈ Finset.range (K + 1), (Ak k ω) ^ 2 / Qk k ∂S.P) =
      (∑ k ∈ Finset.range (K + 1), Qk k) *
        ∑ k ∈ Finset.range (K + 1), (∫ ω, (Ak k ω) ^ 2 ∂S.P) / Qk k := by
    calc ∫ ω, (∑ k ∈ Finset.range (K + 1), Qk k) *
          ∑ k ∈ Finset.range (K + 1), (Ak k ω) ^ 2 / Qk k ∂S.P
        = (∑ k ∈ Finset.range (K + 1), Qk k) *
            ∫ ω, ∑ k ∈ Finset.range (K + 1), (Ak k ω) ^ 2 / Qk k ∂S.P := by
            rw [integral_const_mul]
      _ = (∑ k ∈ Finset.range (K + 1), Qk k) *
            ∑ k ∈ Finset.range (K + 1), ∫ ω, (Ak k ω) ^ 2 / Qk k ∂S.P := by
            congr 1
            exact integral_finsetSum (Finset.range (K + 1))
              (fun k hk => (hAk2_int k hk).div_const (Qk k))
      _ = (∑ k ∈ Finset.range (K + 1), Qk k) *
            ∑ k ∈ Finset.range (K + 1), (∫ ω, (Ak k ω) ^ 2 ∂S.P) / Qk k := by
            congr 1
            refine Finset.sum_congr rfl ?_
            intro k hk
            rw [integral_div]
  have hterm_le : ∀ k ∈ Finset.range (K + 1),
      (∫ ω, (Ak k ω) ^ 2 ∂S.P) / Qk k ≤
        8 * C₀ * P * B.Cf * (b - a) * (Qk k) * (1 + Real.log (1 / R)) := by
    intro k hk
    have hQpos : 0 < Qk k := probeShellQ_pos k
    have hE := hE_k k hk
    have hSh := hShell_k' k hk
    have hcoef : 0 ≤ 8 * C₀ / (Qk k) ^ 2 := by positivity
    calc (∫ ω, (Ak k ω) ^ 2 ∂S.P) / Qk k
        ≤ ((8 * C₀ / Qk k) * ∫ ω, Ck k ω ∂S.P) / Qk k :=
          div_le_div_of_nonneg_right hE hQpos.le
      _ = (8 * C₀ / (Qk k) ^ 2) * ∫ ω, Ck k ω ∂S.P := by
          field_simp [ne_of_gt hQpos]
      _ ≤ (8 * C₀ / (Qk k) ^ 2) *
            (P * B.Cf * (b - a) * (Qk k) ^ 3 * (1 + Real.log (1 / R))) :=
          mul_le_mul_of_nonneg_left hSh hcoef
      _ = 8 * C₀ * P * B.Cf * (b - a) * (Qk k) * (1 + Real.log (1 / R)) := by
          field_simp [ne_of_gt hQpos]
  calc (∫ ω, (Afun ω) ^ 2 ∂S.P)
      ≤ ∫ ω, (∑ k ∈ Finset.range (K + 1), Qk k) *
          ∑ k ∈ Finset.range (K + 1), (Ak k ω) ^ 2 / Qk k ∂S.P := hmono
    _ = (∑ k ∈ Finset.range (K + 1), Qk k) *
          ∑ k ∈ Finset.range (K + 1), (∫ ω, (Ak k ω) ^ 2 ∂S.P) / Qk k := hsum_int
    _ ≤ (∑ k ∈ Finset.range (K + 1), Qk k) *
          ∑ k ∈ Finset.range (K + 1),
            8 * C₀ * P * B.Cf * (b - a) * (Qk k) * (1 + Real.log (1 / R)) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) hS_Q_pos.le
    _ = (∑ k ∈ Finset.range (K + 1), Qk k) *
          (8 * C₀ * P * B.Cf * (b - a) * (1 + Real.log (1 / R))) *
            ∑ k ∈ Finset.range (K + 1), Qk k := by
          have hfactor : (∑ k ∈ Finset.range (K + 1),
              8 * C₀ * P * B.Cf * (b - a) * (Qk k) * (1 + Real.log (1 / R))) =
              (8 * C₀ * P * B.Cf * (b - a) * (1 + Real.log (1 / R))) *
                ∑ k ∈ Finset.range (K + 1), Qk k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro k hk
            ring
          rw [hfactor]
          ring
    _ ≤ 2 * (8 * C₀ * P * B.Cf * (2 * probeH N) * (2 * probeLog N)) * 2 := by
          have hA_le : 8 * C₀ * P * B.Cf * (b - a) * (1 + Real.log (1 / R)) ≤
              8 * C₀ * P * B.Cf * (2 * probeH N) * (2 * probeLog N) := by
            have h1 : 8 * C₀ * P * B.Cf * (b - a) ≤
                8 * C₀ * P * B.Cf * (2 * probeH N) :=
              mul_le_mul_of_nonneg_left hlen hCpre8
            calc 8 * C₀ * P * B.Cf * (b - a) * (1 + Real.log (1 / R))
                ≤ 8 * C₀ * P * B.Cf * (2 * probeH N) * (1 + Real.log (1 / R)) :=
                  mul_le_mul_of_nonneg_right h1 h1log_nonneg
              _ ≤ 8 * C₀ * P * B.Cf * (2 * probeH N) * (2 * probeLog N) := by
                  exact mul_le_mul_of_nonneg_left hlog_bound
                    (mul_nonneg hCpre8
                      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
                        (probeH_pos (by omega : 1 < N)).le))
          have hS_Q_nonneg : 0 ≤ ∑ k ∈ Finset.range (K + 1), Qk k := hS_Q_pos.le
          have hA_nonneg : 0 ≤ 8 * C₀ * P * B.Cf * (b - a) * (1 + Real.log (1 / R)) :=
            mul_nonneg (mul_nonneg hCpre8 (sub_nonneg.mpr hab)) h1log_nonneg
          calc (∑ k ∈ Finset.range (K + 1), Qk k) *
                (8 * C₀ * P * B.Cf * (b - a) * (1 + Real.log (1 / R))) *
                  ∑ k ∈ Finset.range (K + 1), Qk k
              ≤ 2 * (8 * C₀ * P * B.Cf * (b - a) * (1 + Real.log (1 / R))) *
                  (∑ k ∈ Finset.range (K + 1), Qk k) := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hS_Q_le hA_nonneg) hS_Q_nonneg
            _ ≤ 2 * (8 * C₀ * P * B.Cf * (2 * probeH N) * (2 * probeLog N)) *
                  (∑ k ∈ Finset.range (K + 1), Qk k) := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hA_le (by norm_num)) hS_Q_nonneg
            _ ≤ 2 * (8 * C₀ * P * B.Cf * (2 * probeH N) * (2 * probeLog N)) * 2 := by
                have hh : 0 ≤ 2 * probeH N :=
                  mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
                    (probeH_pos (by omega : 1 < N)).le
                have hL : 0 ≤ 2 * probeLog N :=
                  mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
                    (probeLog_pos (by omega : 1 < N)).le
                have hA'_nonneg : 0 ≤ 8 * C₀ * P * B.Cf * (2 * probeH N) *
                    (2 * probeLog N) := mul_nonneg (mul_nonneg hCpre8 hh) hL
                exact mul_le_mul_of_nonneg_left hS_Q_le
                  (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA'_nonneg)
    _ = 128 * C₀ * P * B.Cf * probeH N * probeLog N := by ring
    _ ≤ C * probeH N * probeLog N := by
          have hle : 128 * C₀ * P * B.Cf ≤ C := by
            dsimp [C]
            linarith
          have hle1 : 128 * C₀ * P * B.Cf * probeH N ≤ C * probeH N :=
            mul_le_mul_of_nonneg_right hle (probeH_pos (by omega : 1 < N)).le
          exact mul_le_mul_of_nonneg_right hle1 (probeLog_pos (by omega : 1 < N)).le
/-- **Mean and second moment of `A = ∫_{J' ∩ {r ≥ d/2}} r^{-2}`.**  This is the direct spatial
integration of the paper (`E A = O(h)`, `E A^2 = O(h L)`); the second-moment estimate uses the
ordered-impulse inequality on dyadic shells of `b` together with the deterministic shell
duration bound. -/
lemma pull_probeAVar_mean_and_second (B : NewtonBackground) (k_star : ℕ) :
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
            (∫ ω, pull_probeAVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω) ∂S.P ≤
                C * probeH N) ∧
            (∫ ω, (pull_probeAVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P ≤
                C * probeH N * probeLog N) := by
  obtain ⟨Cm, hCm_pos, hCm⟩ := pull_probeAVar_mean_le B k_star
  obtain ⟨Cs, hCs_pos, hCs⟩ := pull_probeAVar_second_le B k_star
  let C : ℝ := max Cm Cs + 1
  have hCpos : 0 < C := by
    have hmax : 0 < max Cm Cs := lt_of_lt_of_le hCm_pos (le_max_left Cm Cs)
    dsimp [C]
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro N hN Ω _ S R s hR0 hR1 hRlow hRL2 h0s hsB k TG i hIs a b h0a hab hbs hlen j
  have hmean := hCm hN S R s hR0 hR1 hRlow hRL2 h0s hsB TG i hIs j a b h0a hab hbs hlen
  have hsecond := hCs hN S R s hR0 hR1 hRlow hRL2 h0s hsB TG i hIs a b h0a hab hbs hlen j
  constructor
  · refine hmean.trans ?_
    have hle : Cm ≤ C := by
      have hmax : Cm ≤ max Cm Cs := le_max_left Cm Cs
      dsimp [C]
      linarith
    exact mul_le_mul_of_nonneg_right hle (probeH_pos (by omega : 1 < N)).le
  · refine hsecond.trans ?_
    have hle : Cs ≤ C := by
      have hmax : Cs ≤ max Cm Cs := le_max_right Cm Cs
      dsimp [C]
      linarith
    have hle1 : Cs * probeH N ≤ C * probeH N :=
      mul_le_mul_of_nonneg_right hle (probeH_pos (by omega : 1 < N)).le
    exact mul_le_mul_of_nonneg_right hle1 (probeLog_pos (by omega : 1 < N)).le

end NewtonI
