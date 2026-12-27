import NewtonI.Probe.Field
 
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
/-- **Step 2 concentration, fixed deterministic probe and fixed interval.**

The representative is tested on three different domains. The enlarged
hit list and the two absolute integrals on the larger domain will be
used for the transfer to a nearby physical probe. -/
theorem pull_probeConcentration (B : NewtonBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ,
      ∀ (N : ℕ), N0 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : NewtonSample B N Ω) (R s : ℝ),
        0 < R → R ≤ 1/4 →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        2 * (R * (Real.log (N : ℝ)) ^ 2) ≤ Real.sqrt R →
        0 ≤ s → s ≤ B.T →
        ∀ {k : ℕ} (TG : Net.TestGroup k) (i : Fin k),
          IsPullMember B N k_star R s TG i →
          ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
          ∃ E : Set Ω, MeasurableSet E ∧
            S.P.real E ≥
              1 - C * Real.exp (-c * (N : ℝ) * R ^ 2 * probeH N / probeLog N) ∧
            ∀ ω ∈ E, pull_probeIntervalBounds B (TG.x i) (TG.v i)
              (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R C (Icc a b) := by
  obtain ⟨Chit, hChit_pos, hChit⟩ := pull_probeHit20_probability_le B k_star
  obtain ⟨CA, hCA_pos, hCA⟩ := pull_probeAVar_mean_and_second B k_star
  obtain ⟨C3, hC3_pos, hC3⟩ := pull_probeThirdVar_mean_and_second B k_star
  obtain ⟨CF, hCF_pos, hCF⟩ := pull_probeFieldVar_mean_and_second B k_star
  obtain ⟨Cs, hCs_pos, hCs⟩ := probeSingleBounds_of_isProbeMember B k_star
  let M_b : ℝ := max 1 (2 * Cs)
  let M_v : ℝ := max Chit (max CA (max C3 CF))
  have hMb_pos : 0 < M_b := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hMv_pos : 0 < M_v := lt_of_lt_of_le hChit_pos (le_max_left _ _)
  let c : ℝ := 1 / (2 * (M_v + 2 * M_b / 3))
  have hc_pos : 0 < c := by positivity
  let C : ℝ := max 12 (max (Chit + 1) (max (CA + 1) (max (C3 + 1) (2 * (CF + 1)))))
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) (le_max_left _ _)
  refine ⟨C, hC_pos, c, hc_pos, 256, ?_⟩
  intro N hN Ω _ S R s hR0 hR4 hRlow hRL4 h0s hsB k TG i hIs a b h0a hab hbs hlen
  have hR1 : R ≤ 1 := by linarith
  have hRL2 : R * (Real.log (N:ℝ))^2 ≤ Real.sqrt R := by linarith [Real.sqrt_nonneg R]
  have : IsProbabilityMeasure S.P := S.hP
  have hNpos : 0 < N := by omega
  have hNge1 : 1 < N := by omega
  have hNreal_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hLge1 : 1 ≤ probeLog N := pull_probeLog_ge_one hN
  have hLpos : 0 < probeLog N := lt_of_lt_of_le one_pos hLge1
  have hhpos : 0 < probeH N := probeH_pos hNge1
  let jref : Fin N := ⟨0, hNpos⟩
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
  -- Helper: exponent comparison from `pull_probe_iid_tail_of_second_moment`.
  have hexp_le : ∀ {v Bnd : ℝ}, 0 < v → v ≤ M_v * probeH N * probeLog N →
      0 ≤ Bnd → Bnd ≤ M_b * probeLog N / R →
      Real.exp (-(((N : ℝ) * R * probeH N) ^ 2) /
          (2 * ((N : ℝ) * v + (2 * Bnd) * ((N : ℝ) * R * probeH N) / 3))) ≤
        Real.exp (-c * (N : ℝ) * R ^ 2 * probeH N / probeLog N) := by
    intro v Bnd hv hv_le hBnd hBnd_le
    refine Real.exp_le_exp.mpr ?_
    have hden_pos : 0 < 2 * ((N : ℝ) * v + (2 * Bnd) * ((N : ℝ) * R * probeH N) / 3) := by positivity
    have hden_le : 2 * ((N : ℝ) * v + (2 * Bnd) * ((N : ℝ) * R * probeH N) / 3) ≤
        2 * (M_v + 2 * M_b / 3) * ((N : ℝ) * probeH N * probeLog N) := by
      have h1 : (N : ℝ) * v ≤ (N : ℝ) * (M_v * probeH N * probeLog N) :=
        mul_le_mul_of_nonneg_left hv_le hNreal_pos.le
      have h2 : (2 * Bnd) * ((N : ℝ) * R * probeH N) / 3 ≤
          (2 * (M_b * probeLog N / R)) * ((N : ℝ) * R * probeH N) / 3 := by
        gcongr
      have h3 : (2 * (M_b * probeLog N / R)) * ((N : ℝ) * R * probeH N) / 3 =
          (2 * M_b / 3) * ((N : ℝ) * probeH N * probeLog N) := by
        field_simp [ne_of_gt hR0]
      linarith
    have hden_big_pos : 0 < 2 * (M_v + 2 * M_b / 3) * ((N : ℝ) * probeH N * probeLog N) := by positivity
    have hfrac : (((N : ℝ) * R * probeH N) ^ 2) /
          (2 * (M_v + 2 * M_b / 3) * ((N : ℝ) * probeH N * probeLog N)) ≤
        (((N : ℝ) * R * probeH N) ^ 2) /
          (2 * ((N : ℝ) * v + (2 * Bnd) * ((N : ℝ) * R * probeH N) / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
    have hlhs_eq : (((N : ℝ) * R * probeH N) ^ 2) /
          (2 * (M_v + 2 * M_b / 3) * ((N : ℝ) * probeH N * probeLog N)) =
        c * (N : ℝ) * R ^ 2 * probeH N / probeLog N := by
      unfold c
      field_simp [ne_of_gt hNreal_pos, ne_of_gt hhpos, ne_of_gt hLpos,
        ne_of_gt (show 0 < M_v + 2 * M_b / 3 by positivity)]
    have hneg_lhs : -(((N : ℝ) * R * probeH N) ^ 2) /
          (2 * ((N : ℝ) * v + (2 * Bnd) * ((N : ℝ) * R * probeH N) / 3)) =
        -((((N : ℝ) * R * probeH N) ^ 2) /
          (2 * ((N : ℝ) * v + (2 * Bnd) * ((N : ℝ) * R * probeH N) / 3))) := neg_div _ _
    have hneg_rhs : -c * (N : ℝ) * R ^ 2 * probeH N / probeLog N =
        -(c * (N : ℝ) * R ^ 2 * probeH N / probeLog N) := by ring
    rw [hneg_lhs, hneg_rhs]
    linarith
  -- Component 1: Hit count (`pull_probeHit20Var`), works for all `s ≥ 0`.
  let gHit : PhasePoint → ℝ := pull_probeHit20Var B X X' R (Icc a b)
  have hgHit_meas : Measurable gHit := pull_measurable_probeHit20Var B X X' R hab hsub hR0 hX hX'
  let mHit : ℝ := S.P[fun ω => gHit (S.Z jref ω)]
  let Bad1 : Set Ω := {ω : Ω | (N : ℝ) * R * probeH N ≤
    |∑ j : Fin N, gHit (S.Z j ω) - (N : ℝ) * mHit|}
  have hBad1_meas : MeasurableSet Bad1 := by
    have hm : Measurable (fun ω : Ω => |∑ j : Fin N, gHit (S.Z j ω) - (N : ℝ) * mHit|) :=
      ((Finset.measurable_sum Finset.univ fun j _ => hgHit_meas.comp (S.hZ_meas j)).sub measurable_const).abs
    exact measurableSet_le measurable_const hm
  have hHit_prob : S.P.real {ω : Ω | ∃ t ∈ Icc a b,
      probeR X (fun u => S.Y jref u ω) t ≤ 20 * probeD R X' (fun u => S.U jref u ω) t} ≤
      Chit * R ^ 2 * probeH N :=
    hChit hN S R s hR0 hR4 hRlow hRL4 h0s hsB TG i hIs0 jref a b h0a hab hbs hlen
  have hHit_set_meas : MeasurableSet {ω : Ω | ∃ t ∈ Icc a b,
      probeR X (fun u => S.Y jref u ω) t ≤ 20 * probeD R X' (fun u => S.U jref u ω) t} :=
    pull_measurableSet_probeHit_const S X X' R jref 20 hab hsub hR0 hX hX'
  have hmHit_eq : mHit = R⁻¹ * S.P.real {ω : Ω | ∃ t ∈ Icc a b,
      probeR X (fun u => S.Y jref u ω) t ≤ 20 * probeD R X' (fun u => S.U jref u ω) t} := by
    let Hset := {ω : Ω | ∃ t ∈ Icc a b,
      probeR X (fun u => S.Y jref u ω) t ≤ 20 * probeD R X' (fun u => S.U jref u ω) t}
    have heq : (fun ω => gHit (S.Z jref ω)) = Hset.indicator (fun _ => R⁻¹) := by
      funext ω
      simp only [gHit, pull_probeHit20Var, Set.indicator_apply, Hset, mem_ofPred_eq,
        NewtonSample.Y, NewtonSample.U]
    change ∫ ω, gHit (S.Z jref ω) ∂S.P = R⁻¹ * S.P.real Hset
    rw [heq, integral_indicator_const _ hHit_set_meas, smul_eq_mul, mul_comm]
  have hmHit_le : mHit ≤ Chit * R * probeH N := by
    rw [hmHit_eq]
    calc R⁻¹ * S.P.real _ ≤ R⁻¹ * (Chit * R ^ 2 * probeH N) :=
          mul_le_mul_of_nonneg_left hHit_prob (inv_nonneg.mpr hR0.le)
      _ = Chit * R * probeH N := by field_simp [ne_of_gt hR0]
  have hHit_sec : ∫ ω, (gHit (S.Z jref ω)) ^ 2 ∂S.P ≤ Chit * probeH N * probeLog N := by
    let Hset := {ω : Ω | ∃ t ∈ Icc a b,
      probeR X (fun u => S.Y jref u ω) t ≤ 20 * probeD R X' (fun u => S.U jref u ω) t}
    have heq : (fun ω => (gHit (S.Z jref ω)) ^ 2) = Hset.indicator (fun _ => (R⁻¹) ^ 2) := by
      funext ω
      simp only [gHit, pull_probeHit20Var, Set.indicator_apply, Hset, mem_ofPred_eq,
        NewtonSample.Y, NewtonSample.U]
      split_ifs <;> simp
    rw [heq, integral_indicator_const _ hHit_set_meas, smul_eq_mul, mul_comm]
    calc (R⁻¹) ^ 2 * S.P.real Hset ≤ (R⁻¹) ^ 2 * (Chit * R ^ 2 * probeH N) :=
          mul_le_mul_of_nonneg_left hHit_prob (sq_nonneg _)
      _ = Chit * probeH N := by field_simp [ne_of_gt hR0]
      _ ≤ Chit * probeH N * probeLog N := by
          have : 0 ≤ Chit * probeH N := by positivity
          nlinarith
  have hBad1_prob : S.P.real Bad1 ≤ 2 * Real.exp (-c * (N : ℝ) * R ^ 2 * probeH N / probeLog N) := by
    have htail := pull_probe_iid_tail_of_second_moment S hgHit_meas jref
      (v := Chit * probeH N * probeLog N) (Bnd := R⁻¹) (t := (N : ℝ) * R * probeH N)
      hNpos (by positivity) (inv_nonneg.mpr hR0.le) hHit_sec
      (Filter.Eventually.of_forall fun ω => by
        dsimp [gHit, pull_probeHit20Var]; split_ifs <;> simp [abs_of_pos (inv_pos.mpr hR0), inv_nonneg.mpr hR0.le])
      (by positivity)
    refine htail.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine hexp_le (by positivity) ?_ (inv_nonneg.mpr hR0.le) ?_
    · have : Chit ≤ M_v := le_max_left _ _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hhpos.le) hLpos.le
    · have h1 : (1 : ℝ) ≤ M_b * probeLog N := by
        have hMb1 : 1 ≤ M_b := le_max_left _ _; nlinarith
      calc R⁻¹ = 1 / R := (one_div R).symm
        _ ≤ M_b * probeLog N / R := div_le_div_of_nonneg_right h1 hR0.le
  -- Case split on `s = 0` vs `0 < s`.
  by_cases hs : 0 < s
  swap
  · have hs0 : s = 0 := le_antisymm (le_of_not_gt hs) h0s
    have ha0 : a = 0 := le_antisymm (hab.trans (hbs.trans hs0.le)) h0a
    have hb0 : b = 0 := le_antisymm (hbs.trans hs0.le) (h0a.trans hab)
    refine ⟨Bad1ᶜ, hBad1_meas.compl, ?_, ?_⟩
    · rw [measureReal_compl hBad1_meas, probReal_univ]
      have h2leC : (2 : ℝ) ≤ C := (by norm_num : (2 : ℝ) ≤ 12).trans (le_max_left _ _)
      have hexp_pos : 0 ≤ Real.exp (-c * (N : ℝ) * R ^ 2 * probeH N / probeLog N) := (Real.exp_pos _).le
      nlinarith
    · intro ω hω
      have hlt : |∑ j : Fin N, gHit (S.Z j ω) - (N : ℝ) * mHit| < (N : ℝ) * R * probeH N :=
        lt_of_not_ge (by simpa [Bad1] using hω)
      have hcard_eq : ((probeHits20 X X' (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R (Icc a b)).card : ℝ) =
          R * ∑ j : Fin N, gHit (S.Z j ω) := by
        have hsum_eq : ∑ j : Fin N, gHit (S.Z j ω) =
            R⁻¹ * ((probeHits20 X X' (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R (Icc a b)).card : ℝ) := by
          unfold probeHits20 gHit pull_probeHit20Var
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : ∃ t ∈ Icc a b, probeR X (fun u => S.Y j u ω) t ≤
              20 * probeD R X' (fun u => S.U j u ω) t
          · have h' : ∃ t ∈ Icc a b, probeR X (fun u => (B.Φ u (S.Z j ω)).1) t ≤
                20 * probeD R X' (fun u => (B.Φ u (S.Z j ω)).2) t := h
            rw [ite_eq_left h', ite_eq_left h]; simp
          · have h' : ¬ ∃ t ∈ Icc a b, probeR X (fun u => (B.Φ u (S.Z j ω)).1) t ≤
                20 * probeD R X' (fun u => (B.Φ u (S.Z j ω)).2) t := h
            rw [ite_eq_right h', ite_eq_right h]; simp
        rw [hsum_eq]; field_simp [ne_of_gt hR0]
      have hC_hit : Chit + 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hcard_eq]
        have hsum_le : ∑ j : Fin N, gHit (S.Z j ω) ≤ (N : ℝ) * (Chit * R * probeH N) + (N : ℝ) * R * probeH N := by
          linarith [le_abs_self (∑ j : Fin N, gHit (S.Z j ω) - (N : ℝ) * mHit),
            mul_le_mul_of_nonneg_left hmHit_le hNreal_pos.le]
        calc R * ∑ j : Fin N, gHit (S.Z j ω)
            ≤ R * ((N : ℝ) * (Chit * R * probeH N) + (N : ℝ) * R * probeH N) :=
              mul_le_mul_of_nonneg_left hsum_le hR0.le
          _ = (Chit + 1) * (N : ℝ) * R ^ 2 * probeH N := by ring
          _ ≤ C * (N : ℝ) * R ^ 2 * probeH N := by gcongr
      · -- All integrals over `Icc 0 0` vanish since `volume (Icc 0 0) = 0`.
        have hIcc0 : volume (Icc a b) = 0 := by rw [ha0, hb0, Real.volume_Icc, sub_self, ENNReal.ofReal_zero]
        have hzero : ∀ j : Fin N, halfIntegral (TG.x i) (TG.v i) (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 2 = 0 := by
          intro j; unfold halfIntegral probeRawIntegral
          have hmeas0 : volume (Icc a b ∩ {t | probeD R (TG.v i) (fun u => S.U j u ω) t / 2 ≤ probeR (TG.x i) (fun t => S.Y j t ω) t}) = 0 :=
            measure_mono_null Set.inter_subset_left hIcc0
          rw [Measure.restrict_eq_zero.mpr hmeas0, integral_zero_measure]
        simp only [hzero, Finset.sum_const_zero, mul_zero]
        positivity
      · have hIcc0 : volume (Icc a b) = 0 := by rw [ha0, hb0, Real.volume_Icc, sub_self, ENNReal.ofReal_zero]
        have hzero : ∀ j : Fin N, halfIntegral (TG.x i) (TG.v i) (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 3 = 0 := by
          intro j; unfold halfIntegral probeRawIntegral
          have hmeas0 : volume (Icc a b ∩ {t | probeD R (TG.v i) (fun u => S.U j u ω) t / 2 ≤ probeR (TG.x i) (fun t => S.Y j t ω) t}) = 0 :=
            measure_mono_null Set.inter_subset_left hIcc0
          rw [Measure.restrict_eq_zero.mpr hmeas0, integral_zero_measure]
        simp only [hzero, Finset.sum_const_zero, mul_zero]
        positivity
      · have hIcc0 : volume (Icc a b) = 0 := by rw [ha0, hb0, Real.volume_Icc, sub_self, ENNReal.ofReal_zero]
        have hzero : ∀ j : Fin N, pullIntegral (TG.x i) (TG.v i) (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) = 0 := by
          intro j; unfold pullIntegral
          have hmeas0 : volume (Icc a b ∩ {t | probeD R (TG.v i) (fun u => S.U j u ω) t ≤ probeR (TG.x i) (fun t => S.Y j t ω) t}) = 0 :=
            measure_mono_null Set.inter_subset_left hIcc0
          rw [Measure.restrict_eq_zero.mpr hmeas0, integral_zero_measure]
        have hE0 : ∫ t in Icc a b, B.E t (TG.x i t) ∂volume = 0 := by
          rw [Measure.restrict_eq_zero.mpr hIcc0, integral_zero_measure]
        simp only [hzero, hE0, Finset.sum_const_zero, smul_zero, sub_zero, norm_zero]
        positivity
  -- Main case: `0 < s`. Deterministic single-characteristic bounds hold for every `ω`.
  have hA_det : ∀ ω : Ω, |pull_probeAVar B X X' R (Icc a b) (S.Z jref ω)| ≤ Cs * probeLog N / R := by
    intro ω
    have hsb := (hCs hN S ω R s hR0 hR1 hs.le hsB hRlow TG i hIs0 jref).1
    have hnn : 0 ≤ pull_probeAVar B X X' R (Icc a b) (S.Z jref ω) := by
      unfold pull_probeAVar probeRawIntegral
      exact integral_nonneg fun t => inv_nonneg.mpr (sq_nonneg _)
    rw [abs_of_nonneg hnn]
    have hsub_dom : Icc a b ∩ {t | probeD R X' (fun u => (B.Φ u (S.Z jref ω)).2) t / 2 ≤
          probeR X (fun u => (B.Φ u (S.Z jref ω)).1) t} ⊆
        probeSingleDomain X X' (fun u => S.Y jref u ω) (fun u => S.U jref u ω) R s := by
      intro t ht; exact ⟨⟨h0a.trans ht.1.1, ht.1.2.trans hbs⟩, ht.2⟩
    have hint_big : IntegrableOn (fun t => (probeR X (fun u => S.Y jref u ω) t ^ 2)⁻¹)
        (probeSingleDomain X X' (fun u => S.Y jref u ω) (fun u => S.U jref u ω) R s) volume := by
      have hX_s : ContinuousOn X (Icc 0 s) := by simpa [Net.GroupSystem.J, TG.ht₀, hTt] using TG.hx_cont i
      have hX'_s : ContinuousOn X' (Icc 0 s) := by simpa [Net.GroupSystem.J, TG.ht₀, hTt] using TG.hv_cont i
      have hY_s : ContinuousOn (fun u => S.Y jref u ω) (Icc 0 s) :=
        (S.continuousOn_Y jref ω).mono (Icc_subset_Icc_right hsB)
      have hU_s : ContinuousOn (fun u => S.U jref u ω) (Icc 0 s) :=
        (S.continuousOn_U jref ω).mono (Icc_subset_Icc_right hsB)
      have hmeas_dom : MeasurableSet (probeSingleDomain X X' (fun u => S.Y jref u ω) (fun u => S.U jref u ω) R s) := by
        unfold probeSingleDomain
        have hr_ext := (continuousOn_probeR hX_s hY_s).measurable_piecewise (g := fun _ => (0 : ℝ))
          continuousOn_const measurableSet_Icc
        have hd_ext := ((continuousOn_probeD hR0 hX'_s hU_s).div_const 2).measurable_piecewise
          (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
        have heq : Icc 0 s ∩ {t | probeD R X' (fun u => S.U jref u ω) t / 2 ≤ probeR X (fun u => S.Y jref u ω) t} =
            Icc 0 s ∩ {t | (Icc 0 s).piecewise (fun t => probeD R X' (fun u => S.U jref u ω) t / 2) (fun _ => 0) t ≤
              (Icc 0 s).piecewise (probeR X (fun u => S.Y jref u ω)) (fun _ => 0) t} := by
          ext t; by_cases ht : t ∈ Icc 0 s <;> simp [ht]
        rw [heq]; exact measurableSet_Icc.inter (measurableSet_le hd_ext hr_ext)
      have hfin : volume (probeSingleDomain X X' (fun u => S.Y jref u ω) (fun u => S.U jref u ω) R s) < ⊤ :=
        lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top
      have hmeas_f : AEStronglyMeasurable (fun t => (probeR X (fun u => S.Y jref u ω) t ^ 2)⁻¹)
          (volume.restrict (probeSingleDomain X X' (fun u => S.Y jref u ω) (fun u => S.U jref u ω) R s)) := by
        have hcont : ContinuousOn (fun t => (probeR X (fun u => S.Y jref u ω) t ^ 2)⁻¹)
            (probeSingleDomain X X' (fun u => S.Y jref u ω) (fun u => S.U jref u ω) R s) := by
          refine (((continuousOn_probeR hX_s hY_s).mono Set.inter_subset_left).pow 2).inv₀ fun t ht => ?_
          have hd_ge : R / 2 ≤ probeD R X' (fun u => S.U jref u ω) t / 2 := by
            have hd_geR : R ≤ probeD R X' (fun u => S.U jref u ω) t := by
              unfold probeD probeB
              exact le_div_iff₀ (lt_min one_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hR0) (le_max_left _ _))) |>.mpr
                (by nlinarith [min_le_left (1 : ℝ) (max (Real.sqrt R) ‖X' t - S.U jref t ω‖)])
            linarith
          exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le (by positivity : 0 < R / 2) (hd_ge.trans ht.2)))
        exact hcont.aestronglyMeasurable hmeas_dom
      refine IntegrableOn.of_bound hfin hmeas_f ((2 / R) ^ 2) ?_
      filter_upwards [ae_restrict_mem hmeas_dom] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
      have hd_ge : R / 2 ≤ probeD R X' (fun u => S.U jref u ω) t / 2 := by
        have hd_geR : R ≤ probeD R X' (fun u => S.U jref u ω) t := by
          unfold probeD probeB
          exact le_div_iff₀ (lt_min one_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hR0) (le_max_left _ _))) |>.mpr
            (by nlinarith [min_le_left (1 : ℝ) (max (Real.sqrt R) ‖X' t - S.U jref t ω‖)])
        linarith
      have hr_ge : R / 2 ≤ probeR X (fun u => S.Y jref u ω) t := hd_ge.trans ht.2
      have hsq : (R / 2) ^ 2 ≤ probeR X (fun u => S.Y jref u ω) t ^ 2 :=
        pow_le_pow_left₀ (by positivity) hr_ge 2
      calc (probeR X (fun u => S.Y jref u ω) t ^ 2)⁻¹ ≤ ((R / 2) ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) hsq
        _ = (2 / R) ^ 2 := by field_simp [ne_of_gt hR0]
    exact (setIntegral_mono_set hint_big
      (Filter.Eventually.of_forall fun _ => inv_nonneg.mpr (sq_nonneg _))
      (Filter.Eventually.of_forall hsub_dom)).trans hsb
  -- Component 2: `pull_probeAVar`.
  let gA : PhasePoint → ℝ := pull_probeAVar B X X' R (Icc a b)
  have hgA_meas : Measurable gA := pull_measurable_probeAVar B X X' R hX hX'
  let mA : ℝ := S.P[fun ω => gA (S.Z jref ω)]
  let Bad2 : Set Ω := {ω : Ω | (N : ℝ) * R * probeH N ≤
    |∑ j : Fin N, gA (S.Z j ω) - (N : ℝ) * mA|}
  have hBad2_meas : MeasurableSet Bad2 := by
    have hm : Measurable (fun ω : Ω => |∑ j : Fin N, gA (S.Z j ω) - (N : ℝ) * mA|) :=
      ((Finset.measurable_sum Finset.univ fun j _ => hgA_meas.comp (S.hZ_meas j)).sub measurable_const).abs
    exact measurableSet_le measurable_const hm
  have hA_ms := hCA hN S R s hR0 hR1 hRlow hRL2 h0s hsB TG i hIs0 a b h0a hab hbs hlen jref
  have hBad2_prob : S.P.real Bad2 ≤ 2 * Real.exp (-c * (N : ℝ) * R ^ 2 * probeH N / probeLog N) := by
    have htail := pull_probe_iid_tail_of_second_moment S hgA_meas jref
      (v := CA * probeH N * probeLog N) (Bnd := Cs * probeLog N / R) (t := (N : ℝ) * R * probeH N)
      hNpos (by positivity) (by positivity) hA_ms.2 (Filter.Eventually.of_forall hA_det) (by positivity)
    refine htail.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine hexp_le (by positivity) ?_ (by positivity) ?_
    · have : CA ≤ M_v := (le_max_left _ _).trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hhpos.le) hLpos.le
    · have hle : Cs ≤ M_b := (by linarith : Cs ≤ 2 * Cs).trans (le_max_right _ _)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hLpos.le) hR0.le
  -- Component 3: `pull_probeThirdVar`.
  let g3 : PhasePoint → ℝ := pull_probeThirdVar B X X' R (Icc a b)
  have hg3_meas : Measurable g3 := pull_measurable_probeThirdVar B X X' R hX hX'
  let m3 : ℝ := S.P[fun ω => g3 (S.Z jref ω)]
  let Bad3 : Set Ω := {ω : Ω | (N : ℝ) * R * probeH N ≤
    |∑ j : Fin N, g3 (S.Z j ω) - (N : ℝ) * m3|}
  have hBad3_meas : MeasurableSet Bad3 := by
    have hm : Measurable (fun ω : Ω => |∑ j : Fin N, g3 (S.Z j ω) - (N : ℝ) * m3|) :=
      ((Finset.measurable_sum Finset.univ fun j _ => hg3_meas.comp (S.hZ_meas j)).sub measurable_const).abs
    exact measurableSet_le measurable_const hm
  have h3_ms := hC3 hN S R s hR0 hR1 hRlow hRL2 h0s hsB TG i hIs0 a b h0a hab hbs hlen jref
  have h3_det : ∀ ω : Ω, |g3 (S.Z jref ω)| ≤ (2 * Cs) * probeLog N / R := by
    intro ω
    have hnn : 0 ≤ g3 (S.Z jref ω) := by
      unfold g3 pull_probeThirdVar probeRawIntegral
      exact mul_nonneg hR0.le (integral_nonneg fun t => inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) 3))
    rw [abs_of_nonneg hnn]
    have hle := pull_probeThirdVar_le_two_probeAVar S X X' jref R hR0 hsub hX hX' ω
    have hA_le : pull_probeAVar B X X' R (Icc a b) (S.Z jref ω) ≤ Cs * probeLog N / R := by
      have h := hA_det ω; exact (le_abs_self _).trans h
    calc g3 (S.Z jref ω) ≤ 2 * pull_probeAVar B X X' R (Icc a b) (S.Z jref ω) := hle
      _ ≤ 2 * (Cs * probeLog N / R) := mul_le_mul_of_nonneg_left hA_le (by norm_num)
      _ = (2 * Cs) * probeLog N / R := by ring
  have hBad3_prob : S.P.real Bad3 ≤ 2 * Real.exp (-c * (N : ℝ) * R ^ 2 * probeH N / probeLog N) := by
    have htail := pull_probe_iid_tail_of_second_moment S hg3_meas jref
      (v := C3 * probeH N * probeLog N) (Bnd := (2 * Cs) * probeLog N / R) (t := (N : ℝ) * R * probeH N)
      hNpos (by positivity) (by positivity) h3_ms.2 (Filter.Eventually.of_forall h3_det) (by positivity)
    refine htail.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine hexp_le (by positivity) ?_ (by positivity) ?_
    · have : C3 ≤ M_v := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hhpos.le) hLpos.le
    · have hle : 2 * Cs ≤ M_b := le_max_right _ _
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hLpos.le) hR0.le
  -- Component 4: `pull_probeFieldVar` for each coordinate `r : Fin 3`.
  let gF : Fin 3 → PhasePoint → ℝ := fun r z => (pull_probeFieldVar B X X' R (Icc a b) z) r
  have hgF_meas : ∀ r : Fin 3, Measurable (gF r) := fun r =>
    (EuclideanSpace.proj r).continuous.measurable.comp (pull_measurable_probeFieldVar B X X' R hX hX')
  let mF : Fin 3 → ℝ := fun r => S.P[fun ω => gF r (S.Z jref ω)]
  let BadF : Fin 3 → Set Ω := fun r => {ω : Ω | (N : ℝ) * R * probeH N ≤
    |∑ j : Fin N, gF r (S.Z j ω) - (N : ℝ) * mF r|}
  have hBadF_meas : ∀ r : Fin 3, MeasurableSet (BadF r) := by
    intro r
    have hm : Measurable (fun ω : Ω => |∑ j : Fin N, gF r (S.Z j ω) - (N : ℝ) * mF r|) :=
      ((Finset.measurable_sum Finset.univ fun j _ => (hgF_meas r).comp (S.hZ_meas j)).sub measurable_const).abs
    exact measurableSet_le measurable_const hm
  have hBadF_prob : ∀ r : Fin 3,
      S.P.real (BadF r) ≤ 2 * Real.exp (-c * (N : ℝ) * R ^ 2 * probeH N / probeLog N) := by
    intro r
    have hF_ms := hCF hN S R s hR0 hR1 hRlow hRL2 h0s hsB TG i hIs0 a b h0a hab hbs hlen jref r
    have hF_det : ∀ ω : Ω, |gF r (S.Z jref ω)| ≤ Cs * probeLog N / R := by
      intro ω
      have h1 : |gF r (S.Z jref ω)| ≤ ‖pull_probeFieldVar B X X' R (Icc a b) (S.Z jref ω)‖ :=
        PiLp.norm_apply_le _ r
      have h2 := h1.trans (pull_norm_probeFieldVar_le_probeAVar S X X' jref R hR0 hR1 hsub hX hX' ω)
      exact h2.trans ((le_abs_self _).trans (hA_det ω))
    have htail := pull_probe_iid_tail_of_second_moment S (hgF_meas r) jref
      (v := CF * probeH N * probeLog N) (Bnd := Cs * probeLog N / R) (t := (N : ℝ) * R * probeH N)
      hNpos (by positivity) (by positivity) hF_ms.2 (Filter.Eventually.of_forall hF_det) (by positivity)
    refine htail.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine hexp_le (by positivity) ?_ (by positivity) ?_
    · have : CF ≤ M_v := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hhpos.le) hLpos.le
    · have hle : Cs ≤ M_b := (by linarith : Cs ≤ 2 * Cs).trans (le_max_right _ _)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hLpos.le) hR0.le
  -- Combine all 6 bad events by union bound.
  let Bad : Set Ω := Bad1 ∪ Bad2 ∪ Bad3 ∪ BadF 0 ∪ BadF 1 ∪ BadF 2
  have hBad_meas : MeasurableSet Bad :=
    ((((hBad1_meas.union hBad2_meas).union hBad3_meas).union (hBadF_meas 0)).union (hBadF_meas 1)).union (hBadF_meas 2)
  have hBad_prob : S.P.real Bad ≤ 12 * Real.exp (-c * (N : ℝ) * R ^ 2 * probeH N / probeLog N) := by
    have hu1 := measureReal_union_le (μ := S.P) (Bad1 ∪ Bad2 ∪ Bad3 ∪ BadF 0 ∪ BadF 1) (BadF 2)
    have hu2 := measureReal_union_le (μ := S.P) (Bad1 ∪ Bad2 ∪ Bad3 ∪ BadF 0) (BadF 1)
    have hu3 := measureReal_union_le (μ := S.P) (Bad1 ∪ Bad2 ∪ Bad3) (BadF 0)
    have hu4 := measureReal_union_le (μ := S.P) (Bad1 ∪ Bad2) Bad3
    have hu5 := measureReal_union_le (μ := S.P) Bad1 Bad2
    linarith [hBad1_prob, hBad2_prob, hBad3_prob, hBadF_prob 0, hBadF_prob 1, hBadF_prob 2]
  refine ⟨Badᶜ, hBad_meas.compl, ?_, ?_⟩
  · rw [measureReal_compl hBad_meas, probReal_univ]
    have h12leC : (12 : ℝ) ≤ C := le_max_left _ _
    have hexp_pos : 0 ≤ Real.exp (-c * (N : ℝ) * R ^ 2 * probeH N / probeLog N) := (Real.exp_pos _).le
    nlinarith
  · intro ω hω
    have hnot1 : ω ∉ Bad1 := fun h => hω (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
    have hnot2 : ω ∉ Bad2 := fun h => hω (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    have hnot3 : ω ∉ Bad3 := fun h => hω (Or.inl (Or.inl (Or.inl (Or.inr h))))
    have hnotF0 : ω ∉ BadF 0 := fun h => hω (Or.inl (Or.inl (Or.inr h)))
    have hnotF1 : ω ∉ BadF 1 := fun h => hω (Or.inl (Or.inr h))
    have hnotF2 : ω ∉ BadF 2 := fun h => hω (Or.inr h)
    have hnotF : ∀ r : Fin 3, ω ∉ BadF r := fun r => by fin_cases r <;> assumption
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Bound 1: hit count
      have hlt : |∑ j : Fin N, gHit (S.Z j ω) - (N : ℝ) * mHit| < (N : ℝ) * R * probeH N :=
        lt_of_not_ge (by simpa [Bad1] using hnot1)
      have hcard_eq : ((probeHits20 X X' (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R (Icc a b)).card : ℝ) =
          R * ∑ j : Fin N, gHit (S.Z j ω) := by
        have hsum_eq : ∑ j : Fin N, gHit (S.Z j ω) =
            R⁻¹ * ((probeHits20 X X' (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R (Icc a b)).card : ℝ) := by
          unfold probeHits20 gHit pull_probeHit20Var
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [NewtonSample.Y, NewtonSample.U]
        rw [hsum_eq]; field_simp [ne_of_gt hR0]
      have hC_hit : Chit + 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      rw [hcard_eq]
      have hsum_le : ∑ j : Fin N, gHit (S.Z j ω) ≤ (N : ℝ) * (Chit * R * probeH N) + (N : ℝ) * R * probeH N := by
        linarith [le_abs_self (∑ j : Fin N, gHit (S.Z j ω) - (N : ℝ) * mHit),
          mul_le_mul_of_nonneg_left hmHit_le hNreal_pos.le]
      calc R * ∑ j : Fin N, gHit (S.Z j ω)
          ≤ R * ((N : ℝ) * (Chit * R * probeH N) + (N : ℝ) * R * probeH N) :=
            mul_le_mul_of_nonneg_left hsum_le hR0.le
        _ = (Chit + 1) * (N : ℝ) * R ^ 2 * probeH N := by ring
        _ ≤ C * (N : ℝ) * R ^ 2 * probeH N := by gcongr
    · -- Bound 2: `ν = 2` singular integral
      have hlt : |∑ j : Fin N, gA (S.Z j ω) - (N : ℝ) * mA| < (N : ℝ) * R * probeH N :=
        lt_of_not_ge (by simpa [Bad2] using hnot2)
      have hsum_dom : ∑ j : Fin N, halfIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 2 ≤
          ∑ j : Fin N, gA (S.Z j ω) :=
        le_refl _
      have hsum_le : ∑ j : Fin N, gA (S.Z j ω) ≤ (N : ℝ) * (CA * probeH N) + (N : ℝ) * R * probeH N := by
        linarith [le_abs_self (∑ j : Fin N, gA (S.Z j ω) - (N : ℝ) * mA),
          mul_le_mul_of_nonneg_left hA_ms.1 hNreal_pos.le]
      have hC_A : CA + 1 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      calc (N : ℝ)⁻¹ * ∑ j : Fin N, halfIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 2
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (CA * probeH N) + (N : ℝ) * R * probeH N) :=
            mul_le_mul_of_nonneg_left (hsum_dom.trans hsum_le) (inv_nonneg.mpr hNreal_pos.le)
        _ = (CA + R) * probeH N := by field_simp [ne_of_gt hNreal_pos]
        _ ≤ C * probeH N := mul_le_mul_of_nonneg_right (by linarith) hhpos.le
    · -- Bound 3: `ν = 3` singular integral
      have hlt : |∑ j : Fin N, g3 (S.Z j ω) - (N : ℝ) * m3| < (N : ℝ) * R * probeH N :=
        lt_of_not_ge (by simpa [Bad3] using hnot3)
      have hsum_dom : R * ∑ j : Fin N, halfIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 3 ≤
          ∑ j : Fin N, g3 (S.Z j ω) := by
        rw [Finset.mul_sum]
        exact le_refl _
      have hsum_le : ∑ j : Fin N, g3 (S.Z j ω) ≤
          (N : ℝ) * (C3 * R * probeLog N * probeH N) + (N : ℝ) * R * probeH N := by
        linarith [le_abs_self (∑ j : Fin N, g3 (S.Z j ω) - (N : ℝ) * m3),
          mul_le_mul_of_nonneg_left h3_ms.1 hNreal_pos.le]
      have hC_3 : C3 + 1 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hmul_R : R * ((N : ℝ)⁻¹ * ∑ j : Fin N,
            halfIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 3) ≤
          R * (C * probeLog N * probeH N) := by
        calc R * ((N : ℝ)⁻¹ * ∑ j : Fin N,
                halfIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 3)
            = (N : ℝ)⁻¹ * (R * ∑ j : Fin N,
                halfIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 3) := by ring
          _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (C3 * R * probeLog N * probeH N) + (N : ℝ) * R * probeH N) :=
              mul_le_mul_of_nonneg_left (hsum_dom.trans hsum_le) (inv_nonneg.mpr hNreal_pos.le)
          _ = R * (C3 * probeLog N + 1) * probeH N := by field_simp [ne_of_gt hNreal_pos]
          _ ≤ R * (C * probeLog N * probeH N) := by
              have h1 : C3 * probeLog N + 1 ≤ C * probeLog N := by nlinarith
              have h2 := mul_le_mul_of_nonneg_left h1 hR0.le
              have h3 := mul_le_mul_of_nonneg_right h2 hhpos.le
              linarith
      exact le_of_mul_le_mul_left hmul_R hR0
    · -- Bound 4: signed field integral
      have hE_cont : ContinuousOn (fun t => B.E t (X t)) (Icc a b) :=
        B.hE_cont.comp (continuousOn_id.prodMk hX) (fun t ht => ⟨hsub ht, trivial⟩)
      have hE_int : IntegrableOn (fun t => B.E t (X t)) (Icc a b) volume :=
        hE_cont.integrableOn_compact isCompact_Icc
      let v : R3 := (N : ℝ)⁻¹ • (∑ j : Fin N,
          pullIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b)) -
        ∫ t in Icc a b, B.E t (X t) ∂volume
      have hv_coord : ∀ r : Fin 3, |v r| ≤ (CF + 1) * R * probeLog N * probeH N := by
        intro r
        have hlt : |∑ j : Fin N, gF r (S.Z j ω) - (N : ℝ) * mF r| < (N : ℝ) * R * probeH N :=
          lt_of_not_ge (by simpa [BadF] using hnotF r)
        have hF_mean := (hCF hN S R s hR0 hR1 hRlow hRL2 h0s hsB TG i hIs0 a b h0a hab hbs hlen jref r).1
        have hcoord_E : (∫ t in Icc a b, B.E t (X t) ∂volume) r =
            ∫ t in Icc a b, (B.E t (X t)) r ∂volume :=
          (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj r) hE_int).symm
        have hcoord_sum : ((N : ℝ)⁻¹ • (∑ j : Fin N,
              pullIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b))) r =
            (N : ℝ)⁻¹ * ∑ j : Fin N, gF r (S.Z j ω) := by
          have hproj_sum : (∑ j : Fin N,
              pullIntegral X X' (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b)) r =
              ∑ j : Fin N, gF r (S.Z j ω) := by
            simp [gF, pull_probeFieldVar, NewtonSample.Y, NewtonSample.U]
          simp only [PiLp.smul_apply, smul_eq_mul, hproj_sum]
        have hvr : v r = ((N : ℝ)⁻¹ * ∑ j : Fin N, gF r (S.Z j ω) - mF r) +
            (mF r - ∫ t in Icc a b, (B.E t (X t)) r ∂volume) := by
          simp only [v, PiLp.sub_apply, hcoord_sum, hcoord_E]; ring
        have hterm1 : |(N : ℝ)⁻¹ * ∑ j : Fin N, gF r (S.Z j ω) - mF r| ≤ R * probeH N := by
          have heq : (N : ℝ)⁻¹ * ∑ j : Fin N, gF r (S.Z j ω) - mF r =
              (N : ℝ)⁻¹ * (∑ j : Fin N, gF r (S.Z j ω) - (N : ℝ) * mF r) := by
            field_simp [ne_of_gt hNreal_pos]
          rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hNreal_pos)]
          calc (N : ℝ)⁻¹ * |∑ j : Fin N, gF r (S.Z j ω) - (N : ℝ) * mF r|
              ≤ (N : ℝ)⁻¹ * ((N : ℝ) * R * probeH N) :=
                mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hNreal_pos.le)
            _ = R * probeH N := by field_simp [ne_of_gt hNreal_pos]
        have hterm2 : |mF r - ∫ t in Icc a b, (B.E t (X t)) r ∂volume| ≤ CF * probeH N * R := by
          have hF_int : Integrable (fun ω => pull_probeFieldVar B X X' R (Icc a b) (S.Z jref ω)) S.P := by
            refine Integrable.of_bound
              ((pull_measurable_probeFieldVar B X X' R hX hX').comp (S.hZ_meas jref)).aestronglyMeasurable
              ((b - a) * (2 / R) ^ 2) ?_
            filter_upwards with ω'
            exact (pull_norm_probeFieldVar_le_probeAVar S X X' jref R hR0 hR1 hsub hX hX' ω').trans
              (by simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ pull_probeAVar B X X' R (Icc a b) (S.Z jref ω') by
                unfold pull_probeAVar probeRawIntegral; exact integral_nonneg fun _ => inv_nonneg.mpr (sq_nonneg _))] using
                pull_norm_probeAVar_le S X X' jref R hR0 hsub hab hX hX' ω')
          have hmF_eq : mF r = (∫ ω', pull_probeFieldVar B X X' R (Icc a b) (S.Z jref ω') ∂S.P) r :=
            ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj r) hF_int
          rw [hmF_eq]
          exact hF_mean
        calc |v r| ≤ |(N : ℝ)⁻¹ * ∑ j : Fin N, gF r (S.Z j ω) - mF r| +
              |mF r - ∫ t in Icc a b, (B.E t (X t)) r ∂volume| := by rw [hvr]; exact abs_add_le _ _
          _ ≤ R * probeH N + CF * probeH N * R := add_le_add hterm1 hterm2
          _ = (CF + 1) * R * probeH N := by ring
          _ ≤ (CF + 1) * R * probeLog N * probeH N := by
              have h1 : (CF + 1) * R * probeH N * 1 ≤ (CF + 1) * R * probeH N * probeLog N :=
                mul_le_mul_of_nonneg_left hLge1 (by positivity)
              linarith
      have hnorm_v : ‖v‖ ≤ 2 * (CF + 1) * R * probeLog N * probeH N := by
        have hsq : ‖v‖ ^ 2 ≤ (2 * (CF + 1) * R * probeLog N * probeH N) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hsum3 : ∑ r : Fin 3, ‖v r‖ ^ 2 ≤ ∑ _r : Fin 3, ((CF + 1) * R * probeLog N * probeH N) ^ 2 :=
            Finset.sum_le_sum fun r _ => by
              rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_coord r) 2
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum3
          have h34 : (3 : ℝ) * ((CF + 1) * R * probeLog N * probeH N) ^ 2 ≤
              (2 * (CF + 1) * R * probeLog N * probeH N) ^ 2 := by
            have : (0 : ℝ) ≤ ((CF + 1) * R * probeLog N * probeH N) ^ 2 := sq_nonneg _
            nlinarith
          exact hsum3.trans h34
        calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
          _ ≤ Real.sqrt ((2 * (CF + 1) * R * probeLog N * probeH N) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 2 * (CF + 1) * R * probeLog N * probeH N := Real.sqrt_sq (by positivity)
      have hCF_le : 2 * (CF + 1) ≤ C :=
        (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      exact hnorm_v.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCF_le hR0.le) hLpos.le) hhpos.le)

end NewtonI
