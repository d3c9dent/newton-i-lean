import NewtonI.Probe.HitTail
import NewtonI.Probe.Mean
 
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
/-- Pointwise ordered-impulse-square estimate for one `b`-shell. -/
lemma pull_probeShell_pointwise_sq (B : NewtonBackground) (k_star : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (S : NewtonSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 → 0 < s → s ≤ B.T →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        ∀ {k : ℕ} (TG : Net.TestGroup k) (i : Fin k),
          IsPullMember B N k_star R s TG i →
          ∀ (j : Fin N) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
          ∀ {Q : ℝ}, 0 < Q → Q ≤ 1 → Real.sqrt R ≤ Q →
            ∀ (ω : Ω),
              (∫ t in Icc a b,
                  NewtonSample.probeShellCutIntegrand S (TG.x i) (TG.v i) j R Q 2 2
                    (ω, t)) ^ 2 ≤
                (8 * C₀ / Q) *
                  ∫ t in Icc a b,
                    NewtonSample.probeShellCutIntegrand S (TG.x i) (TG.v i) j R Q 2 3
                      (ω, t) := by
  obtain ⟨C_dur, hC_dur_pos, hC_dur⟩ := probeShell_duration_of_isProbeMember B k_star
  let C₀ : ℝ := max C_dur 16
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) (le_max_right _ _)
  refine ⟨C₀, hC₀_pos, ?_⟩
  intro N hN Ω _ S R s hR0 hR1 hs0 hsB hRlow k TG i hIs j a b h0a hab hbs hlen Q hQ hQ1 hQlow ω
  have : IsProbabilityMeasure S.P := S.hP
  have hIs' : IsPullMember B N k_star R s TG i := hIs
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
  have hY : ContinuousOn (fun t => S.Y j t ω) (Icc a b) :=
    (S.continuousOn_Y j ω).mono (fun t ht => ⟨h0a.trans ht.1, (ht.2.trans hbs).trans hsB⟩)
  have hU : ContinuousOn (fun t => S.U j t ω) (Icc a b) :=
    (S.continuousOn_U j ω).mono (fun t ht => ⟨h0a.trans ht.1, (ht.2.trans hbs).trans hsB⟩)
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX
  have hX'e : Measurable X'e := measurable_extendByZero hX'
  let r0 : ℝ → ℝ := fun t => probeR X (fun u => S.Y j u ω) t
  let r : ℝ → ℝ := (Icc a b).piecewise r0 (fun _ : ℝ => 0)
  have hr0_cont : ContinuousOn r0 (Icc a b) := continuousOn_probeR hX hY
  have hr_meas : Measurable r := by
    dsimp [r]
    exact hr0_cont.measurable_piecewise (g := fun _ : ℝ => 0)
      continuousOn_const measurableSet_Icc
  have hgmeas : Measurable
      (NewtonSample.probeShellCutIntegrand S Xe X'e j R Q 2 2) :=
    NewtonSample.measurable_probeShellCutIntegrand S Xe X'e j R Q 2 2 hXe hX'e
  have hv : Measurable (fun t : ℝ => (ω, t)) := measurable_const.prodMk measurable_id
  have hmeas_t : Measurable (fun t : ℝ =>
      NewtonSample.probeShellCutIntegrand S Xe X'e j R Q 2 2 (ω, t)) :=
    hgmeas.comp hv
  let Bset : Set ℝ := Icc a b ∩
    {t : ℝ | NewtonSample.probeShellCutIntegrand S Xe X'e j R Q 2 2 (ω, t) ≠ 0}
  have hBmeas : MeasurableSet Bset :=
    measurableSet_Icc.inter (hmeas_t (measurableSet_singleton (0 : ℝ)).compl)
  have hBsub : Bset ⊆ Icc a b := fun t ht => ht.1
  have hBset_spec : ∀ t ∈ Bset,
      Q / 2 < probeB R X'e (fun u => S.U j u ω) t ∧
      probeB R X'e (fun u => S.U j u ω) t ≤ Q ∧
      probeD R X'e (fun u => S.U j u ω) t / 2 ≤
        probeR Xe (fun u => S.Y j u ω) t := by
    intro t ht
    have hne : NewtonSample.probeShellCutIntegrand S Xe X'e j R Q 2 2 (ω, t) ≠ 0 :=
      ht.2
    unfold NewtonSample.probeShellCutIntegrand at hne
    by_cases hshell : Q / 2 < probeB R X'e (fun u => S.U j u ω) t ∧
        probeB R X'e (fun u => S.U j u ω) t ≤ Q
    · have hcutne : NewtonSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t) ≠ 0 := by
        simpa [hshell] using hne
      have hcut : probeD R X'e (fun u => S.U j u ω) t / 2 ≤
          probeR Xe (fun u => S.Y j u ω) t := by
        unfold NewtonSample.probeCutIntegrand at hcutne
        by_cases hc : probeD R X'e (fun u => S.U j u ω) t / 2 ≤
            probeR Xe (fun u => S.Y j u ω) t
        · exact hc
        · simp [hc] at hcutne
      exact ⟨hshell.1, hshell.2, hcut⟩
    · simp [hshell] at hne
  have hBset_lower : ∀ t ∈ Bset, R / (2 * Q) ≤ r t := by
    intro t ht
    have hspec := hBset_spec t ht
    have htI := ht.1
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t = r t := by
      have h1 : probeR Xe (fun u => S.Y j u ω) t =
          probeR X (fun u => S.Y j u ω) t := by
        simp [probeR, Xe, extendByZero_eq htI]
      have h2 : r t = probeR X (fun u => S.Y j u ω) t := by
        simp [r, r0, htI]
      rw [h1, h2]
    have hbpos := probeB_pos hR0 X'e (fun u => S.U j u ω) t
    have hb_le : probeB R X'e (fun u => S.U j u ω) t ≤ Q := hspec.2.1
    have hRQ : R / Q ≤ R / probeB R X'e (fun u => S.U j u ω) t := by
      rw [div_le_div_iff₀ hQ hbpos]
      nlinarith [hb_le, hR0.le]
    have hd : R / Q ≤ probeD R X'e (fun u => S.U j u ω) t := by
      simpa [probeD] using hRQ
    have h1 : R / (2 * Q) ≤ probeD R X'e (fun u => S.U j u ω) t / 2 := by
      have h := div_le_div_of_nonneg_right hd (by norm_num : (0 : ℝ) ≤ 2)
      convert h using 1
      ring
    have h2 : R / (2 * Q) ≤ probeR Xe (fun u => S.Y j u ω) t :=
      h1.trans hspec.2.2
    rwa [← hR_eq]
  have hBset_pos : ∀ t ∈ Bset, 0 < r t := by
    intro t ht
    have hlow := hBset_lower t ht
    have hpos : 0 < R / (2 * Q) := by positivity
    linarith
  have hBset_val2 : ∀ t ∈ Bset,
      NewtonSample.probeShellCutIntegrand S Xe X'e j R Q 2 2 (ω, t) =
        (r t ^ 2)⁻¹ := by
    intro t ht
    have hspec := hBset_spec t ht
    have htI := ht.1
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t = r t := by
      have h1 : probeR Xe (fun u => S.Y j u ω) t =
          probeR X (fun u => S.Y j u ω) t := by
        simp [probeR, Xe, extendByZero_eq htI]
      have h2 : r t = probeR X (fun u => S.Y j u ω) t := by
        simp [r, r0, htI]
      rw [h1, h2]
    rw [NewtonSample.probeShellCutIntegrand,
      ite_eq_left ⟨hspec.1, hspec.2.1⟩, NewtonSample.probeCutIntegrand,
      ite_eq_left hspec.2.2, hR_eq]
  have hBset_val3 : ∀ t ∈ Bset,
      NewtonSample.probeShellCutIntegrand S Xe X'e j R Q 2 3 (ω, t) =
        (r t ^ 3)⁻¹ := by
    intro t ht
    have hspec := hBset_spec t ht
    have htI := ht.1
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t = r t := by
      have h1 : probeR Xe (fun u => S.Y j u ω) t =
          probeR X (fun u => S.Y j u ω) t := by
        simp [probeR, Xe, extendByZero_eq htI]
      have h2 : r t = probeR X (fun u => S.Y j u ω) t := by
        simp [r, r0, htI]
      rw [h1, h2]
    rw [NewtonSample.probeShellCutIntegrand,
      ite_eq_left ⟨hspec.1, hspec.2.1⟩, NewtonSample.probeCutIntegrand,
      ite_eq_left hspec.2.2, hR_eq]
  have hBset_zero3 : ∀ t ∈ Icc a b, t ∉ Bset →
      NewtonSample.probeShellCutIntegrand S Xe X'e j R Q 2 3 (ω, t) = 0 := by
    intro t htI hnot
    have hzero2 : NewtonSample.probeShellCutIntegrand S Xe X'e j R Q 2 2
        (ω, t) = 0 := by
      by_contra h
      exact hnot ⟨htI, h⟩
    have hnotSC : ¬ (Q / 2 < probeB R X'e (fun u => S.U j u ω) t ∧
        probeB R X'e (fun u => S.U j u ω) t ≤ Q ∧
        probeD R X'e (fun u => S.U j u ω) t / 2 ≤
          probeR Xe (fun u => S.Y j u ω) t) := by
      intro hl
      have hval2 : NewtonSample.probeShellCutIntegrand S Xe X'e j R Q 2 2
          (ω, t) = (probeR Xe (fun u => S.Y j u ω) t ^ 2)⁻¹ := by
        rw [NewtonSample.probeShellCutIntegrand, ite_eq_left ⟨hl.1, hl.2.1⟩,
          NewtonSample.probeCutIntegrand, ite_eq_left hl.2.2]
      have hpos : 0 < probeR Xe (fun u => S.Y j u ω) t := by
        have hdpos := le_probeD hR0 X'e (fun u => S.U j u ω) t
        linarith [hl.2.2, hdpos]
      have hne : (probeR Xe (fun u => S.Y j u ω) t ^ 2)⁻¹ ≠ 0 :=
        inv_ne_zero (pow_ne_zero 2 (ne_of_gt hpos))
      rw [hval2] at hzero2
      exact hne hzero2
    unfold NewtonSample.probeShellCutIntegrand
    by_cases hshell : Q / 2 < probeB R X'e (fun u => S.U j u ω) t ∧
        probeB R X'e (fun u => S.U j u ω) t ≤ Q
    · have hcut : ¬ (probeD R X'e (fun u => S.U j u ω) t / 2 ≤
          probeR Xe (fun u => S.Y j u ω) t) := by
        intro hc
        exact hnotSC ⟨hshell.1, hshell.2, hc⟩
      simp [hshell, NewtonSample.probeCutIntegrand, hcut]
    · simp [hshell]
  have h2 : (∫ t in Icc a b,
        NewtonSample.probeShellCutIntegrand S Xe X'e j R Q 2 2 (ω, t)) =
      ∫ t in Bset, (r t ^ 2)⁻¹ := by
    rw [← integral_indicator measurableSet_Icc]
    have hfun : (Icc a b).indicator (fun t =>
          NewtonSample.probeShellCutIntegrand S Xe X'e j R Q 2 2 (ω, t)) =
        Bset.indicator (fun t => (r t ^ 2)⁻¹) := by
      funext t
      by_cases ht : t ∈ Icc a b
      · by_cases hs : t ∈ {t : ℝ |
            NewtonSample.probeShellCutIntegrand S Xe X'e j R Q 2 2 (ω, t) ≠ 0}
        · have hmem : t ∈ Bset := ⟨ht, hs⟩
          rw [Set.indicator_of_mem ht, Set.indicator_of_mem hmem]
          exact hBset_val2 t hmem
        · have hnot : t ∉ Bset := fun h => hs h.2
          have hzero : NewtonSample.probeShellCutIntegrand S Xe X'e j R Q 2 2
              (ω, t) = 0 := by by_contra h; exact hs h
          rw [Set.indicator_of_mem ht, Set.indicator_of_notMem hnot, hzero]
      · have hnot : t ∉ Bset := fun h => ht h.1
        rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnot]
    rw [hfun, integral_indicator hBmeas]
  have h3 : (∫ t in Icc a b,
        NewtonSample.probeShellCutIntegrand S Xe X'e j R Q 2 3 (ω, t)) =
      ∫ t in Bset, (r t ^ 3)⁻¹ := by
    rw [← integral_indicator measurableSet_Icc]
    have hfun : (Icc a b).indicator (fun t =>
          NewtonSample.probeShellCutIntegrand S Xe X'e j R Q 2 3 (ω, t)) =
        Bset.indicator (fun t => (r t ^ 3)⁻¹) := by
      funext t
      by_cases ht : t ∈ Icc a b
      · by_cases hmem : t ∈ Bset
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem hmem]
          exact hBset_val3 t hmem
        · rw [Set.indicator_of_mem ht, Set.indicator_of_notMem hmem]
          exact hBset_zero3 t ht hmem
      · have hnot : t ∉ Bset := fun h => ht h.1
        rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnot]
    rw [hfun, integral_indicator hBmeas]
  have hh_le_one : probeH N ≤ 1 := by
    unfold probeH
    have h := Real.rpow_le_rpow_of_exponent_le (pull_probeLog_ge_one hN)
      (show (-(4 / 5 : ℝ)) ≤ 0 by norm_num)
    simpa [probeLog] using h
  have hBfin : volume Bset < ⊤ := (measure_mono hBsub).trans_lt measure_Icc_lt_top
  have : IsFiniteMeasure (volume.restrict Bset) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact hBfin
  have hr2_meas : Measurable (fun t : ℝ => (r t ^ 2)⁻¹) :=
    (hr_meas.pow_const 2).inv
  have hr3_meas : Measurable (fun t : ℝ => (r t ^ 3)⁻¹) :=
    (hr_meas.pow_const 3).inv
  have hint2 : IntegrableOn (fun t : ℝ => (r t ^ 2)⁻¹) Bset volume := by
    refine Integrable.of_bound hr2_meas.aestronglyMeasurable ((2 * Q / R) ^ 2) ?_
    filter_upwards [ae_restrict_mem hBmeas] with t ht
    have hlow := hBset_lower t ht
    have hlowpos : 0 < R / (2 * Q) := by positivity
    have hpow : (R / (2 * Q)) ^ 2 ≤ r t ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlow 2
    have h1 : (r t ^ 2)⁻¹ ≤ ((R / (2 * Q)) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hpow
    have h2 : ((R / (2 * Q)) ^ 2)⁻¹ = (2 * Q / R) ^ 2 := by
      field_simp [ne_of_gt hR0, ne_of_gt hQ]
    have hnonneg : 0 ≤ (r t ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    rw [Real.norm_of_nonneg hnonneg]
    exact h1.trans_eq h2
  have hint3 : IntegrableOn (fun t : ℝ => (r t ^ 3)⁻¹) Bset volume := by
    refine Integrable.of_bound hr3_meas.aestronglyMeasurable ((2 * Q / R) ^ 3) ?_
    filter_upwards [ae_restrict_mem hBmeas] with t ht
    have hlow := hBset_lower t ht
    have hlowpos : 0 < R / (2 * Q) := by positivity
    have hpow : (R / (2 * Q)) ^ 3 ≤ r t ^ 3 :=
      pow_le_pow_left₀ (by positivity) hlow 3
    have h1 : (r t ^ 3)⁻¹ ≤ ((R / (2 * Q)) ^ 3)⁻¹ :=
      inv_anti₀ (by positivity) hpow
    have h2 : ((R / (2 * Q)) ^ 3)⁻¹ = (2 * Q / R) ^ 3 := by
      field_simp [ne_of_gt hR0, ne_of_gt hQ]
    have hpos : 0 < r t := lt_of_lt_of_le hlowpos hlow
    have hnonneg : 0 ≤ (r t ^ 3)⁻¹ := inv_nonneg.mpr (pow_nonneg hpos.le 3)
    rw [Real.norm_of_nonneg hnonneg]
    exact h1.trans_eq h2
  have hdist : ∀ p : ℝ, 0 < p → volume (Bset ∩ {t | r t ≤ p}) ≤
      ENNReal.ofReal (C₀ * p / Q) := by
    intro p hp
    by_cases hp_small : p < R / (2 * Q)
    · have hempty : Bset ∩ {t | r t ≤ p} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro t ht
        have hlow := hBset_lower t ht.1
        have hle : r t ≤ p := ht.2
        linarith
      rw [hempty, measure_empty]
      exact zero_le
    · have hp_ge : R / (2 * Q) ≤ p := le_of_not_gt hp_small
      by_cases hQgt : 2 * Real.sqrt R < Q
      · have hvol := hC_dur hN S ω R s hR0 hR1 hs0.le hsB hRlow TG i hIs' j a b h0a hab hbs
          (Q := Q) (p := p) hQ hQgt hp_ge
        have hsub' : Bset ∩ {t | r t ≤ p} ⊆
            Icc a b ∩ {t : ℝ | Q / 2 < probeB R (TG.v i) (fun u => S.U j u ω) t ∧
              probeB R (TG.v i) (fun u => S.U j u ω) t ≤ Q} ∩
            {t : ℝ | probeR (TG.x i) (fun u => S.Y j u ω) t ≤ p} := by
          intro t ht
          have hspec := hBset_spec t ht.1
          have htI := ht.1.1
          have hX'eq : X'e t = TG.v i t := extendByZero_eq htI
          have hB_eq : probeB R X'e (fun u => S.U j u ω) t =
              probeB R (TG.v i) (fun u => S.U j u ω) t := by
            simp [probeB, hX'eq]
          have hR_eq : probeR Xe (fun u => S.Y j u ω) t =
              probeR (TG.x i) (fun u => S.Y j u ω) t := by
            simp [probeR, Xe, X, extendByZero_eq htI]
          have hr_eq : r t = probeR (TG.x i) (fun u => S.Y j u ω) t := by
            simp [r, r0, X, htI]
          refine ⟨⟨htI, ?_, ?_⟩, ?_⟩
          · simpa [hB_eq] using hspec.1
          · simpa [hB_eq] using hspec.2.1
          · show probeR (TG.x i) (fun u => S.Y j u ω) t ≤ p
            rw [← hr_eq]
            exact ht.2
        have hvol_le : volume (Bset ∩ {t | r t ≤ p}) ≤
            ENNReal.ofReal (C_dur * p / Q) :=
          (measure_mono hsub').trans hvol
        refine hvol_le.trans ?_
        have hC_dur_le : C_dur ≤ C₀ := le_max_left C_dur 16
        have hle : C_dur * p / Q ≤ C₀ * p / Q := by
          have hpQ_nonneg : 0 ≤ p / Q := by positivity
          have h := mul_le_mul_of_nonneg_right hC_dur_le hpQ_nonneg
          convert h using 1 <;> ring
        exact ENNReal.ofReal_le_ofReal hle
      · have hba_le : b - a ≤ 2 := by
          have h2h : b - a ≤ 2 * probeH N := hlen
          nlinarith [h2h, hh_le_one, (probeH_pos (by omega : 1 < N)).le]
        have hQ2le : Q ^ 2 ≤ 4 * R := by
          have hQle : Q ≤ 2 * Real.sqrt R := le_of_not_gt hQgt
          nlinarith [Real.sq_sqrt hR0.le, hQle, hQ]
        have hpQ_ge : (1 / 8 : ℝ) ≤ p / Q := by
          have hR_le : R ≤ 2 * Q * p := by
            have hmul := mul_le_mul_of_nonneg_right hp_ge (by positivity : (0 : ℝ) ≤ 2 * Q)
            have hleft : R / (2 * Q) * (2 * Q) = R := by
              field_simp [ne_of_gt hR0, ne_of_gt hQ]
            rwa [hleft, mul_comm] at hmul
          have h1 : R / (2 * Q ^ 2) ≤ p / Q := by
            rw [div_le_div_iff₀ (by positivity) hQ]
            nlinarith [hR_le, hQ]
          have h2 : (1 / 8 : ℝ) ≤ R / (2 * Q ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith [hQ2le, hR0]
          exact h2.trans h1
        have hC0_ge : 16 ≤ C₀ := le_max_right _ _
        have hb_le_C : b - a ≤ C₀ * p / Q := by
          have hC0pQ : 2 ≤ C₀ * p / Q := by
            have htmp : (16 : ℝ) * (1 / 8) ≤ C₀ * (p / Q) :=
              mul_le_mul hC0_ge hpQ_ge (by norm_num) (by positivity)
            calc (2 : ℝ) = 16 * (1 / 8) := by norm_num
              _ ≤ C₀ * (p / Q) := htmp
              _ = C₀ * p / Q := by ring
          linarith
        have hvol_le : volume (Bset ∩ {t | r t ≤ p}) ≤ ENNReal.ofReal (b - a) := by
          calc volume (Bset ∩ {t | r t ≤ p}) ≤ volume (Icc a b) :=
                measure_mono (Set.inter_subset_left.trans hBsub)
            _ = ENNReal.ofReal (b - a) := Real.volume_Icc
        exact hvol_le.trans (ENNReal.ofReal_le_ofReal hb_le_C)
  have hcongr_shell : ∀ (ν : ℕ) {t : ℝ}, t ∈ Icc a b →
      NewtonSample.probeShellCutIntegrand S (TG.x i) (TG.v i) j R Q 2 ν (ω, t) =
        NewtonSample.probeShellCutIntegrand S Xe X'e j R Q 2 ν (ω, t) := by
    intro ν t ht
    have hXeq : Xe t = TG.x i t := extendByZero_eq ht
    have hX'eq : X'e t = TG.v i t := extendByZero_eq ht
    have hB_eq : probeB R X'e (fun u => S.U j u ω) t =
        probeB R (TG.v i) (fun u => S.U j u ω) t := by
      simp [probeB, hX'eq]
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t =
        probeR (TG.x i) (fun u => S.Y j u ω) t := by
      simp [probeR, hXeq]
    have hD_eq : probeD R X'e (fun u => S.U j u ω) t =
        probeD R (TG.v i) (fun u => S.U j u ω) t := by
      simp only [probeD]
      rw [probeB_congr_point hX'eq]
    simp [NewtonSample.probeShellCutIntegrand, NewtonSample.probeCutIntegrand,
      hB_eq, hR_eq, hD_eq]
  have h2_orig : (∫ t in Icc a b,
        NewtonSample.probeShellCutIntegrand S (TG.x i) (TG.v i) j R Q 2 2 (ω, t)) =
      ∫ t in Icc a b,
        NewtonSample.probeShellCutIntegrand S Xe X'e j R Q 2 2 (ω, t) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact hcongr_shell 2 ht
  have h3_orig : (∫ t in Icc a b,
        NewtonSample.probeShellCutIntegrand S (TG.x i) (TG.v i) j R Q 2 3 (ω, t)) =
      ∫ t in Icc a b,
        NewtonSample.probeShellCutIntegrand S Xe X'e j R Q 2 3 (ω, t) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact hcongr_shell 3 ht
  have hsq := ordered_impulse_sq_real hBmeas hr_meas hBset_pos hC₀_pos.le hQ hdist hint2 hint3
  rw [h2_orig, h2, h3_orig, h3]
  exact hsq

end NewtonI
