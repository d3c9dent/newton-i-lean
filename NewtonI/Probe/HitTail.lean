import NewtonI.Probe.HitBound
 
/-! Newton-I, §3.2. Adapted from CoulombR3.Section1.ProbeConcentration.
The characteristics follow the attractive field. -/
open scoped BigOperators Classical ENNReal
open MeasureTheory ProbabilityTheory Set
open CoulombR3.Section1
namespace NewtonI
universe u
set_option maxHeartbeats 1500000

open CoulombR3.Section1.Prob
/-- Integrals of the `20 d` hit functional: its mean is `R^{-1}` times the hit probability and
its second moment is `R^{-2}` times the hit probability. -/
lemma pull_probeHit20Var_integral_eq
    {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (R : ℝ) (j : Fin N)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T) (hR : 0 < R)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    (∫ ω, pull_probeHit20Var B X X' R (Icc a b) (S.Z j ω) ∂S.P =
        R⁻¹ * S.P.real {ω : Ω | ∃ t ∈ Icc a b,
          probeR X (fun u => S.Y j u ω) t ≤ 20 * probeD R X' (fun u => S.U j u ω) t}) ∧
    (∫ ω, (pull_probeHit20Var B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P =
        (R⁻¹) ^ 2 * S.P.real {ω : Ω | ∃ t ∈ Icc a b,
          probeR X (fun u => S.Y j u ω) t ≤ 20 * probeD R X' (fun u => S.U j u ω) t}) := by
  let H : Set Ω := {ω : Ω | ∃ t ∈ Icc a b,
    probeR X (fun u => S.Y j u ω) t ≤ 20 * probeD R X' (fun u => S.U j u ω) t}
  have hHmeas : MeasurableSet H :=
    pull_measurableSet_probeHit_const S X X' R j (20 : ℝ) hab hsub hR hX hX'
  have hval : ∀ ω : Ω, pull_probeHit20Var B X X' R (Icc a b) (S.Z j ω) =
      if ω ∈ H then R⁻¹ else 0 := by
    intro ω
    simp [pull_probeHit20Var, H, NewtonSample.Y, NewtonSample.U]
  have hfun1 : (fun ω => pull_probeHit20Var B X X' R (Icc a b) (S.Z j ω)) =
      H.indicator (fun _ => R⁻¹) := by
    funext ω
    exact hval ω
  have hfun2 : (fun ω => (pull_probeHit20Var B X X' R (Icc a b) (S.Z j ω)) ^ 2) =
      H.indicator (fun _ => (R⁻¹) ^ 2) := by
    funext ω
    rw [hval ω]
    by_cases h : ω ∈ H <;> simp [h]
  constructor
  · rw [hfun1, integral_indicator_const (R⁻¹) hHmeas]
    simp only [smul_eq_mul]
    ring
  · rw [hfun2, integral_indicator_const ((R⁻¹) ^ 2) hHmeas]
    simp only [smul_eq_mul]
    ring

/-- Mean and second moment of the `20 d` hit functional: `E = O(R h)` and
`E (X^2) = O(h)`. -/
lemma pull_probeHit20Var_mean_and_second (B : NewtonBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : NewtonSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 / 4 →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        2 * (R * (Real.log (N : ℝ)) ^ 2) ≤ Real.sqrt R →
        0 ≤ s → s ≤ B.T →
        ∀ {k : ℕ} (TG : Net.TestGroup k) (i : Fin k),
          IsPullMember B N k_star R s TG i →
          ∀ (j : Fin N) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
            (∫ ω, pull_probeHit20Var B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω) ∂S.P ≤
                C * R * probeH N) ∧
            (∫ ω, (pull_probeHit20Var B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P ≤
                C * probeH N) := by
  obtain ⟨C20, hC20_pos, h20⟩ := pull_probeHit20_probability_le B k_star
  refine ⟨C20, hC20_pos, ?_⟩
  intro N hN Ω _ S R s hR0 hRle hRlow hRL2 h0s hsB k TG i hIs j a b h0a hab hbs hlen
  have : IsProbabilityMeasure S.P := S.hP
  rcases hIs with ⟨hk, hnet⟩
  have hIs' : IsPullMember B N k_star R s TG i := ⟨hk, hnet⟩
  rcases hnet with ⟨hTN, hTt, hInfo, hg⟩
  have hXcont : ContinuousOn (TG.x i) (Icc a b) := by
    have h : ContinuousOn (TG.x i) (Icc (0 : ℝ) s) := by
      simpa [Net.GroupSystem.J, TG.ht₀, hTt] using TG.hx_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hX'cont : ContinuousOn (TG.v i) (Icc a b) := by
    have h : ContinuousOn (TG.v i) (Icc (0 : ℝ) s) := by
      simpa [Net.GroupSystem.J, TG.ht₀, hTt] using TG.hv_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hsub : Icc a b ⊆ Icc (0 : ℝ) B.T :=
    fun t ht => ⟨h0a.trans ht.1, (ht.2.trans hbs).trans hsB⟩
  let H : Set Ω := {ω : Ω | ∃ t ∈ Icc a b,
    probeR (TG.x i) (fun u => S.Y j u ω) t ≤
      20 * probeD R (TG.v i) (fun u => S.U j u ω) t}
  have hint := pull_probeHit20Var_integral_eq S (TG.x i) (TG.v i) R j hab hsub hR0 hXcont hX'cont
  have hprob := h20 hN S R s hR0 hRle hRlow hRL2 h0s hsB TG i hIs' j a b h0a hab hbs hlen
  constructor
  · have h1 : (∫ ω, pull_probeHit20Var B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω) ∂S.P) =
        R⁻¹ * S.P.real H := by simpa [H] using hint.1
    rw [h1]
    calc R⁻¹ * S.P.real H ≤ R⁻¹ * (C20 * R ^ 2 * probeH N) :=
          mul_le_mul_of_nonneg_left hprob (by positivity)
      _ = C20 * R * probeH N := by
          field_simp [ne_of_gt hR0]
  · have h2 : (∫ ω, (pull_probeHit20Var B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P) =
        (R⁻¹) ^ 2 * S.P.real H := by simpa [H] using hint.2
    rw [h2]
    calc (R⁻¹) ^ 2 * S.P.real H ≤ (R⁻¹) ^ 2 * (C20 * R ^ 2 * probeH N) :=
          mul_le_mul_of_nonneg_left hprob (by positivity)
      _ = C20 * probeH N := by
          field_simp [ne_of_gt hR0]

lemma pull_probeLog_ge_one {N : ℕ} (hN : 256 ≤ N) : 1 ≤ probeLog N := by
  have hExp : Real.exp 1 < (N : ℝ) := by
    have h1 := Real.exp_one_lt_d9
    have hN' : (256 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlog : 1 ≤ Real.log (N : ℝ) :=
    le_of_lt ((Real.lt_log_iff_exp_lt (show (0 : ℝ) < (N : ℝ) by positivity)).mpr hExp)
  simpa [probeLog] using hlog

/-- **i.i.d. Bernstein tail for the `20 d` hit functional.**  The deviation is measured on the
sum of `N` copies at `t = N R h`; the variance bound is `C h` and the deterministic bound is
`R⁻¹`. -/
lemma pull_probeHit20_iid_tail (B : NewtonBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : NewtonSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 / 4 →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        2 * (R * (Real.log (N : ℝ)) ^ 2) ≤ Real.sqrt R →
        0 ≤ s → s ≤ B.T →
        ∀ {k : ℕ} (TG : Net.TestGroup k) (i : Fin k),
          IsPullMember B N k_star R s TG i →
          ∀ (j0 : Fin N) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
            S.P.real {ω : Ω | (N : ℝ) * R * probeH N ≤
                |∑ j : Fin N, pull_probeHit20Var B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω) -
                  (N : ℝ) * (S.P[fun ω =>
                    pull_probeHit20Var B (TG.x i) (TG.v i) R (Icc a b) (S.Z j0 ω)])|} ≤
              C * Real.exp (-(c * (N : ℝ) * R ^ 2 * probeH N / probeLog N)) := by
  obtain ⟨C20, hC20_pos, h20⟩ := pull_probeHit20Var_mean_and_second B k_star
  let c0 : ℝ := 1 / (2 * (C20 + 2 / 3))
  have hc0_pos : 0 < c0 := by positivity
  refine ⟨2, by norm_num, c0, hc0_pos, ?_⟩
  intro N hN Ω _ S R s hR0 hRle hRlow hRL2 h0s hsB k TG i hIs j0 a b h0a hab hbs hlen
  have : IsProbabilityMeasure S.P := S.hP
  have hNpos : 0 < N := by omega
  have hNge1 : 1 < N := by omega
  have hhpos : 0 < probeH N := probeH_pos hNge1
  have hLpos : 0 < probeLog N := probeLog_pos hNge1
  rcases hIs with ⟨hk, hnet⟩
  have hIs' : IsPullMember B N k_star R s TG i := ⟨hk, hnet⟩
  rcases hnet with ⟨hTN, hTt, hInfo, hg⟩
  have hXcont : ContinuousOn (TG.x i) (Icc a b) := by
    have h : ContinuousOn (TG.x i) (Icc (0 : ℝ) s) := by
      simpa [Net.GroupSystem.J, TG.ht₀, hTt] using TG.hx_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hX'cont : ContinuousOn (TG.v i) (Icc a b) := by
    have h : ContinuousOn (TG.v i) (Icc (0 : ℝ) s) := by
      simpa [Net.GroupSystem.J, TG.ht₀, hTt] using TG.hv_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hsub : Icc a b ⊆ Icc (0 : ℝ) B.T :=
    fun t ht => ⟨h0a.trans ht.1, (ht.2.trans hbs).trans hsB⟩
  let g : PhasePoint → ℝ := pull_probeHit20Var B (TG.x i) (TG.v i) R (Icc a b)
  have hg : Measurable g := pull_measurable_probeHit20Var B (TG.x i) (TG.v i) R
    hab hsub hR0 hXcont hX'cont
  have hsec : ∫ ω, (g (S.Z j0 ω)) ^ 2 ∂S.P ≤ C20 * probeH N := by
    have h := (h20 hN S R s hR0 hRle hRlow hRL2 h0s hsB TG i hIs' j0 a b h0a hab hbs hlen).2
    simpa [g] using h
  have hbound : ∀ᵐ ω ∂S.P, |g (S.Z j0 ω)| ≤ R⁻¹ := by
    filter_upwards with ω
    change |(if (∃ t ∈ Icc a b,
        probeR (TG.x i) (fun u => (B.Φ u (S.Z j0 ω)).1) t ≤
          20 * probeD R (TG.v i) (fun u => (B.Φ u (S.Z j0 ω)).2) t)
      then R⁻¹ else 0)| ≤ R⁻¹
    split_ifs
    · rw [abs_of_nonneg (inv_nonneg.mpr hR0.le)]
    · rw [abs_zero]
      exact inv_nonneg.mpr hR0.le
  have htail := pull_probe_iid_tail_of_second_moment (v := C20 * probeH N) (Bnd := R⁻¹)
    (t := (N : ℝ) * R * probeH N) S hg j0 hNpos (by positivity) (by positivity) hsec hbound
    (by positivity)
  have hexp_pos : ((N : ℝ) * R * probeH N) ^ 2 /
        (2 * ((N : ℝ) * (C20 * probeH N) +
          (2 * R⁻¹) * ((N : ℝ) * R * probeH N) / 3)) =
      c0 * (N : ℝ) * R ^ 2 * probeH N := by
    dsimp [c0]
    field_simp [ne_of_gt hR0, ne_of_gt hhpos, ne_of_gt hC20_pos]
  have hexp : -((N : ℝ) * R * probeH N) ^ 2 /
        (2 * ((N : ℝ) * (C20 * probeH N) +
          (2 * R⁻¹) * ((N : ℝ) * R * probeH N) / 3)) =
      -(c0 * (N : ℝ) * R ^ 2 * probeH N) := by
    rw [show -((N : ℝ) * R * probeH N) ^ 2 /
          (2 * ((N : ℝ) * (C20 * probeH N) +
            (2 * R⁻¹) * ((N : ℝ) * R * probeH N) / 3)) =
        -(((N : ℝ) * R * probeH N) ^ 2 /
          (2 * ((N : ℝ) * (C20 * probeH N) +
            (2 * R⁻¹) * ((N : ℝ) * R * probeH N) / 3))) by ring]
    rw [hexp_pos]
  rw [hexp] at htail
  refine htail.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hLge1 : 1 ≤ probeLog N := pull_probeLog_ge_one hN
  have hXnn : 0 ≤ c0 * (N : ℝ) * R ^ 2 * probeH N := by positivity
  have hdiv : c0 * (N : ℝ) * R ^ 2 * probeH N / probeLog N ≤
      c0 * (N : ℝ) * R ^ 2 * probeH N := by
    rw [div_le_iff₀ hLpos]
    nlinarith [hLge1, hXnn]
  linarith


lemma pull_sum_probeHit20Var_eq (B : NewtonBackground) (X X' : ℝ → R3) {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (S : NewtonSample B N Ω) (R : ℝ) (J' : Set ℝ) (ω : Ω) :
    (∑ j : Fin N, pull_probeHit20Var B X X' R J' (S.Z j ω)) =
      R⁻¹ * ((probeHits20 X X' (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R J').card : ℝ) := by
  rw [probeHits20_card_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : ∃ t ∈ J', probeR X (fun u => S.Y j u ω) t ≤
      20 * probeD R X' (fun u => S.U j u ω) t
  · have h' : ∃ t ∈ J', probeR X (fun u => (B.Φ u (S.Z j ω)).1) t ≤
        20 * probeD R X' (fun u => (B.Φ u (S.Z j ω)).2) t := by
      simpa [NewtonSample.Y, NewtonSample.U] using h
    simp [pull_probeHit20Var, h, h']
  · have h' : ¬ ∃ t ∈ J', probeR X (fun u => (B.Φ u (S.Z j ω)).1) t ≤
        20 * probeD R X' (fun u => (B.Φ u (S.Z j ω)).2) t := by
      intro hh
      exact h (by simpa [NewtonSample.Y, NewtonSample.U] using hh)
    simp [pull_probeHit20Var, h, h']

/-- **Sample-average concentration for the `20 d` hit count.**  On an event of probability
`≥ 1 - C exp(-c N R² h / L)` the number of indices hitting `{r ≤ 20 d}` is at most
`C N R² h`. -/
theorem pull_probeHit20_concentration (B : NewtonBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : NewtonSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 / 4 →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        2 * (R * (Real.log (N : ℝ)) ^ 2) ≤ Real.sqrt R →
        0 ≤ s → s ≤ B.T →
        ∀ {k : ℕ} (TG : Net.TestGroup k) (i : Fin k),
          IsPullMember B N k_star R s TG i →
          ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
            ∃ E : Set Ω, MeasurableSet E ∧
              S.P.real E ≥
                1 - C * Real.exp (-(c * (N : ℝ) * R ^ 2 * probeH N / probeLog N)) ∧
              ∀ ω ∈ E,
                ((probeHits20 (TG.x i) (TG.v i) (fun j t => S.Y j t ω)
                    (fun j t => S.U j t ω) R (Icc a b)).card : ℝ) ≤
                  C * (N : ℝ) * R ^ 2 * probeH N := by
  obtain ⟨Ciid, hCiid_pos, ciid, hciid_pos, htail⟩ := pull_probeHit20_iid_tail B k_star
  obtain ⟨Cms, hCms_pos, hms⟩ := pull_probeHit20Var_mean_and_second B k_star
  let C : ℝ := max Ciid (Cms + 1)
  have hCpos : 0 < C := lt_of_lt_of_le hCiid_pos (le_max_left _ _)
  refine ⟨C, hCpos, ciid, hciid_pos, ?_⟩
  intro N hN Ω _ S R s hR0 hRle hRlow hRL2 h0s hsB k TG i hIs a b h0a hab hbs hlen
  have : IsProbabilityMeasure S.P := S.hP
  have hNpos : 0 < N := by omega
  have hNge1 : 1 < N := by omega
  let jref : Fin N := ⟨0, hNpos⟩
  let g : Fin N → Ω → ℝ := fun j ω =>
    pull_probeHit20Var B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω)
  let m : ℝ := S.P[fun ω => g jref ω]
  let Bad : Set Ω := {ω : Ω | (N : ℝ) * R * probeH N ≤
    |∑ j : Fin N, g j ω - (N : ℝ) * m|}
  let E : Set Ω := Badᶜ
  rcases hIs with ⟨hk, hnet⟩
  have hIs' : IsPullMember B N k_star R s TG i := ⟨hk, hnet⟩
  rcases hnet with ⟨hTN, hTt, hInfo, hg⟩
  have hXcont : ContinuousOn (TG.x i) (Icc a b) := by
    have h : ContinuousOn (TG.x i) (Icc (0 : ℝ) s) := by
      simpa [Net.GroupSystem.J, TG.ht₀, hTt] using TG.hx_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hX'cont : ContinuousOn (TG.v i) (Icc a b) := by
    have h : ContinuousOn (TG.v i) (Icc (0 : ℝ) s) := by
      simpa [Net.GroupSystem.J, TG.ht₀, hTt] using TG.hv_cont i
    exact h.mono (fun t ht => ⟨h0a.trans ht.1, ht.2.trans hbs⟩)
  have hsub : Icc a b ⊆ Icc (0 : ℝ) B.T :=
    fun t ht => ⟨h0a.trans ht.1, (ht.2.trans hbs).trans hsB⟩
  have hgmeas : ∀ j : Fin N, Measurable (fun ω => g j ω) := by
    intro j
    exact (pull_measurable_probeHit20Var B (TG.x i) (TG.v i) R hab hsub hR0 hXcont hX'cont).comp
      (S.hZ_meas j)
  have hsum_meas : Measurable (fun ω : Ω => ∑ j : Fin N, g j ω) :=
    Finset.measurable_sum Finset.univ (fun j _ => hgmeas j)
  have hBadmeas : MeasurableSet Bad := by
    have hmeas : Measurable (fun ω : Ω => |∑ j : Fin N, g j ω - (N : ℝ) * m|) :=
      (hsum_meas.sub measurable_const).abs
    exact measurableSet_le measurable_const hmeas
  have hEmeas : MeasurableSet E := hBadmeas.compl
  have hbad_bound := htail hN S R s hR0 hRle hRlow hRL2 h0s hsB TG i hIs' jref a b
    h0a hab hbs hlen
  have hPbad : S.P.real Bad ≤
      Ciid * Real.exp (-(ciid * (N : ℝ) * R ^ 2 * probeH N / probeLog N)) := by
    simpa [Bad, g, m] using hbad_bound
  have hP_E : S.P.real E ≥
      1 - C * Real.exp (-(ciid * (N : ℝ) * R ^ 2 * probeH N / probeLog N)) := by
    have hcompl := measureReal_compl (μ := S.P) hBadmeas
    have hEeq : S.P.real E = 1 - S.P.real Bad := by simpa [E] using hcompl
    rw [hEeq]
    have hExp_pos : 0 < Real.exp (-(ciid * (N : ℝ) * R ^ 2 * probeH N / probeLog N)) :=
      Real.exp_pos _
    have hCge : Ciid ≤ C := le_max_left _ _
    have hmul : Ciid * Real.exp (-(ciid * (N : ℝ) * R ^ 2 * probeH N / probeLog N)) ≤
        C * Real.exp (-(ciid * (N : ℝ) * R ^ 2 * probeH N / probeLog N)) :=
      mul_le_mul_of_nonneg_right hCge hExp_pos.le
    linarith
  refine ⟨E, hEmeas, hP_E, ?_⟩
  intro ω hω
  have hnot : ¬ ((N : ℝ) * R * probeH N ≤ |∑ j : Fin N, g j ω - (N : ℝ) * m|) := by
    simpa [E, Bad] using hω
  have hlt : |∑ j : Fin N, g j ω - (N : ℝ) * m| < (N : ℝ) * R * probeH N :=
    lt_of_not_ge hnot
  have hsum_le : ∑ j : Fin N, g j ω ≤ (N : ℝ) * m + (N : ℝ) * R * probeH N := by
    have h1 : ∑ j : Fin N, g j ω - (N : ℝ) * m ≤
        |∑ j : Fin N, g j ω - (N : ℝ) * m| := le_abs_self _
    linarith
  have hm_bound : m ≤ Cms * R * probeH N := by
    have h := (hms hN S R s hR0 hRle hRlow hRL2 h0s hsB TG i hIs' jref a b h0a hab hbs hlen).1
    simpa [m, g] using h
  have hNm : (N : ℝ) * m ≤ (N : ℝ) * (Cms * R * probeH N) :=
    mul_le_mul_of_nonneg_left hm_bound (by positivity)
  have hsum_le2 : ∑ j : Fin N, g j ω ≤
      (N : ℝ) * (Cms * R * probeH N) + (N : ℝ) * R * probeH N := by linarith
  have hcard_eq : ((probeHits20 (TG.x i) (TG.v i) (fun j t => S.Y j t ω)
      (fun j t => S.U j t ω) R (Icc a b)).card : ℝ) =
      R * ∑ j : Fin N, g j ω := by
    rw [pull_sum_probeHit20Var_eq B (TG.x i) (TG.v i) S R (Icc a b) ω]
    field_simp [ne_of_gt hR0]
  rw [hcard_eq]
  have hCge : Cms + 1 ≤ C := le_max_right _ _
  calc R * ∑ j : Fin N, g j ω
      ≤ R * ((N : ℝ) * (Cms * R * probeH N) + (N : ℝ) * R * probeH N) :=
        mul_le_mul_of_nonneg_left hsum_le2 hR0.le
    _ = (Cms + 1) * (N : ℝ) * R ^ 2 * probeH N := by ring
    _ ≤ C * (N : ℝ) * R ^ 2 * probeH N :=
        by
          have hbase : (Cms + 1) * (N : ℝ) * R ^ 2 ≤ C * (N : ℝ) * R ^ 2 := by
            have h1 : (Cms + 1) * (N : ℝ) ≤ C * (N : ℝ) :=
              mul_le_mul_of_nonneg_right hCge (by positivity : (0 : ℝ) ≤ N)
            exact mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ R ^ 2)
          exact mul_le_mul_of_nonneg_right hbase
            (probeH_pos hNge1).le

end NewtonI
