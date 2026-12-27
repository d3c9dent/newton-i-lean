import NewtonI.Probe.Absolute
 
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
/-- Mean bound `E A = O(h)` for the `A` functional. -/
lemma pull_probeAVar_mean_le (B : NewtonBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : NewtonSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        R * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt R →
        0 ≤ s → s ≤ B.T →
        ∀ {k : ℕ} (TG : Net.TestGroup k) (i : Fin k),
          IsPullMember B N k_star R s TG i →
          ∀ (j : Fin N) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
            (∫ ω, pull_probeAVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω) ∂S.P) ≤
              C * probeH N := by
  let C_ap := probeCap k_star
  have hCap_pos := probeCap_pos k_star
  let Crad : ℝ := B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) *
      (32 * unitBallVolumeR3 * (C_ap + B.C0))
  have hCrad_nonneg : 0 ≤ Crad := by
    have hV := unitBallVolumeR3_nonneg
    have hC0 : 0 ≤ B.C0 := by linarith [B.hC0]
    have hCapC0 : 0 ≤ C_ap + B.C0 := by linarith [hCap_pos, hC0]
    dsimp [Crad]
    exact mul_nonneg
      (mul_nonneg B.hCf.le (mul_nonneg (pow_nonneg (by positivity) 3) hV))
      (mul_nonneg (mul_nonneg (by norm_num) hV) hCapC0)
  let C : ℝ := 2 * Crad + 2
  have hCpos : 0 < C := by
    have : 0 ≤ 2 * Crad := by positivity
    dsimp [C]
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro N hN Ω _ S R s hR0 hRle hRlow hRL2 h0s hsB k TG i hIs j a b h0a hab hbs hlen
  have : IsProbabilityMeasure S.P := S.hP
  rcases hIs with ⟨hk, hnet⟩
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
  have hTGbound : ∀ t ∈ Icc a b, ‖TG.x i t‖ ≤ C_ap := by
    intro t ht
    have htJ : t ∈ TG.J := by
      have ht0s : t ∈ Icc (0 : ℝ) s := ⟨h0a.trans ht.1, ht.2.trans hbs⟩
      simpa [Net.GroupSystem.J, TG.ht₀, hTt] using ht0s
    exact hInfo.position t htJ
  have hswap := NewtonSample.integral_probeRawIntegral_div_swap S (TG.x i) (TG.v i)
    j R 2 2 hab hsub hR0 (by norm_num) hXcont hX'cont
  have hAVar_eq : (∫ ω, pull_probeAVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω) ∂S.P) =
      ∫ t in Icc a b, (∫ ω, NewtonSample.probeCutIntegrand S (TG.x i) (TG.v i)
        j R 2 2 (ω, t) ∂S.P) := by
    simpa [pull_probeAVar, probeRawIntegral, NewtonSample.Y, NewtonSample.U] using hswap
  let Forig : ℝ → ℝ := fun t =>
    ∫ ω, NewtonSample.probeCutIntegrand S (TG.x i) (TG.v i) j R 2 2 (ω, t) ∂S.P
  let Xe : ℝ → R3 := extendByZero (TG.x i) a b
  let X'e : ℝ → R3 := extendByZero (TG.v i) a b
  have hXe : Measurable Xe := measurable_extendByZero hXcont
  have hX'e : Measurable X'e := measurable_extendByZero hX'cont
  have hgE : Measurable (NewtonSample.probeCutIntegrand S Xe X'e j R 2 2) :=
    NewtonSample.measurable_probeCutIntegrand S Xe X'e j R 2 2 hXe hX'e
  let Fext : ℝ → ℝ := fun t =>
    ∫ ω, NewtonSample.probeCutIntegrand S Xe X'e j R 2 2 (ω, t) ∂S.P
  have hFext_strong : StronglyMeasurable Fext := by
    have h : StronglyMeasurable
        (fun t : ℝ => ∫ ω, NewtonSample.probeCutIntegrand S Xe X'e j R 2 2
          (ω, t) ∂S.P) :=
      hgE.stronglyMeasurable.integral_prod_left' (μ := S.P)
    simpa [Fext] using h
  have hForig_eq : ∀ t ∈ Icc a b, Forig t = Fext t := by
    intro t ht
    apply integral_congr_ae
    filter_upwards with ω
    have hXe_eq : Xe t = TG.x i t := extendByZero_eq ht
    have hX'e_eq : X'e t = TG.v i t := extendByZero_eq ht
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t =
        probeR (TG.x i) (fun u => S.Y j u ω) t := by simp [probeR, hXe_eq]
    have hD_eq : probeD R X'e (fun u => S.U j u ω) t =
        probeD R (TG.v i) (fun u => S.U j u ω) t := by
      simp only [probeD]
      rw [probeB_congr_point hX'e_eq]
    simp only [NewtonSample.probeCutIntegrand, hR_eq, hD_eq]
  have hForig_ae : AEStronglyMeasurable Forig (volume.restrict (Icc a b)) := by
    have hcongr : Forig =ᵐ[volume.restrict (Icc a b)] Fext := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hForig_eq t ht
    exact (aestronglyMeasurable_congr hcongr).mpr hFext_strong.aestronglyMeasurable
  have hForig_norm : ∀ t : ℝ, ‖Forig t‖ ≤ (2 / R) ^ 2 := by
    intro t
    have h := norm_integral_le_of_norm_le_const (μ := S.P)
      (f := fun ω => NewtonSample.probeCutIntegrand S (TG.x i) (TG.v i) j R 2 2 (ω, t))
      (C := (2 / R) ^ 2)
      (Filter.Eventually.of_forall fun ω =>
        NewtonSample.norm_probeCutIntegrand_le S (TG.x i) (TG.v i) j hR0
          (by norm_num) 2 (ω, t))
    simpa [Forig] using h
  have hIccfin : volume (Icc a b) < ⊤ := measure_Icc_lt_top
  have hIccne : volume (Icc a b) ≠ ⊤ := hIccfin.ne
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact hIccfin
  have hForig_int : IntegrableOn Forig (Icc a b) volume := by
    refine Integrable.of_bound hForig_ae ((2 / R) ^ 2) ?_
    filter_upwards with t
    exact hForig_norm t
  have hForig_bound : ∀ t ∈ Icc a b, Forig t ≤ Crad := by
    intro t ht
    have htT : t ∈ Icc (0 : ℝ) B.T :=
      ⟨h0a.trans ht.1, (ht.2.trans hbs).trans hsB⟩
    have hphase := NewtonSample.integral_probeCutIntegrand_eq_phaseDensity
      S (TG.x i) (TG.v i) j R 2 2 htT
    have hbound := pull_probeCutIntegrandPhase_sq_integral_le B htT (TG.x i) (TG.v i) R hR0 hRle
    have hxm : ‖TG.x i t‖ ≤ C_ap := hTGbound t ht
    have hpre : 0 ≤ B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) *
        (32 * unitBallVolumeR3) := by
      have hV := unitBallVolumeR3_nonneg
      have hC0 : 0 ≤ B.C0 := by linarith [B.hC0]
      exact mul_nonneg
        (mul_nonneg B.hCf.le (mul_nonneg (pow_nonneg (by positivity) 3) hV))
        (mul_nonneg (by norm_num) hV)
    calc Forig t = ∫ z, NewtonSample.probeCutIntegrandPhase (TG.x i) (TG.v i)
          R 2 2 t z ∂(phaseDensity (B.f t)) := by simpa [Forig] using hphase
      _ ≤ B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) *
            (32 * unitBallVolumeR3 * (‖TG.x i t‖ + B.C0)) := hbound
      _ ≤ B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) *
            (32 * unitBallVolumeR3 * (C_ap + B.C0)) := by
        have h1 : B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) *
              (32 * unitBallVolumeR3 * (‖TG.x i t‖ + B.C0)) =
            (B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) * (32 * unitBallVolumeR3)) *
              (‖TG.x i t‖ + B.C0) := by ring
        have h2 : (B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) * (32 * unitBallVolumeR3)) *
              (C_ap + B.C0) =
            B.Cf * ((2 * B.C0) ^ 3 * unitBallVolumeR3) *
              (32 * unitBallVolumeR3 * (C_ap + B.C0)) := by ring
        rw [h1, ← h2]
        exact mul_le_mul_of_nonneg_left (by linarith) hpre
      _ = Crad := rfl
  have hmono : (∫ t in Icc a b, Forig t) ≤ ∫ t in Icc a b, Crad :=
    setIntegral_mono_on (μ := volume) (s := Icc a b) (f := Forig)
      (g := fun _ => Crad) hForig_int (integrableOn_const (s := Icc a b) hIccne)
      measurableSet_Icc (fun t ht => hForig_bound t ht)
  calc (∫ ω, pull_probeAVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω) ∂S.P)
      = ∫ t in Icc a b, Forig t := hAVar_eq
    _ ≤ ∫ t in Icc a b, Crad := hmono
    _ = Crad * (b - a) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab]
        ring
    _ ≤ Crad * (2 * probeH N) := by
        exact mul_le_mul_of_nonneg_left hlen hCrad_nonneg
    _ = (2 * Crad) * probeH N := by ring
    _ ≤ C * probeH N := by
        have hle : 2 * Crad ≤ C := by
          dsimp [C]
          linarith
        exact mul_le_mul_of_nonneg_right hle (probeH_pos (by omega)).le

/-- The shell-restricted cut integrand as a function on phase space at a fixed time. -/
noncomputable def pull_probeConcentrationShellCutPhase (X X' : ℝ → R3) (R Q c : ℝ) (ν : ℕ)
    (t : ℝ) (z : PhasePoint) : ℝ :=
  if Q / 2 < probeB R X' (fun _ => z.2) t ∧ probeB R X' (fun _ => z.2) t ≤ Q then
    NewtonSample.probeCutIntegrandPhase X X' R c ν t z else 0

lemma pull_measurable_probeConcentrationShellCutPhase (X X' : ℝ → R3) (R Q c : ℝ) (ν : ℕ)
    (t : ℝ) : Measurable (pull_probeConcentrationShellCutPhase X X' R Q c ν t) := by
  unfold pull_probeConcentrationShellCutPhase
  have hB : Measurable (fun z : PhasePoint => probeB R X' (fun _ => z.2) t) := by
    have hnorm : Measurable (fun z : PhasePoint => ‖X' t - z.2‖) :=
      (measurable_const.sub measurable_snd).norm
    have h1 : Measurable (fun _ : PhasePoint => (1 : ℝ)) := measurable_const
    have hsqrt : Measurable (fun _ : PhasePoint => Real.sqrt R) := measurable_const
    have hmin : Measurable (fun z : PhasePoint =>
        min (1 : ℝ) (max (Real.sqrt R) ‖X' t - z.2‖)) :=
      h1.min (hsqrt.max hnorm)
    simpa [probeB] using hmin
  have hset : MeasurableSet {z : PhasePoint |
      Q / 2 < probeB R X' (fun _ => z.2) t ∧ probeB R X' (fun _ => z.2) t ≤ Q} :=
    (measurableSet_lt measurable_const hB).inter (measurableSet_le hB measurable_const)
  exact Measurable.ite hset
    (NewtonSample.measurable_probeCutIntegrandPhase X X' R c ν t) measurable_const

/-- Reduction of the one-time shell expectation to the phase-space density. -/
lemma pull_integral_probeConcentrationShellCut_eq_phaseDensity
    {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R Q c : ℝ) (ν : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T) :
    (∫ ω, NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂S.P)
      = ∫ z : PhasePoint, pull_probeConcentrationShellCutPhase X X' R Q c ν t z
          ∂(phaseDensity (B.f t)) := by
  let φ : Ω → PhasePoint := fun ω => (S.Y j t ω, S.U j t ω)
  have hmap : Measure.map φ S.P = phaseDensity (B.f t) := S.law_at_time j ht
  have hφ : AEMeasurable φ S.P :=
    ((S.measurable_Y j t).prodMk (S.measurable_U j t)).aemeasurable
  have hmeas : AEStronglyMeasurable
      (pull_probeConcentrationShellCutPhase X X' R Q c ν t) (Measure.map φ S.P) := by
    rw [hmap]
    exact (pull_measurable_probeConcentrationShellCutPhase X X' R Q c ν t).aestronglyMeasurable
  have hfun : (∫ ω, NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂S.P)
      = ∫ ω, pull_probeConcentrationShellCutPhase X X' R Q c ν t (φ ω) ∂S.P := by
    apply integral_congr_ae
    filter_upwards with ω
    simp [NewtonSample.probeShellCutIntegrand, pull_probeConcentrationShellCutPhase,
      NewtonSample.probeCutIntegrand, NewtonSample.probeCutIntegrandPhase,
      φ, probeR, probeD, probeB]
    rfl
  rw [hfun, ← hmap]
  exact (integral_map hφ hmeas).symm

/-- Fubini swap for the shell-restricted cut integrand. -/
lemma pull_integral_probeConcentrationShellCut_swap
    {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R Q c : ℝ) (ν : ℕ) {a b : ℝ}
    (_hab : a ≤ b) (_hsub : Icc a b ⊆ Icc (0 : ℝ) B.T) (hR : 0 < R) (hc : 0 < c)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    (∫ ω, ∫ t in Icc a b,
        NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂volume ∂S.P)
      = ∫ t in Icc a b, (∫ ω,
          NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂S.P) ∂volume := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX
  have hX'e : Measurable X'e := measurable_extendByZero hX'
  have hgmeas : Measurable
      (NewtonSample.probeShellCutIntegrand S Xe X'e j R Q c ν) :=
    NewtonSample.measurable_probeShellCutIntegrand S Xe X'e j R Q c ν hXe hX'e
  have hgbound : ∀ᵐ p ∂(S.P.prod volume),
      p.2 ∈ Icc a b → ‖NewtonSample.probeShellCutIntegrand S Xe X'e j R Q c ν p‖ ≤
        (c / R) ^ ν :=
    Filter.Eventually.of_forall fun p _ =>
      NewtonSample.norm_probeShellCutIntegrand_le S Xe X'e j hR hc ν p
  have : IsFiniteMeasure S.P := ⟨by rw [S.hP.measure_univ]; exact ENNReal.one_lt_top⟩
  have hIccfin : volume (Icc a b) < ⊤ := measure_Icc_lt_top
  have hswap := integral_integral_swap_probe_of_bounded S.P (J' := Icc a b)
    measurableSet_Icc hIccfin (NewtonSample.probeShellCutIntegrand S Xe X'e j R Q c ν)
    ((c / R) ^ ν) hgmeas hgbound
  have hcongr : ∀ t ∈ Icc a b, ∀ ω : Ω,
      NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) =
        NewtonSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) := by
    intro t ht ω
    have hXe_eq : Xe t = X t := extendByZero_eq ht
    have hX'e_eq : X'e t = X' t := extendByZero_eq ht
    have hB_eq : probeB R X'e (fun u => S.U j u ω) t =
        probeB R X' (fun u => S.U j u ω) t := by simp [probeB, hX'e_eq]
    have hR_eq : probeR Xe (fun u => S.Y j u ω) t =
        probeR X (fun u => S.Y j u ω) t := by simp [probeR, hXe_eq]
    have hD_eq : probeD R X'e (fun u => S.U j u ω) t =
        probeD R X' (fun u => S.U j u ω) t := by
      simp only [probeD]
      rw [probeB_congr_point hX'e_eq]
    simp [NewtonSample.probeShellCutIntegrand, NewtonSample.probeCutIntegrand,
      hB_eq, hR_eq, hD_eq]
  have hL : (∫ ω, ∫ t in Icc a b,
        NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂volume ∂S.P)
      = ∫ ω, ∫ t in Icc a b,
        NewtonSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) ∂volume ∂S.P := by
    apply integral_congr_ae
    filter_upwards with ω
    exact setIntegral_congr_fun measurableSet_Icc (fun t ht => hcongr t ht ω)
  have hR' : (∫ t in Icc a b, (∫ ω,
        NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂S.P) ∂volume)
      = ∫ t in Icc a b, (∫ ω,
        NewtonSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) ∂S.P) ∂volume := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    apply integral_congr_ae
    filter_upwards with ω
    exact hcongr t ht ω
  calc (∫ ω, ∫ t in Icc a b,
        NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂volume ∂S.P)
      = ∫ ω, ∫ t in Icc a b,
        NewtonSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) ∂volume ∂S.P := hL
    _ = ∫ t in Icc a b, (∫ ω,
        NewtonSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) ∂S.P) ∂volume := hswap
    _ = ∫ t in Icc a b, (∫ ω,
        NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) ∂S.P) ∂volume := hR'.symm

end NewtonI
