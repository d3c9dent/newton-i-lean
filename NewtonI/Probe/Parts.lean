import NewtonI.Probe.Ordered
 
/-! Newton-I, §3.2. Adapted from CoulombR3.Section1.ProbeConcentration.
The characteristics follow the attractive field. -/
open scoped BigOperators Classical ENNReal
open MeasureTheory ProbabilityTheory Set
open CoulombR3.Section1
namespace NewtonI
universe u
set_option maxHeartbeats 1500000

open CoulombR3.Section1.Prob
/-- Pointwise partition of the cutoff integrand into dyadic `b`-shells. -/
lemma pull_probeShell_sum_eq (B : NewtonBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω)
    (X X' : ℝ → R3) (j : Fin N) (R : ℝ) (ν : ℕ) (ω : Ω) (t : ℝ)
    (hR0 : 0 < R) (hR1 : R ≤ 1) :
    NewtonSample.probeCutIntegrand S X X' j R 2 ν (ω, t) =
      ∑ k ∈ Finset.range (probeShellK R + 1),
        NewtonSample.probeShellCutIntegrand S X X' j R (probeShellQ k) 2 ν (ω, t) := by
  classical
  let b : ℝ := probeB R X' (fun u => S.U j u ω) t
  have hb_ge : Real.sqrt R ≤ b := probeB_ge_sqrt hR1 X' (fun u => S.U j u ω) t
  have hb_le : b ≤ 1 := probeB_le_one R X' (fun u => S.U j u ω) t
  obtain ⟨k0, hk0K, hQlt, hQge⟩ := probeShell_cover hR0 hR1 b ⟨hb_ge, hb_le⟩
  have hk0mem : k0 ∈ Finset.range (probeShellK R + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hk0K)
  have hterm : ∀ l ∈ Finset.range (probeShellK R + 1),
      NewtonSample.probeShellCutIntegrand S X X' j R (probeShellQ l) 2 ν (ω, t) =
        if l = k0 then NewtonSample.probeCutIntegrand S X X' j R 2 ν (ω, t) else 0 := by
    intro l _
    by_cases hlk : l = k0
    · subst hlk
      have hshell : probeShellQ l / 2 < probeB R X' (fun u => S.U j u ω) t ∧
          probeB R X' (fun u => S.U j u ω) t ≤ probeShellQ l := by
        refine ⟨?_, ?_⟩
        · have h := hQlt
          rw [probeShellQ_succ l] at h
          simpa [b] using h
        · simpa [b] using hQge
      rw [NewtonSample.probeShellCutIntegrand, ite_eq_left hshell]
      simp
    · have hne : ¬ (probeShellQ l / 2 < b ∧ b ≤ probeShellQ l) := by
        intro hlsh
        by_cases hlt : l < k0
        · have hstep : l + 1 ≤ k0 := Nat.succ_le_of_lt hlt
          have hQle : probeShellQ k0 ≤ probeShellQ (l + 1) := by
            unfold probeShellQ
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hstep
          have hb_le_half : b ≤ probeShellQ l / 2 := by
            rw [← probeShellQ_succ l]
            exact hQge.trans hQle
          exact (not_lt_of_ge hb_le_half) hlsh.1
        · have hlt' : k0 < l := by omega
          have hstep : k0 + 1 ≤ l := Nat.succ_le_of_lt hlt'
          have hQle : probeShellQ l ≤ probeShellQ (k0 + 1) := by
            unfold probeShellQ
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hstep
          have hb_gt : probeShellQ l < b := lt_of_le_of_lt hQle hQlt
          exact (not_le_of_gt hb_gt) hlsh.2
      have hne' : ¬ (probeShellQ l / 2 < probeB R X' (fun u => S.U j u ω) t ∧
          probeB R X' (fun u => S.U j u ω) t ≤ probeShellQ l) := by
        simpa [b] using hne
      rw [NewtonSample.probeShellCutIntegrand, ite_eq_right hne']
      simp [hlk]
  rw [Finset.sum_congr rfl hterm]
  simp [hk0mem]

set_option maxHeartbeats 1200000 in
/-- Measurability in `ω` of the time-integrated shell cut integrand. -/
lemma pull_measurable_probeShellCutIntegral
    {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R Q c : ℝ) (ν : ℕ) {a b : ℝ}
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun ω : Ω => ∫ t in Icc a b,
      NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t)) := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX
  have hX'e : Measurable X'e := measurable_extendByZero hX'
  have hjoint : Measurable (fun p : Ω × ℝ =>
      NewtonSample.probeShellCutIntegrand S Xe X'e j R Q c ν p) :=
    NewtonSample.measurable_probeShellCutIntegrand S Xe X'e j R Q c ν hXe hX'e
  let F : Ω × ℝ → ℝ := fun p => if a ≤ p.2 ∧ p.2 ≤ b then
      NewtonSample.probeShellCutIntegrand S Xe X'e j R Q c ν p else 0
  have hIcc : MeasurableSet {p : Ω × ℝ | a ≤ p.2 ∧ p.2 ≤ b} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hF : Measurable F := Measurable.ite hIcc hjoint measurable_const
  have hint_meas : Measurable (fun ω : Ω => ∫ t : ℝ, F (ω, t) ∂volume) :=
    measurable_integral_of_joint_measurable F hF
  have hcongr : ∀ t ∈ Icc a b, ∀ ω : Ω,
      NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) =
        NewtonSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) := by
    intro t ht ω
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
  have hfun : (fun ω : Ω => ∫ t in Icc a b,
        NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t)) =
      (fun ω : Ω => ∫ t : ℝ, F (ω, t) ∂volume) := by
    funext ω
    have h1 : (∫ t in Icc a b,
          NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t)) =
        ∫ t in Icc a b,
          NewtonSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) := by
      exact setIntegral_congr_fun measurableSet_Icc (fun t ht => hcongr t ht ω)
    rw [h1, ← integral_indicator measurableSet_Icc]
    congr 1
    funext t
    by_cases ht : a ≤ t ∧ t ≤ b
    · simp [F, ht]
    · simp [F, ht]
  rw [hfun]
  exact hint_meas

set_option maxHeartbeats 1200000 in
/-- Integrability on a bounded interval of the shell cut integrand at a fixed `ω`. -/
lemma pull_integrableOn_probeShellCutIntegrand
    {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R Q c : ℝ) (ν : ℕ) {a b : ℝ}
    (hR : 0 < R) (hc : 0 < c)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) (ω : Ω) :
    IntegrableOn (fun t : ℝ =>
      NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t))
      (Icc a b) volume := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX
  have hX'e : Measurable X'e := measurable_extendByZero hX'
  have hjoint : Measurable
      (NewtonSample.probeShellCutIntegrand S Xe X'e j R Q c ν) :=
    NewtonSample.measurable_probeShellCutIntegrand S Xe X'e j R Q c ν hXe hX'e
  have hv : Measurable (fun t : ℝ => (ω, t)) := measurable_const.prodMk measurable_id
  have hmeas_ext : Measurable (fun t : ℝ =>
      NewtonSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t)) :=
    hjoint.comp hv
  have hint_ext : IntegrableOn (fun t : ℝ =>
      NewtonSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t))
      (Icc a b) volume := by
    refine Integrable.of_bound hmeas_ext.aestronglyMeasurable ((c / R) ^ ν) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact NewtonSample.norm_probeShellCutIntegrand_le S Xe X'e j hR hc ν (ω, t)
  have hcongr : ∀ t ∈ Icc a b,
      NewtonSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) =
        NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) := by
    intro t ht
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
  exact hint_ext.congr_fun (fun t ht => hcongr t ht) measurableSet_Icc

set_option maxHeartbeats 1200000 in
/-- The time-integrated shell cut integrand is bounded by its sup norm times the interval length. -/
lemma pull_norm_probeShellCutIntegral_le
    {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R Q c : ℝ) (ν : ℕ) {a b : ℝ}
    (hR : 0 < R) (hc : 0 < c) (hab : a ≤ b)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) (ω : Ω) :
    ‖∫ t in Icc a b,
        NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t)‖ ≤
      (b - a) * (c / R) ^ ν := by
  classical
  let Xe : ℝ → R3 := extendByZero X a b
  let X'e : ℝ → R3 := extendByZero X' a b
  have hXe : Measurable Xe := measurable_extendByZero hX
  have hX'e : Measurable X'e := measurable_extendByZero hX'
  have hjoint : Measurable
      (NewtonSample.probeShellCutIntegrand S Xe X'e j R Q c ν) :=
    NewtonSample.measurable_probeShellCutIntegrand S Xe X'e j R Q c ν hXe hX'e
  have hv : Measurable (fun t : ℝ => (ω, t)) := measurable_const.prodMk measurable_id
  have hmeas_ext : Measurable (fun t : ℝ =>
      NewtonSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t)) :=
    hjoint.comp hv
  have hIccfin : volume (Icc a b) < ⊤ := measure_Icc_lt_top
  have hint_ext : IntegrableOn (fun t : ℝ =>
      NewtonSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t))
      (Icc a b) volume := by
    refine Integrable.of_bound hmeas_ext.aestronglyMeasurable ((c / R) ^ ν) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact NewtonSample.norm_probeShellCutIntegrand_le S Xe X'e j hR hc ν (ω, t)
  have hcongr : ∀ t ∈ Icc a b,
      NewtonSample.probeShellCutIntegrand S Xe X'e j R Q c ν (ω, t) =
        NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t) := by
    intro t ht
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
  have hint_orig : IntegrableOn (fun t : ℝ =>
      NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t))
      (Icc a b) volume :=
    hint_ext.congr_fun (fun t ht => hcongr t ht) measurableSet_Icc
  have hint_norm : IntegrableOn (fun t : ℝ =>
      ‖NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t)‖)
      (Icc a b) volume := hint_orig.norm
  have hint_const : IntegrableOn (fun _ : ℝ => (c / R) ^ ν) (Icc a b) volume :=
    integrableOn_const (s := Icc a b) hIccfin.ne
  have hmono := integral_mono hint_norm hint_const
    (fun t => NewtonSample.norm_probeShellCutIntegrand_le S X X' j hR hc ν (ω, t))
  calc ‖∫ t in Icc a b,
          NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t)‖
      = ‖∫ t, NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t)
            ∂(volume.restrict (Icc a b))‖ := rfl
    _ ≤ ∫ t, ‖NewtonSample.probeShellCutIntegrand S X X' j R Q c ν (ω, t)‖
          ∂(volume.restrict (Icc a b)) := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (c / R) ^ ν ∂(volume.restrict (Icc a b)) := hmono
    _ = (b - a) * (c / R) ^ ν := by
        rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
          Real.volume_real_Icc_of_le hab]

end NewtonI
