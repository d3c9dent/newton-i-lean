import NewtonI.Extended
/-! Newton-I §3.4, tests and iterated path integrals for the attractive flow.
Adapted from CoulombR3.Section2.Kernels with the same W and B tests. -/
open scoped BigOperators ENNReal MeasureTheory
open MeasureTheory ProbabilityTheory Set CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI
private lemma unitBallVolumeR3_pos : 0 < unitBallVolumeR3 :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : R3) zero_lt_one).ne'
    measure_ball_lt_top.ne

private lemma volume_closedBall_R3 (x : R3) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (unitBallVolumeR3 * r ^ 3) := by
  rw [← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  have h := volume_real_closedBall_R3 x hr
  rw [measureReal_def] at h
  rw [h, mul_comm]

private lemma sFinite_phaseDensity (g : PhasePoint → ℝ) : SFinite (phaseDensity g) := by
  unfold phaseDensity; infer_instance
namespace NewtonExtended

variable (B : NewtonExtended)

/-- Mass bound for the integrand `H_t` of `\cW_{p,q}(X, Y)` at time `t ∈ [-Tbar, T]`:
`E_Y[H_t] ≤ B.Cf * unitBallVolumeR3² * C3⁶ * q²`. -/
lemma WIntegrand_mass_le {t : ℝ} (ht : t ∈ Icc (-B.Tbar) B.T)
    {C3 p q : ℝ} (hC3 : 0 < C3) (hp : 0 < p) (hq : 0 < q)
    (Xpos Xvel : ℝ → R3) :
    ∫⁻ z : PhasePoint,
        WIntegrand C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) t
          ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) := by
  let h : PhasePoint → ℝ≥0∞ := fun w =>
    if ‖Xpos t - w.1‖ ≤ C3 * p ∧ ‖Xvel t - w.2‖ ≤ C3 * q then
      ENNReal.ofReal ((p ^ 3 * q)⁻¹)
    else 0
  have hh_meas : Measurable h := by
    have hset : MeasurableSet {w : PhasePoint | ‖Xpos t - w.1‖ ≤ C3 * p ∧ ‖Xvel t - w.2‖ ≤ C3 * q} :=
      (measurableSet_le (measurable_const.sub measurable_fst).norm measurable_const).inter
        (measurableSet_le (measurable_const.sub measurable_snd).norm measurable_const)
    exact measurable_const.ite hset measurable_const
  change ∫⁻ z : PhasePoint, h (B.Ψ 0 t z) ∂(phaseDensity (B.f 0)) ≤ _
  rw [← lintegral_map hh_meas (B.hΨ_meas 0 t), B.hΨ_transport t ht]
  unfold phaseDensity
  rw [lintegral_withDensity_eq_lintegral_mul _ (B.hfExt_meas t).ennreal_ofReal hh_meas]
  have hCf_le : ∫⁻ w : PhasePoint, ENNReal.ofReal (B.fExt t w) * h w ≤
      ENNReal.ofReal B.Cf * ∫⁻ w : PhasePoint, h w := by
    rw [← lintegral_const_mul _ hh_meas]
    exact lintegral_mono fun w => by gcongr; exact B.hfExt_bound t ht w
  refine hCf_le.trans ?_
  have hprod : ∫⁻ w : PhasePoint, h w =
      ENNReal.ofReal ((p ^ 3 * q)⁻¹) *
        (volume (Metric.closedBall (Xpos t) (C3 * p)) *
          volume (Metric.closedBall (Xvel t) (C3 * q))) := by
    let S : Set PhasePoint :=
      Metric.closedBall (Xpos t) (C3 * p) ×ˢ Metric.closedBall (Xvel t) (C3 * q)
    have hS_meas : MeasurableSet S := measurableSet_closedBall.prod measurableSet_closedBall
    have heq : h = S.indicator (fun _ => ENNReal.ofReal ((p ^ 3 * q)⁻¹)) := by
      ext w
      by_cases hw : w ∈ S
      · have h1 : ‖Xpos t - w.1‖ ≤ C3 * p := by
          rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hw.1
        have h2 : ‖Xvel t - w.2‖ ≤ C3 * q := by
          rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hw.2
        simp [h, Set.indicator_of_mem hw, h1, h2]
      · have hnot : ¬ (‖Xpos t - w.1‖ ≤ C3 * p ∧ ‖Xvel t - w.2‖ ≤ C3 * q) := by
          intro ⟨h1, h2⟩
          apply hw
          exact ⟨by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h1,
                 by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h2⟩
        simp [h, Set.indicator_of_notMem hw, hnot]
    rw [heq, lintegral_indicator hS_meas, setLIntegral_const,
      Measure.volume_eq_prod, Measure.prod_prod]
  rw [hprod, volume_closedBall_R3 (Xpos t) (by positivity), volume_closedBall_R3 (Xvel t) (by positivity)]
  rw [← ENNReal.ofReal_mul (by have := unitBallVolumeR3_pos; positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul B.hCf.le]
  apply le_of_eq; congr 1
  field_simp [ne_of_gt hp, ne_of_gt hq]

/-- Two-time density bound for `H_t` against any measurable `h : R3 → ℝ≥0∞` evaluated at `Y(t')`. -/
lemma WIntegrand_two_time_le {t t' : ℝ}
    (ht : t ∈ Icc (-B.Tbar) B.T) (ht' : t' ∈ Icc (-B.Tbar) B.T) (hne : t ≠ t')
    {C3 p q : ℝ} (hC3 : 0 < C3) (hp : 0 < p) (hq : 0 < q)
    (Xpos Xvel : ℝ → R3) {h : R3 → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z : PhasePoint,
        WIntegrand C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) t *
          h (B.Ψ 0 t' z).1 ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 / (q * |t - t'| ^ 3)) *
        ∫⁻ y : R3, h y := by
  let g : R3 × R3 → ℝ≥0∞ := fun xy =>
    (if ‖Xpos t - xy.1‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) * h xy.2
  have hg_meas : Measurable g := by
    have h1 : Measurable (fun xy : R3 × R3 =>
        if ‖Xpos t - xy.1‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) :=
      measurable_const.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
    exact h1.mul (hh.comp measurable_snd)
  have hle : ∫⁻ z : PhasePoint,
      WIntegrand C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) t *
        h (B.Ψ 0 t' z).1 ∂(phaseDensity (B.f 0)) ≤
      ∫⁻ z : PhasePoint, g ((B.Ψ 0 t z).1, (B.Ψ 0 t' z).1) ∂(phaseDensity (B.f 0)) := by
    refine lintegral_mono fun z => ?_
    dsimp only [g, WIntegrand]
    gcongr
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 h1.1)
    · exact zero_le
    · exact le_rfl
  refine hle.trans ((B.two_time_lintegral_le ht ht' hne hg_meas).trans ?_)
  have hint_g : ∫⁻ x : R3, ∫⁻ y : R3, g (x, y) =
      ENNReal.ofReal (unitBallVolumeR3 * C3 ^ 3 / q) * ∫⁻ y : R3, h y := by
    have h1 : ∀ x : R3, ∫⁻ y : R3, g (x, y) =
        (if ‖Xpos t - x‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) * ∫⁻ y : R3, h y :=
      fun x => by
        dsimp only [g]
        exact lintegral_const_mul' (if ‖Xpos t - x‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) h
          (by split_ifs <;> simp)
    simp_rw [h1]
    have hball : ∀ x : R3,
        (if ‖Xpos t - x‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) * (∫⁻ y : R3, h y) =
        (Metric.closedBall (Xpos t) (C3 * p)).indicator
          (fun _ => ENNReal.ofReal ((p ^ 3 * q)⁻¹) * ∫⁻ y : R3, h y) x := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (Xpos t) (C3 * p)
      · have : ‖Xpos t - x‖ ≤ C3 * p := by
          rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hx
        simp [Set.indicator_of_mem hx, this]
      · have : ¬ ‖Xpos t - x‖ ≤ C3 * p := by
          intro h1; apply hx; rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h1
        simp [Set.indicator_of_notMem hx, this]
    simp_rw [hball]
    rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const,
      volume_closedBall_R3 (Xpos t) (by positivity), mul_right_comm,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp [ne_of_gt hp, ne_of_gt hq]
  rw [hint_g, ← mul_assoc, ← ENNReal.ofReal_mul (by have := B.hCf; positivity)]
  apply le_of_eq; congr 2
  have hd_pos : 0 < |t - t'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  field_simp [ne_of_gt hq, ne_of_gt hd_pos]

/-- Characteristics starting in `support (B.f 0)` are `(B.C0 + B.Emax)`-Lipschitz on `[-Tbar, T]`. -/
lemma flow_pos_lipschitz_on_support {z : PhasePoint} (hz : B.f 0 z ≠ 0)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc (-B.Tbar) B.T) (hs₂ : s₂ ∈ Icc (-B.Tbar) B.T) :
    ‖(B.Ψ 0 s₁ z).1 - (B.Ψ 0 s₂ z).1‖ ≤ (B.C0 + B.Emax) * |s₁ - s₂| := by
  have hz_supp := B.hf_support 0 ⟨le_rfl, B.hT.le⟩ z hz
  have hv0 : ‖z.2‖ ≤ B.C0 := by linarith [norm_nonneg z.1]
  have h0_mem : (0 : ℝ) ∈ Icc (-B.Tbar) B.T := ⟨by linarith [B.hTbar], B.hT.le⟩
  have hvel_bound : ∀ u ∈ Icc (-B.Tbar) B.T, ‖(B.Ψ 0 u z).2‖ ≤ B.C0 + B.Emax := by
    intro u hu
    have hode : (B.Ψ 0 u z).2 - z.2 = ∫ r in (0 : ℝ)..u, B.EExt r (B.Ψ 0 r z).1 := by
      simpa only [EExt] using B.hΨ_ode_vel 0 h0_mem u hu z
    have hE_le : ∀ r ∈ uIoc (0 : ℝ) u, ‖B.EExt r (B.Ψ 0 r z).1‖ ≤ B.Emax := by
      intro r hr
      have hr_mem : r ∈ Icc (-B.Tbar) B.T := uIcc_subset_Icc h0_mem hu (uIoc_subset_uIcc hr)
      unfold EExt
      split_ifs with hneg
      · rw [norm_zero]; exact B.hEmax
      · exact B.hE_bound r ⟨le_of_not_gt hneg, hr_mem.2⟩ _
    have hint_le : ‖(B.Ψ 0 u z).2 - z.2‖ ≤ B.Emax * |u - 0| := by
      rw [hode]
      exact intervalIntegral.norm_integral_le_of_norm_le_const hE_le
    have habs_le : |u - 0| ≤ 1 := by
      rw [sub_zero, abs_le]
      exact ⟨by linarith [hu.1, B.hTbar_le, B.hT_le_one], hu.2.trans B.hT_le_one⟩
    have htri : ‖(B.Ψ 0 u z).2‖ ≤ ‖z.2‖ + ‖(B.Ψ 0 u z).2 - z.2‖ := by
      have h := norm_add_le z.2 ((B.Ψ 0 u z).2 - z.2)
      have heq : z.2 + ((B.Ψ 0 u z).2 - z.2) = (B.Ψ 0 u z).2 := by abel
      rwa [heq] at h
    nlinarith [B.hEmax]
  have hsub1 : (B.Ψ 0 s₁ z).1 - z.1 = ∫ u in (0 : ℝ)..s₁, (B.Ψ 0 u z).2 :=
    B.hΨ_ode_pos 0 h0_mem s₁ hs₁ z
  have hsub2 : (B.Ψ 0 s₂ z).1 - z.1 = ∫ u in (0 : ℝ)..s₂, (B.Ψ 0 u z).2 :=
    B.hΨ_ode_pos 0 h0_mem s₂ hs₂ z
  have hint1 : IntervalIntegrable (fun u => (B.Ψ 0 u z).2) volume 0 s₁ :=
    ((B.hΨ_cont_vel 0 h0_mem z).mono (uIcc_subset_Icc h0_mem hs₁)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun u => (B.Ψ 0 u z).2) volume 0 s₂ :=
    ((B.hΨ_cont_vel 0 h0_mem z).mono (uIcc_subset_Icc h0_mem hs₂)).intervalIntegrable
  have hdiff : (B.Ψ 0 s₁ z).1 - (B.Ψ 0 s₂ z).1 = ∫ u in s₂..s₁, (B.Ψ 0 u z).2 := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals hint2
      (((B.hΨ_cont_vel 0 h0_mem z).mono (uIcc_subset_Icc hs₂ hs₁)).intervalIntegrable)
    have h2 : (B.Ψ 0 s₁ z).1 - (B.Ψ 0 s₂ z).1 =
        ((B.Ψ 0 s₁ z).1 - z.1) - ((B.Ψ 0 s₂ z).1 - z.1) := by abel
    rw [h2, hsub1, hsub2, ← h1]
    abel
  rw [hdiff]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun u hu =>
    hvel_bound u (uIcc_subset_Icc hs₂ hs₁ (uIoc_subset_uIcc hu))

/-- **Lemma `l:two` (`eq:Wone`)**: `E_Y[W_{p,q}(X, Y)] ≤ C * q² * volume J`. -/
theorem lemma_2_2_Wone {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 p q : ℝ} (hC3 : 0 < C3) (hp : 0 < p) (hq : 0 < q)
    {Xpos Xvel : ℝ → R3} (hXpos : Measurable Xpos) (hXvel : Measurable Xvel) :
    ∫⁻ z : PhasePoint,
        WTest J C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2)
          ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) * volume J := by
  have hmeas_joint : Measurable (fun p' : PhasePoint × ℝ =>
      WIntegrand C3 p q Xpos Xvel (fun s => (B.Ψ 0 s p'.1).1) (fun s => (B.Ψ 0 s p'.1).2) p'.2) := by
    have hpos_m : Measurable (fun p' : PhasePoint × ℝ => (B.Ψ 0 p'.2 p'.1).1) :=
      measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hvel_m : Measurable (fun p' : PhasePoint × ℝ => (B.Ψ 0 p'.2 p'.1).2) :=
      measurable_snd.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hset : MeasurableSet {p' : PhasePoint × ℝ |
        ‖Xpos p'.2 - (B.Ψ 0 p'.2 p'.1).1‖ ≤ C3 * p ∧ ‖Xvel p'.2 - (B.Ψ 0 p'.2 p'.1).2‖ ≤ C3 * q} :=
      (measurableSet_le ((hXpos.comp measurable_snd).sub hpos_m).norm measurable_const).inter
        (measurableSet_le ((hXvel.comp measurable_snd).sub hvel_m).norm measurable_const)
    exact measurable_const.ite hset measurable_const
  have : SFinite (phaseDensity (B.f 0)) := sFinite_phaseDensity (B.f 0)
  unfold WTest
  rw [lintegral_lintegral_swap hmeas_joint.aemeasurable]
  calc ∫⁻ t in J, ∫⁻ z : PhasePoint,
        WIntegrand C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) t
          ∂(phaseDensity (B.f 0))
      ≤ ∫⁻ _ in J, ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) :=
        setLIntegral_mono' hJ_meas fun t ht =>
          B.WIntegrand_mass_le (hJ_sub ht) hC3 hp hq Xpos Xvel
    _ = ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) * volume J := by simp

/-- Constant for Lemma `l:two` (`eq:WB2`). -/
noncomputable def C_WB2 (C3 : ℝ) : ℝ :=
  36 * max (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)
    (17 * B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 3)

lemma C_WB2_nonneg {C3 : ℝ} (hC3 : 0 < C3) : 0 ≤ B.C_WB2 C3 := by
  unfold C_WB2
  have h1 : 0 ≤ B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 := by
    have := B.hCf; have := unitBallVolumeR3_pos; positivity
  exact mul_nonneg (by norm_num) (le_trans h1 (le_max_left _ _))

/-- **Lemma `l:two` (`eq:WB2`)**: `E_Y[W_{p,q}(X, Y) * B_λ(Y, Z)²] ≤ (C_WB2 / b²) * volume J`. -/
theorem lemma_2_2_WB2 {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 b lam p q : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (hlam : 0 < lam) (hp : 0 < p) (hq : 0 < q)
    {Xpos Xvel Zpos : ℝ → R3} (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) :
    ∫⁻ z : PhasePoint,
        WTest J C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) *
          (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2 ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.C_WB2 C3 / b ^ 2) * volume J := by
  let μ0 : Measure PhasePoint := phaseDensity (B.f 0)
  have : SFinite μ0 := sFinite_phaseDensity (B.f 0)
  let H : ℝ → PhasePoint → ℝ≥0∞ := fun t z =>
    WIntegrand C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) t
  let G : ℝ → PhasePoint → ℝ≥0∞ := fun t' z =>
    BIntegrand lam (fun s => (B.Ψ 0 s z).1) Zpos t'
  have hH_joint : Measurable (fun p' : PhasePoint × ℝ => H p'.2 p'.1) := by
    have hpos_m : Measurable (fun p' : PhasePoint × ℝ => (B.Ψ 0 p'.2 p'.1).1) :=
      measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hvel_m : Measurable (fun p' : PhasePoint × ℝ => (B.Ψ 0 p'.2 p'.1).2) :=
      measurable_snd.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hset : MeasurableSet {p' : PhasePoint × ℝ |
        ‖Xpos p'.2 - (B.Ψ 0 p'.2 p'.1).1‖ ≤ C3 * p ∧ ‖Xvel p'.2 - (B.Ψ 0 p'.2 p'.1).2‖ ≤ C3 * q} :=
      (measurableSet_le ((hXpos.comp measurable_snd).sub hpos_m).norm measurable_const).inter
        (measurableSet_le ((hXvel.comp measurable_snd).sub hvel_m).norm measurable_const)
    exact measurable_const.ite hset measurable_const
  have hG_joint : Measurable (fun p' : PhasePoint × ℝ => G p'.2 p'.1) := by
    have hpos_m : Measurable (fun p' : PhasePoint × ℝ => (B.Ψ 0 p'.2 p'.1).1) :=
      measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    exact ENNReal.measurable_ofReal.comp
      ((((measurable_const.add (hpos_m.sub (hZpos.comp measurable_snd)).norm).pow_const 2)).inv)
  have hB_meas : Measurable (fun z : PhasePoint => (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2) := by
    have h1 : Measurable (fun z : PhasePoint => ∫⁻ t' in J, G t' z) :=
      hG_joint.lintegral_prod_right'
    exact (measurable_const.mul h1).pow_const 2
  -- Swap `∫⁻ z` and `∫⁻ t in J`.
  have hstep1 :
      ∫⁻ z : PhasePoint,
          WTest J C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) *
            (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2 ∂μ0 =
        ∫⁻ t in J, ∫⁻ z : PhasePoint,
          H t z * (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2 ∂μ0 := by
    have hrew : ∀ z : PhasePoint,
        WTest J C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) *
          (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2 =
        ∫⁻ t in J, H t z * (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2 := fun z => by
      have hHz : Measurable (fun t => H t z) :=
        Measurable.of_uncurry_left (f := fun z t => H t z) hH_joint
      dsimp only [WTest, H]
      exact (lintegral_mul_const _ hHz).symm
    simp_rw [hrew]
    have hprod_m : Measurable (fun p' : PhasePoint × ℝ =>
        H p'.2 p'.1 * (BTest J b lam (fun s => (B.Ψ 0 s p'.1).1) Zpos) ^ 2) :=
      hH_joint.mul (hB_meas.comp measurable_fst)
    exact lintegral_lintegral_swap (f := fun z t => H t z * (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2)
      hprod_m.aemeasurable
  rw [hstep1]
  -- Bound the inner integral for each `t ∈ J`.
  let M : ℝ := max (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)
    (17 * B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 3)
  have hM_pos : 0 < M := lt_of_lt_of_le (by have := B.hCf; have := unitBallVolumeR3_pos; positivity)
    (le_max_left _ _)
  have hinner : ∀ t ∈ J,
      ∫⁻ z : PhasePoint, H t z * (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2 ∂μ0 ≤
        ENNReal.ofReal (B.C_WB2 C3 / b ^ 2) := by
    intro t htJ
    have ht : t ∈ Icc (-B.Tbar) B.T := hJ_sub htJ
    -- Rewrite `∫⁻ z, H t z * (BTest)^2 ∂μ0` via `μt = μ0.withDensity (H t)` and expand the square.
    let μt : Measure PhasePoint := μ0.withDensity (H t)
    have : SFinite μt := by unfold μt; infer_instance
    have hHt_meas : Measurable (H t) :=
      Measurable.of_uncurry_right (f := fun z t => H t z) hH_joint
    have hG_z : ∀ t', Measurable (G t') := fun t' =>
      Measurable.of_uncurry_right (f := fun z t' => G t' z) hG_joint
    have hG_t : ∀ z, Measurable (fun t' => G t' z) := fun z =>
      Measurable.of_uncurry_left (f := fun z t' => G t' z) hG_joint
    have hsq_exp :
        ∫⁻ z : PhasePoint, H t z * (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2 ∂μ0 =
          ENNReal.ofReal (lam / b) ^ 2 *
            ∫⁻ t₁ in J, ∫⁻ t₂ in J, ∫⁻ z : PhasePoint, G t₁ z * G t₂ z ∂μt := by
      have h1 : ∀ z : PhasePoint,
          (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2 =
            ENNReal.ofReal (lam / b) ^ 2 *
              ∫⁻ t₁ in J, ∫⁻ t₂ in J, G t₁ z * G t₂ z := fun z => by
        unfold BTest
        rw [mul_pow]
        congr 1
        rw [sq]
        dsimp only [G]
        rw [← lintegral_mul_const _ (hG_t z)]
        congr 1; ext t₁
        rw [lintegral_const_mul _ (hG_t z)]
      have hG2_z : Measurable (fun z : PhasePoint => ∫⁻ t₁ in J, ∫⁻ t₂ in J, G t₁ z * G t₂ z) := by
        have h1' : Measurable (fun z => ∫⁻ t' in J, G t' z) := hG_joint.lintegral_prod_right'
        have heq : (fun z => ∫⁻ t₁ in J, ∫⁻ t₂ in J, G t₁ z * G t₂ z) =
            (fun z => (∫⁻ t' in J, G t' z) * (∫⁻ t' in J, G t' z)) := by
          ext z
          rw [← lintegral_mul_const _ (hG_t z)]
          congr 1; ext t₁; rw [lintegral_const_mul _ (hG_t z)]
        rw [heq]; exact h1'.mul h1'
      simp_rw [h1, ← mul_assoc, mul_comm (H t _) (ENNReal.ofReal (lam / b) ^ 2), mul_assoc]
      rw [lintegral_const_mul' (ENNReal.ofReal (lam / b) ^ 2) _ (by simp)]
      congr 1
      have hwd := lintegral_withDensity_eq_lintegral_mul μ0 hHt_meas hG2_z
      simp only [Pi.mul_apply] at hwd
      rw [← hwd]
      -- Swap `∫⁻ z ∂μt` with `∫⁻ t₁ in J` and `∫⁻ t₂ in J`.
      have hG2_joint : Measurable (fun p' : PhasePoint × ℝ => ∫⁻ t₂ in J, G p'.2 p'.1 * G t₂ p'.1) := by
        have : (fun p' : PhasePoint × ℝ => ∫⁻ t₂ in J, G p'.2 p'.1 * G t₂ p'.1) =
            (fun p' : PhasePoint × ℝ => G p'.2 p'.1 * ∫⁻ t₂ in J, G t₂ p'.1) := by
          ext ⟨z, t₁⟩
          exact lintegral_const_mul _ (hG_t z)
        rw [this]
        exact hG_joint.mul (hG_joint.lintegral_prod_right'.comp measurable_fst)
      rw [lintegral_lintegral_swap (f := fun z t₁ => ∫⁻ t₂ in J, G t₁ z * G t₂ z) hG2_joint.aemeasurable]
      congr 1; ext t₁
      have hG12_m : Measurable (fun p' : PhasePoint × ℝ => G t₁ p'.1 * G p'.2 p'.1) :=
        ((hG_z t₁).comp measurable_fst).mul hG_joint
      exact lintegral_lintegral_swap (f := fun z t₂ => G t₁ z * G t₂ z) hG12_m.aemeasurable
    rw [hsq_exp]
    -- Apply Cauchy-Schwarz in `z` with respect to `μt`.
    let Φ : ℝ → ℝ≥0∞ := fun t' => (∫⁻ z : PhasePoint, (G t' z) ^ 2 ∂μt) ^ (1 / 2 : ℝ)
    have hCS : ∀ t₁ t₂ : ℝ,
        ∫⁻ z : PhasePoint, G t₁ z * G t₂ z ∂μt ≤ Φ t₁ * Φ t₂ := by
      intro t₁ t₂
      have hpq : Real.HolderConjugate (2 : ℝ) 2 := by
        constructor <;> norm_num
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μt hpq
        (hG_z t₁).aemeasurable (hG_z t₂).aemeasurable
      simpa [Φ, ENNReal.rpow_two] using h
    have hfactor :
        ∫⁻ t₁ in J, ∫⁻ t₂ in J, ∫⁻ z : PhasePoint, G t₁ z * G t₂ z ∂μt ≤
          (∫⁻ t' in J, Φ t') ^ 2 := by
      calc ∫⁻ t₁ in J, ∫⁻ t₂ in J, ∫⁻ z : PhasePoint, G t₁ z * G t₂ z ∂μt
          ≤ ∫⁻ t₁ in J, ∫⁻ t₂ in J, Φ t₁ * Φ t₂ :=
            lintegral_mono fun t₁ => lintegral_mono fun t₂ => hCS t₁ t₂
        _ = ∫⁻ t₁ in J, Φ t₁ * ∫⁻ t₂ in J, Φ t₂ := by
            congr 1; ext t₁; rw [lintegral_const_mul'' _ (by
              have hsq_m : Measurable (fun p' : PhasePoint × ℝ => (G p'.2 p'.1) ^ 2) :=
                hG_joint.pow_const 2
              exact (hsq_m.lintegral_prod_left'.pow_const _).aemeasurable)]
        _ = (∫⁻ t' in J, Φ t') ^ 2 := by
            rw [sq, lintegral_mul_const'' _ (by
              have hsq_m : Measurable (fun p' : PhasePoint × ℝ => (G p'.2 p'.1) ^ 2) :=
                hG_joint.pow_const 2
              exact (hsq_m.lintegral_prod_left'.pow_const _).aemeasurable)]
    -- Bound `Φ t'` for `t' ∈ J` with `t' ≠ t` by `√M * min(q / lam², (√(q*lam) * |t-t'| * √|t-t'|)⁻¹)`.
    have hΦ_le : ∀ t' ∈ J, t' ≠ t →
        Φ t' ≤ ENNReal.ofReal (Real.sqrt M) *
          ENNReal.ofReal (min (q / lam ^ 2)
            ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) := by
      intro t' ht'J hne
      have ht' : t' ∈ Icc (-B.Tbar) B.T := hJ_sub ht'J
      have hG2_eq : ∀ z : PhasePoint, (G t' z) ^ 2 =
          ENNReal.ofReal (((lam + ‖(B.Ψ 0 t' z).1 - Zpos t'‖) ^ 4)⁻¹) := fun z => by
        dsimp only [G, BIntegrand]
        rw [sq, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [← mul_inv, ← pow_add]
      have hint_eq : ∫⁻ z : PhasePoint, (G t' z) ^ 2 ∂μt =
          ∫⁻ z : PhasePoint, H t z * ENNReal.ofReal (((lam + ‖(B.Ψ 0 t' z).1 - Zpos t'‖) ^ 4)⁻¹) ∂μ0 := by
        simp_rw [hG2_eq]
        exact lintegral_withDensity_eq_lintegral_mul _ hHt_meas (by
          have hpos_m : Measurable (fun z : PhasePoint => (B.Ψ 0 t' z).1) :=
            measurable_fst.comp (B.hΨ_meas 0 t')
          exact ENNReal.measurable_ofReal.comp
            (((measurable_const.add (hpos_m.sub measurable_const).norm).pow_const 4).inv))
      -- Bound 1 (mass bound): `≤ M * q² / lam⁴`.
      have hb1 : ∫⁻ z : PhasePoint, (G t' z) ^ 2 ∂μt ≤ ENNReal.ofReal (M * (q / lam ^ 2) ^ 2) := by
        rw [hint_eq]
        calc ∫⁻ z : PhasePoint,
              H t z * ENNReal.ofReal (((lam + ‖(B.Ψ 0 t' z).1 - Zpos t'‖) ^ 4)⁻¹) ∂μ0
            ≤ ∫⁻ z : PhasePoint, H t z * ENNReal.ofReal ((lam ^ 4)⁻¹) ∂μ0 := by
              refine lintegral_mono fun z => ?_
              gcongr
              exact le_add_of_nonneg_right (norm_nonneg _)
          _ = (∫⁻ z : PhasePoint, H t z ∂μ0) * ENNReal.ofReal ((lam ^ 4)⁻¹) :=
              lintegral_mul_const _ hHt_meas
          _ ≤ ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) *
                ENNReal.ofReal ((lam ^ 4)⁻¹) := by
              gcongr; exact B.WIntegrand_mass_le ht hC3 hp hq Xpos Xvel
          _ ≤ ENNReal.ofReal (M * (q / lam ^ 2) ^ 2) := by
              rw [← ENNReal.ofReal_mul (by have := B.hCf; have := unitBallVolumeR3_pos; positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hM1 : B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 ≤ M := le_max_left _ _
              have : B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2 * (lam ^ 4)⁻¹ =
                  (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6) * (q / lam ^ 2) ^ 2 := by
                field_simp [ne_of_gt hlam]
              rw [this]
              exact mul_le_mul_of_nonneg_right hM1 (by positivity)
      -- Bound 2 (two-time density + 3D integral): `≤ M / (q * lam * |t - t'|³)`.
      have hb2 : ∫⁻ z : PhasePoint, (G t' z) ^ 2 ∂μt ≤
          ENNReal.ofReal (M * ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹) ^ 2) := by
        rw [hint_eq]
        have hh_m : Measurable (fun y : R3 => ENNReal.ofReal (((lam + ‖y - Zpos t'‖) ^ 4)⁻¹)) :=
          ENNReal.measurable_ofReal.comp
            (((measurable_const.add (measurable_id.sub measurable_const).norm).pow_const 4).inv)
        calc ∫⁻ z : PhasePoint,
              H t z * ENNReal.ofReal (((lam + ‖(B.Ψ 0 t' z).1 - Zpos t'‖) ^ 4)⁻¹) ∂μ0
            ≤ ENNReal.ofReal (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 /
                (q * |t - t'| ^ 3)) *
                ∫⁻ y : R3, ENNReal.ofReal (((lam + ‖y - Zpos t'‖) ^ 4)⁻¹) :=
              B.WIntegrand_two_time_le ht ht' hne.symm hC3 hp hq Xpos Xvel hh_m
          _ ≤ ENNReal.ofReal (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 /
                (q * |t - t'| ^ 3)) * ENNReal.ofReal (17 * unitBallVolumeR3 / lam) := by
              gcongr; exact lintegral_inv_add_norm_pow_four_le hlam (Zpos t')
          _ ≤ ENNReal.ofReal (M * ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹) ^ 2) := by
              rw [← ENNReal.ofReal_mul (by have := B.hCf; have := unitBallVolumeR3_pos; positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hd_pos : 0 < |t - t'| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
              have hM2 : 17 * B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 3 ≤ M :=
                le_max_right _ _
              have hsq_id : ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹) ^ 2 =
                  (q * lam * |t - t'| ^ 3)⁻¹ := by
                rw [inv_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hd_pos.le]
                congr 1
              rw [hsq_id]
              have hrew : B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 /
                    (q * |t - t'| ^ 3) * (17 * unitBallVolumeR3 / lam) =
                  (17 * B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 3) *
                    (q * lam * |t - t'| ^ 3)⁻¹ := by
                field_simp [ne_of_gt hq, ne_of_gt hlam, ne_of_gt hd_pos]
              rw [hrew]
              exact mul_le_mul_of_nonneg_right hM2 (by positivity)
      -- Take square root of `min hb1 hb2`.
      have hmin : ∫⁻ z : PhasePoint, (G t' z) ^ 2 ∂μt ≤
          ENNReal.ofReal (M * (min (q / lam ^ 2)
            ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) ^ 2) := by
        by_cases hcmp : q / lam ^ 2 ≤ (Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹
        · rw [min_eq_left hcmp]; exact hb1
        · rw [min_eq_right (le_of_not_ge hcmp)]; exact hb2
      have hmin_nn : 0 ≤ min (q / lam ^ 2)
          ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹) := by
        refine le_min (by positivity) (by positivity)
      calc Φ t'
          ≤ (ENNReal.ofReal (M * (min (q / lam ^ 2)
              ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) ^ 2)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hmin (by norm_num)
        _ = ENNReal.ofReal ((M * (min (q / lam ^ 2)
              ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) ^ 2) ^ (1 / 2 : ℝ)) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        _ = ENNReal.ofReal (Real.sqrt M * min (q / lam ^ 2)
              ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) := by
            congr 1
            rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hM_pos.le, Real.sqrt_sq hmin_nn]
        _ = ENNReal.ofReal (Real.sqrt M) * ENNReal.ofReal (min (q / lam ^ 2)
              ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) :=
            ENNReal.ofReal_mul (Real.sqrt_nonneg M)
    -- Integrate `Φ` over `J` (ignoring `{t}` of measure zero).
    have hIntΦ : ∫⁻ t' in J, Φ t' ≤ ENNReal.ofReal (Real.sqrt M * (6 / lam)) := by
      have hae : ∀ᵐ t' ∂(volume.restrict J),
          Φ t' ≤ ENNReal.ofReal (Real.sqrt M) *
            ENNReal.ofReal (min (q / lam ^ 2)
              ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) := by
        have hne_ae : ∀ᵐ t' ∂(volume.restrict J), t' ≠ t :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        filter_upwards [ae_restrict_mem hJ_meas, hne_ae] with t' ht'J hne
        exact hΦ_le t' ht'J hne
      calc ∫⁻ t' in J, Φ t'
          ≤ ∫⁻ t' in J, ENNReal.ofReal (Real.sqrt M) *
              ENNReal.ofReal (min (q / lam ^ 2)
                ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) :=
            lintegral_mono_ae hae
        _ ≤ ∫⁻ t' : ℝ, ENNReal.ofReal (Real.sqrt M) *
              ENNReal.ofReal (min (q / lam ^ 2)
                ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) :=
            setLIntegral_le_lintegral J _
        _ = ENNReal.ofReal (Real.sqrt M) * ∫⁻ t' : ℝ,
              ENNReal.ofReal (min (q / lam ^ 2)
                ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) :=
            lintegral_const_mul _ (by fun_prop)
        _ ≤ ENNReal.ofReal (Real.sqrt M) * ENNReal.ofReal (6 / lam) := by
            gcongr; exact lintegral_min_WB2_le hlam hq t
        _ = ENNReal.ofReal (Real.sqrt M * (6 / lam)) :=
            (ENNReal.ofReal_mul (Real.sqrt_nonneg M)).symm
    calc ENNReal.ofReal (lam / b) ^ 2 *
            ∫⁻ t₁ in J, ∫⁻ t₂ in J, ∫⁻ z : PhasePoint, G t₁ z * G t₂ z ∂μt
        ≤ ENNReal.ofReal (lam / b) ^ 2 * (∫⁻ t' in J, Φ t') ^ 2 := by gcongr
      _ ≤ ENNReal.ofReal (lam / b) ^ 2 * (ENNReal.ofReal (Real.sqrt M * (6 / lam))) ^ 2 := by
          gcongr
      _ = ENNReal.ofReal (B.C_WB2 C3 / b ^ 2) := by
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hC_eq : B.C_WB2 C3 = 36 * M := rfl
          rw [hC_eq, mul_pow, Real.sq_sqrt hM_pos.le]
          field_simp [ne_of_gt hlam, ne_of_gt hb]; ring
  calc ∫⁻ t in J, ∫⁻ z : PhasePoint,
        H t z * (BTest J b lam (fun s => (B.Ψ 0 s z).1) Zpos) ^ 2 ∂μ0
      ≤ ∫⁻ _ in J, ENNReal.ofReal (B.C_WB2 C3 / b ^ 2) :=
        setLIntegral_mono' hJ_meas hinner
    _ = ENNReal.ofReal (B.C_WB2 C3 / b ^ 2) * volume J := by simp

/-- Constant for Lemma `l:two` (`eq:WW`). -/
noncomputable def C_WW (C3 L Rmax : ℝ) : ℝ :=
  let M : ℝ := max (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)
    (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 6)
  let K : ℝ := max (2 * C3) (B.C0 + B.Emax + L)
  64 * M * K ^ 2 * max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2)

/-- **Lemma `l:two` (`eq:WW`)**: for `l = max (p / q') (p' / q) ≥ b` and `l_* = min 1 l`,
`E_Y[W_{p,q}(X, Y) * W_{p',q'}(Y, Z)] ≤ (C_WW * b / (q * q' * l)) * B_{l_*}(X, Z)`. -/
theorem lemma_2_2_WW {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 b p q p' q' L Rmax : ℝ}
    (hC3 : 0 < C3) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hq1 : q ≤ 1)
    (hp' : 0 < p') (hq' : 0 < q') (hq'1 : q' ≤ 1)
    (hl_ge : b ≤ max (p / q') (p' / q))
    (_hL : 0 ≤ L) (hRmax : 0 ≤ Rmax)
    {Xpos Xvel Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hZ_lip : ∀ t ∈ J, ∀ t' ∈ J, ‖Zpos t' - Zpos t‖ ≤ L * |t - t'|)
    (hXZ_bdd : ∀ t ∈ J, ‖Xpos t - Zpos t‖ ≤ Rmax) :
    ∫⁻ z : PhasePoint,
        WTest J C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) *
          WTest J C3 p' q' (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
            ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.C_WW C3 L Rmax * b / (q * q' * max (p / q') (p' / q))) *
        BTest J b (min 1 (max (p / q') (p' / q))) Xpos Zpos := by
  let μ0 : Measure PhasePoint := phaseDensity (B.f 0)
  have : SFinite μ0 := sFinite_phaseDensity (B.f 0)
  let l : ℝ := max (p / q') (p' / q)
  let lstar : ℝ := min 1 l
  have hl_pos : 0 < l := lt_of_lt_of_le hb hl_ge
  have hlstar_pos : 0 < lstar := lt_min zero_lt_one hl_pos
  let H : ℝ → PhasePoint → ℝ≥0∞ := fun t z =>
    WIntegrand C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) t
  let H' : ℝ → PhasePoint → ℝ≥0∞ := fun t' z =>
    WIntegrand C3 p' q' (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel t'
  have hH_joint : Measurable (fun p0 : PhasePoint × ℝ => H p0.2 p0.1) := by
    have hpos_m : Measurable (fun p0 : PhasePoint × ℝ => (B.Ψ 0 p0.2 p0.1).1) :=
      measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hvel_m : Measurable (fun p0 : PhasePoint × ℝ => (B.Ψ 0 p0.2 p0.1).2) :=
      measurable_snd.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hset : MeasurableSet {p0 : PhasePoint × ℝ |
        ‖Xpos p0.2 - (B.Ψ 0 p0.2 p0.1).1‖ ≤ C3 * p ∧ ‖Xvel p0.2 - (B.Ψ 0 p0.2 p0.1).2‖ ≤ C3 * q} :=
      (measurableSet_le ((hXpos.comp measurable_snd).sub hpos_m).norm measurable_const).inter
        (measurableSet_le ((hXvel.comp measurable_snd).sub hvel_m).norm measurable_const)
    exact measurable_const.ite hset measurable_const
  have hH'_joint : Measurable (fun p0 : PhasePoint × ℝ => H' p0.2 p0.1) := by
    have hpos_m : Measurable (fun p0 : PhasePoint × ℝ => (B.Ψ 0 p0.2 p0.1).1) :=
      measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hvel_m : Measurable (fun p0 : PhasePoint × ℝ => (B.Ψ 0 p0.2 p0.1).2) :=
      measurable_snd.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hset : MeasurableSet {p0 : PhasePoint × ℝ |
        ‖(B.Ψ 0 p0.2 p0.1).1 - Zpos p0.2‖ ≤ C3 * p' ∧ ‖(B.Ψ 0 p0.2 p0.1).2 - Zvel p0.2‖ ≤ C3 * q'} :=
      (measurableSet_le (hpos_m.sub (hZpos.comp measurable_snd)).norm measurable_const).inter
        (measurableSet_le (hvel_m.sub (hZvel.comp measurable_snd)).norm measurable_const)
    exact measurable_const.ite hset measurable_const
  -- Swap `∫⁻ z` inside `∫⁻ t in J, ∫⁻ t' in J`.
  have hswap :
      ∫⁻ z : PhasePoint,
          WTest J C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) *
            WTest J C3 p' q' (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel ∂μ0 =
        ∫⁻ t in J, ∫⁻ t' in J, ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 := by
    have hH_t : ∀ z, Measurable (fun t => H t z) := fun z =>
      Measurable.of_uncurry_left (f := fun z t => H t z) hH_joint
    have hH'_t : ∀ z, Measurable (fun t' => H' t' z) := fun z =>
      Measurable.of_uncurry_left (f := fun z t' => H' t' z) hH'_joint
    have hH_z : ∀ t, Measurable (H t) := fun t =>
      Measurable.of_uncurry_right (f := fun z t => H t z) hH_joint
    have h1 : ∀ z : PhasePoint,
        WTest J C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) *
          WTest J C3 p' q' (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel =
        ∫⁻ t in J, ∫⁻ t' in J, H t z * H' t' z := fun z => by
      dsimp only [WTest, H, H']
      rw [← lintegral_mul_const _ (hH_t z)]
      congr 1; ext t
      exact (lintegral_const_mul _ (hH'_t z)).symm
    simp_rw [h1]
    have hinner_m : Measurable (fun p0 : PhasePoint × ℝ => ∫⁻ t' in J, H p0.2 p0.1 * H' t' p0.1) := by
      have : (fun p0 : PhasePoint × ℝ => ∫⁻ t' in J, H p0.2 p0.1 * H' t' p0.1) =
          (fun p0 : PhasePoint × ℝ => H p0.2 p0.1 * ∫⁻ t' in J, H' t' p0.1) := by
        ext ⟨z, t⟩
        exact lintegral_const_mul _ (hH'_t z)
      rw [this]
      exact hH_joint.mul (hH'_joint.lintegral_prod_right'.comp measurable_fst)
    rw [lintegral_lintegral_swap (f := fun z t => ∫⁻ t' in J, H t z * H' t' z) hinner_m.aemeasurable]
    congr 1; ext t
    have hprod_m : Measurable (fun p0 : PhasePoint × ℝ => H t p0.1 * H' p0.2 p0.1) :=
      ((hH_z t).comp measurable_fst).mul hH'_joint
    exact lintegral_lintegral_swap (f := fun z t' => H t z * H' t' z) hprod_m.aemeasurable
  rw [hswap]
  let M : ℝ := max (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)
    (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 6)
  let K : ℝ := max (2 * C3) (B.C0 + B.Emax + L)
  have hM_pos : 0 < M := lt_of_lt_of_le (by have := B.hCf; have := unitBallVolumeR3_pos; positivity)
    (le_max_left _ _)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  -- Pointwise bound on `∫⁻ z, H t z * H' t' z ∂μ0` for `t, t' ∈ J, t ≠ t'`.
  have hpair : ∀ t ∈ J, ∀ t' ∈ J, t ≠ t' →
      ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
        ENNReal.ofReal (64 * M / (q * q') * (((l + ‖Xpos t - Zpos t‖ / K) + |t - t'|) ^ 3)⁻¹) := by
    intro t htJ t' ht'J hne
    have ht : t ∈ Icc (-B.Tbar) B.T := hJ_sub htJ
    have ht' : t' ∈ Icc (-B.Tbar) B.T := hJ_sub ht'J
    set r : ℝ := ‖Xpos t - Zpos t‖
    set d : ℝ := |t - t'|
    have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hH_z : Measurable (H t) := Measurable.of_uncurry_right (f := fun z t => H t z) hH_joint
    have hH'_z : Measurable (H' t') := Measurable.of_uncurry_right (f := fun z t' => H' t' z) hH'_joint
    -- Case 1: `r > K * (l + d)` -> integrand vanishes a.e. under `μ0`.
    by_cases hfar : K * (l + d) < r
    · have hzero : ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 = 0 := by
        unfold μ0 phaseDensity
        have hwd := lintegral_withDensity_eq_lintegral_mul volume (B.hf_meas 0).ennreal_ofReal
          (hH_z.mul hH'_z)
        simp only [Pi.mul_apply] at hwd
        rw [hwd]
        refine (lintegral_eq_zero_iff ((B.hf_meas 0).ennreal_ofReal.mul (hH_z.mul hH'_z))).mpr
          (Filter.Eventually.of_forall fun z => ?_)
        by_cases hfz : B.f 0 z = 0
        · simp [hfz]
        · by_cases hH1 : ‖Xpos t - (B.Ψ 0 t z).1‖ ≤ C3 * p
          · by_cases hH2 : ‖(B.Ψ 0 t' z).1 - Zpos t'‖ ≤ C3 * p'
            · exfalso
              have hYlip := B.flow_pos_lipschitz_on_support hfz ht ht'
              have hZlip := hZ_lip t htJ t' ht'J
              have htri : r ≤ ‖Xpos t - (B.Ψ 0 t z).1‖ + ‖(B.Ψ 0 t z).1 - (B.Ψ 0 t' z).1‖ +
                  ‖(B.Ψ 0 t' z).1 - Zpos t'‖ + ‖Zpos t' - Zpos t‖ := by
                have heq : Xpos t - Zpos t =
                    (Xpos t - (B.Ψ 0 t z).1) + ((B.Ψ 0 t z).1 - (B.Ψ 0 t' z).1) +
                      ((B.Ψ 0 t' z).1 - Zpos t') + (Zpos t' - Zpos t) := by abel
                dsimp only [r]; rw [heq]
                have h1 := norm_add_le ((Xpos t - (B.Ψ 0 t z).1) + ((B.Ψ 0 t z).1 - (B.Ψ 0 t' z).1) +
                  ((B.Ψ 0 t' z).1 - Zpos t')) (Zpos t' - Zpos t)
                have h2 := norm_add_le ((Xpos t - (B.Ψ 0 t z).1) + ((B.Ψ 0 t z).1 - (B.Ψ 0 t' z).1))
                  ((B.Ψ 0 t' z).1 - Zpos t')
                have h3 := norm_add_le (Xpos t - (B.Ψ 0 t z).1) ((B.Ψ 0 t z).1 - (B.Ψ 0 t' z).1)
                linarith
              have hp_le : p ≤ l := le_trans (by rw [le_div_iff₀ hq']; nlinarith) (le_max_left _ _)
              have hp'_le : p' ≤ l := le_trans (by rw [le_div_iff₀ hq]; nlinarith) (le_max_right _ _)
              have hK1 : 2 * C3 ≤ K := le_max_left _ _
              have hK2 : B.C0 + B.Emax + L ≤ K := le_max_right _ _
              have hr_le : r ≤ K * (l + d) := by nlinarith
              linarith
            · have : H' t' z = 0 := by dsimp only [H', WIntegrand]; simp [hH2]
              simp [this]
          · have : H t z = 0 := by dsimp only [H, WIntegrand]; simp [hH1]
            simp [this]
      rw [hzero]; exact zero_le
    -- Case 2: `r ≤ K * (l + d)`. Combine the 3 bounds.
    · push Not at hfar
      -- Bound A: mass at `t` times sup of `H' t'`.
      have hA : ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
          ENNReal.ofReal (M / (q * q') * ((p' / q) ^ 3)⁻¹) := by
        have hH'_le : ∀ z, H' t' z ≤ ENNReal.ofReal ((p' ^ 3 * q')⁻¹) := fun z => by
          dsimp only [H', WIntegrand]; split_ifs; exact le_rfl; exact zero_le
        calc ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0
            ≤ ∫⁻ z : PhasePoint, H t z * ENNReal.ofReal ((p' ^ 3 * q')⁻¹) ∂μ0 :=
              lintegral_mono fun z => by gcongr; exact hH'_le z
          _ = (∫⁻ z : PhasePoint, H t z ∂μ0) * ENNReal.ofReal ((p' ^ 3 * q')⁻¹) :=
              lintegral_mul_const _ hH_z
          _ ≤ ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) *
                ENNReal.ofReal ((p' ^ 3 * q')⁻¹) := by
              gcongr; exact B.WIntegrand_mass_le ht hC3 hp hq Xpos Xvel
          _ ≤ ENNReal.ofReal (M / (q * q') * ((p' / q) ^ 3)⁻¹) := by
              rw [← ENNReal.ofReal_mul (by have := B.hCf; have := unitBallVolumeR3_pos; positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hM1 : B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 ≤ M := le_max_left _ _
              have hrew : B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2 * (p' ^ 3 * q')⁻¹ =
                  (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6) * (1 / (q * q') * ((p' / q) ^ 3)⁻¹) := by
                field_simp [ne_of_gt hq, ne_of_gt hp', ne_of_gt hq']
              rw [hrew]
              have : M / (q * q') * ((p' / q) ^ 3)⁻¹ = M * (1 / (q * q') * ((p' / q) ^ 3)⁻¹) := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right hM1 (by positivity)
      -- Bound B: mass at `t'` times sup of `H t`.
      have hB : ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
          ENNReal.ofReal (M / (q * q') * ((p / q') ^ 3)⁻¹) := by
        have hH_le : ∀ z, H t z ≤ ENNReal.ofReal ((p ^ 3 * q)⁻¹) := fun z => by
          dsimp only [H, WIntegrand]; split_ifs; exact le_rfl; exact zero_le
        have hcomm : ∀ z, H' t' z =
            WIntegrand C3 p' q' Zpos Zvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) t' :=
          fun z => WIntegrand_comm C3 p' q' _ _ Zpos Zvel t'
        calc ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0
            ≤ ∫⁻ z : PhasePoint, ENNReal.ofReal ((p ^ 3 * q)⁻¹) * H' t' z ∂μ0 :=
              lintegral_mono fun z => by gcongr; exact hH_le z
          _ = ENNReal.ofReal ((p ^ 3 * q)⁻¹) * ∫⁻ z : PhasePoint, H' t' z ∂μ0 :=
              lintegral_const_mul _ hH'_z
          _ ≤ ENNReal.ofReal ((p ^ 3 * q)⁻¹) *
                ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2) := by
              gcongr; simp_rw [hcomm]; exact B.WIntegrand_mass_le ht' hC3 hp' hq' Zpos Zvel
          _ ≤ ENNReal.ofReal (M / (q * q') * ((p / q') ^ 3)⁻¹) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hM1 : B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 ≤ M := le_max_left _ _
              have hrew : (p ^ 3 * q)⁻¹ * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2) =
                  (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6) * (1 / (q * q') * ((p / q') ^ 3)⁻¹) := by
                field_simp [ne_of_gt hp, ne_of_gt hq, ne_of_gt hq']
              rw [hrew]
              have : M / (q * q') * ((p / q') ^ 3)⁻¹ = M * (1 / (q * q') * ((p / q') ^ 3)⁻¹) := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right hM1 (by positivity)
      -- Bound C: two-time density bound.
      have hC : ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
          ENNReal.ofReal (M / (q * q') * (d ^ 3)⁻¹) := by
        let h_ball : R3 → ℝ≥0∞ := fun y =>
          if ‖y - Zpos t'‖ ≤ C3 * p' then ENNReal.ofReal ((p' ^ 3 * q')⁻¹) else 0
        have hh_m : Measurable h_ball :=
          measurable_const.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
        have hle_ball : ∀ z, H' t' z ≤ h_ball (B.Ψ 0 t' z).1 := fun z => by
          dsimp only [H', WIntegrand, h_ball]
          split_ifs with h1 h2
          · exact le_rfl
          · exact False.elim (h2 h1.1)
          · exact zero_le
          · exact le_rfl
        have hint_ball : ∫⁻ y : R3, h_ball y = ENNReal.ofReal (unitBallVolumeR3 * C3 ^ 3 / q') := by
          have heq : h_ball =
              (Metric.closedBall (Zpos t') (C3 * p')).indicator (fun _ => ENNReal.ofReal ((p' ^ 3 * q')⁻¹)) := by
            ext y; by_cases hy : y ∈ Metric.closedBall (Zpos t') (C3 * p')
            · have hy' : ‖y - Zpos t'‖ ≤ C3 * p' := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
              simp [h_ball, Set.indicator_of_mem hy, hy']
            · have : ¬ ‖y - Zpos t'‖ ≤ C3 * p' := by
                simpa [Metric.mem_closedBall, dist_eq_norm] using hy
              simp [h_ball, Set.indicator_of_notMem hy, this]
          rw [heq, lintegral_indicator measurableSet_closedBall, setLIntegral_const,
            volume_closedBall_R3 (Zpos t') (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [ne_of_gt hp', ne_of_gt hq']
        calc ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0
            ≤ ∫⁻ z : PhasePoint, H t z * h_ball (B.Ψ 0 t' z).1 ∂μ0 :=
              lintegral_mono fun z => by gcongr; exact hle_ball z
          _ ≤ ENNReal.ofReal (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 / (q * d ^ 3)) *
                ∫⁻ y : R3, h_ball y :=
              B.WIntegrand_two_time_le ht ht' hne hC3 hp hq Xpos Xvel hh_m
          _ = ENNReal.ofReal (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 / (q * d ^ 3)) *
                ENNReal.ofReal (unitBallVolumeR3 * C3 ^ 3 / q') := by rw [hint_ball]
          _ ≤ ENNReal.ofReal (M / (q * q') * (d ^ 3)⁻¹) := by
              rw [← ENNReal.ofReal_mul (by have := B.hCf; have := unitBallVolumeR3_pos; positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hM2 : B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 6 ≤ M :=
                le_max_right _ _
              have hrew : B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 / (q * d ^ 3) *
                    (unitBallVolumeR3 * C3 ^ 3 / q') =
                  (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 6) *
                    (1 / (q * q') * (d ^ 3)⁻¹) := by
                field_simp [ne_of_gt hq, ne_of_gt hq', ne_of_gt hd_pos]
              rw [hrew]
              have : M / (q * q') * (d ^ 3)⁻¹ = M * (1 / (q * q') * (d ^ 3)⁻¹) := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right hM2 (by positivity)
      -- Combine A, B, C: `min ≤ M / (q*q') * (max l d)⁻³ ≤ 64 * M / (q*q') * (l + r/K + d)⁻³`.
      have hmax_le : ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
          ENNReal.ofReal (M / (q * q') * ((max l d) ^ 3)⁻¹) := by
        by_cases h1 : d ≤ l
        · rw [max_eq_left h1]
          by_cases h2 : p' / q ≤ p / q'
          · rw [show l = p / q' from max_eq_left h2]; exact hB
          · rw [show l = p' / q from max_eq_right (le_of_not_ge h2)]; exact hA
        · rw [max_eq_right (le_of_not_ge h1)]; exact hC
      refine hmax_le.trans (ENNReal.ofReal_le_ofReal ?_)
      have hld : (l + r / K) + d ≤ 4 * max l d := by
        have hrK : r / K ≤ l + d := (div_le_iff₀ hK_pos).mpr (by linarith)
        have h1 : l ≤ max l d := le_max_left l d
        have h2 : d ≤ max l d := le_max_right l d
        linarith
      have hcub : ((l + r / K) + d) ^ 3 ≤ 64 * (max l d) ^ 3 := by
        have h1 : ((l + r / K) + d) ^ 3 ≤ (4 * max l d) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hld 3
        linarith [show (4 * max l d) ^ 3 = 64 * (max l d) ^ 3 by ring]
      have hinv : ((max l d) ^ 3)⁻¹ ≤ 64 * (((l + r / K) + d) ^ 3)⁻¹ := by
        have hpos1 : 0 < (max l d) ^ 3 := by positivity
        have hpos2 : 0 < ((l + r / K) + d) ^ 3 := by positivity
        rw [inv_le_iff_one_le_mul₀ hpos1]
        have h1 : 1 = ((l + r / K) + d) ^ 3 * (((l + r / K) + d) ^ 3)⁻¹ :=
          (mul_inv_cancel₀ hpos2.ne').symm
        have h2 : ((l + r / K) + d) ^ 3 * (((l + r / K) + d) ^ 3)⁻¹ ≤
            (64 * (max l d) ^ 3) * (((l + r / K) + d) ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_right hcub (by positivity)
        linarith
      have hMqq : 0 ≤ M / (q * q') := by positivity
      calc M / (q * q') * ((max l d) ^ 3)⁻¹
          ≤ M / (q * q') * (64 * (((l + r / K) + d) ^ 3)⁻¹) :=
            mul_le_mul_of_nonneg_left hinv hMqq
        _ = 64 * M / (q * q') * (((l + r / K) + d) ^ 3)⁻¹ := by ring
  -- Integrate `t' ∈ J` for each `t ∈ J`, then compare with `BIntegrand lstar`.
  have houter : ∀ t ∈ J,
      ∫⁻ t' in J, ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
        ENNReal.ofReal (B.C_WW C3 L Rmax * b / (q * q' * l)) *
          (ENNReal.ofReal (lstar / b) * BIntegrand lstar Xpos Zpos t) := by
    intro t htJ
    set r : ℝ := ‖Xpos t - Zpos t‖
    have hr_nn : 0 ≤ r := norm_nonneg _
    have hr_le : r ≤ Rmax := hXZ_bdd t htJ
    have hc_pos : 0 < l + r / K := by positivity
    have hae : ∀ᵐ t' ∂(volume.restrict J),
        ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
          ENNReal.ofReal (64 * M / (q * q')) *
            ENNReal.ofReal ((((l + r / K) + |t - t'|) ^ 3)⁻¹) := by
      have hne_ae : ∀ᵐ t' ∂(volume.restrict J), t' ≠ t :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem hJ_meas, hne_ae] with t' ht'J hne
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact hpair t htJ t' ht'J hne.symm
    have hint_t' :
        ∫⁻ t' in J, ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
          ENNReal.ofReal (64 * M / (q * q') * ((l + r / K) ^ 2)⁻¹) := by
      calc ∫⁻ t' in J, ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0
          ≤ ∫⁻ t' in J, ENNReal.ofReal (64 * M / (q * q')) *
              ENNReal.ofReal ((((l + r / K) + |t - t'|) ^ 3)⁻¹) :=
            lintegral_mono_ae hae
        _ ≤ ∫⁻ t' : ℝ, ENNReal.ofReal (64 * M / (q * q')) *
              ENNReal.ofReal ((((l + r / K) + |t - t'|) ^ 3)⁻¹) :=
            setLIntegral_le_lintegral J _
        _ = ENNReal.ofReal (64 * M / (q * q')) *
              ∫⁻ t' : ℝ, ENNReal.ofReal ((((l + r / K) + |t - t'|) ^ 3)⁻¹) :=
            lintegral_const_mul _ (by fun_prop)
        _ ≤ ENNReal.ofReal (64 * M / (q * q')) * ENNReal.ofReal (((l + r / K) ^ 2)⁻¹) := by
            gcongr; exact lintegral_inv_add_abs_pow_three_le hc_pos t
        _ = ENNReal.ofReal (64 * M / (q * q') * ((l + r / K) ^ 2)⁻¹) :=
            (ENNReal.ofReal_mul (by positivity)).symm
    refine hint_t'.trans ?_
    dsimp only [BIntegrand]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by
      unfold C_WW
      have hM_nn : 0 ≤ M := hM_pos.le
      have hmax_nn : 0 ≤ max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2) :=
        le_trans (by positivity) (le_max_left _ _)
      positivity)]
    apply ENNReal.ofReal_le_ofReal
    -- Key algebraic comparison: `((l + r/K)^2)⁻¹ ≤ K^2 * max (...) * (lstar / l) * ((lstar + r)^2)⁻¹`.
    have hcomp : ((l + r / K) ^ 2)⁻¹ ≤
        K ^ 2 * max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2) *
          (lstar / l) * ((lstar + r) ^ 2)⁻¹ := by
      have hlKr : l + r / K = (K * l + r) / K := by field_simp [ne_of_gt hK_pos]
      rw [hlKr, div_pow, inv_div]
      by_cases hl1 : l ≤ 1
      · have hls : lstar = l := min_eq_right hl1
        rw [hls, div_self (ne_of_gt hl_pos), mul_one]
        have hmin_pos : 0 < min K 1 := lt_min hK_pos zero_lt_one
        have hKL : min K 1 * (l + r) ≤ K * l + r := by
          have h1 : min K 1 ≤ K := min_le_left K 1
          have h2 : min K 1 ≤ 1 := min_le_right K 1
          nlinarith
        have hsq : (min K 1) ^ 2 * (l + r) ^ 2 ≤ (K * l + r) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hKL 2
        have hinv_le : ((K * l + r) ^ 2)⁻¹ ≤ (min K 1)⁻¹ ^ 2 * ((l + r) ^ 2)⁻¹ := by
          rw [inv_pow, ← mul_inv]
          exact inv_anti₀ (by positivity) hsq
        have hle_max : (min K 1)⁻¹ ^ 2 ≤ max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2) :=
          le_max_left _ _
        calc K ^ 2 / (K * l + r) ^ 2
            = K ^ 2 * ((K * l + r) ^ 2)⁻¹ := by ring
          _ ≤ K ^ 2 * ((min K 1)⁻¹ ^ 2 * ((l + r) ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left hinv_le (by positivity)
          _ ≤ K ^ 2 * (max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2) * ((l + r) ^ 2)⁻¹) := by
              gcongr
          _ = K ^ 2 * max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2) * ((l + r) ^ 2)⁻¹ := by ring
      · have hl_gt : 1 < l := lt_of_not_ge hl1
        have hls : lstar = 1 := min_eq_left hl_gt.le
        rw [hls]
        have h1 : (K * l) ^ 2 ≤ (K * l + r) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have h2 : (1 + r) ^ 2 ≤ (1 + Rmax) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have h3 : (1 + r) ^ 2 ≤ l * (1 + Rmax) ^ 2 := by nlinarith
        have hinv_le : K ^ 2 / (K * l + r) ^ 2 ≤
            K ^ 2 * ((1 + Rmax) ^ 2 / K ^ 2) * (1 / l) * ((1 + r) ^ 2)⁻¹ := by
          have hpos_den : 0 < (K * l + r) ^ 2 := by positivity
          have hpos_1r : 0 < (1 + r) ^ 2 := by positivity
          have hsimpl : K ^ 2 * ((1 + Rmax) ^ 2 / K ^ 2) * (1 / l) * ((1 + r) ^ 2)⁻¹ =
              (1 + Rmax) ^ 2 / (l * (1 + r) ^ 2) := by
            field_simp [ne_of_gt hK_pos, ne_of_gt hl_pos, ne_of_gt hpos_1r]
          rw [hsimpl, div_le_div_iff₀ hpos_den (by positivity)]
          have : K ^ 2 * (l * (1 + r) ^ 2) ≤ (K * l) ^ 2 * (1 + Rmax) ^ 2 := by
            have : K ^ 2 * (l * (1 + r) ^ 2) ≤ K ^ 2 * (l * (l * (1 + Rmax) ^ 2)) := by
              have : (1 + r) ^ 2 ≤ l * (1 + Rmax) ^ 2 := h3
              nlinarith [sq_nonneg K]
            nlinarith [show (K * l) ^ 2 * (1 + Rmax) ^ 2 = K ^ 2 * (l * (l * (1 + Rmax) ^ 2)) by ring]
          nlinarith
        have hle_max : (1 + Rmax) ^ 2 / K ^ 2 ≤ max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2) :=
          le_max_right _ _
        refine hinv_le.trans ?_
        gcongr
    have hcoeff :
        B.C_WW C3 L Rmax * b / (q * q' * l) * (lstar / b * ((lstar + r) ^ 2)⁻¹) =
          64 * M / (q * q') * (K ^ 2 * max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2) *
            (lstar / l) * ((lstar + r) ^ 2)⁻¹) := by
      dsimp only [C_WW, M, K]
      field_simp [ne_of_gt hb, ne_of_gt hq, ne_of_gt hq', ne_of_gt hl_pos]
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_left hcomp (by positivity)
  calc ∫⁻ t in J, ∫⁻ t' in J, ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0
      ≤ ∫⁻ t in J, ENNReal.ofReal (B.C_WW C3 L Rmax * b / (q * q' * l)) *
          (ENNReal.ofReal (lstar / b) * BIntegrand lstar Xpos Zpos t) :=
        setLIntegral_mono' hJ_meas houter
    _ = ENNReal.ofReal (B.C_WW C3 L Rmax * b / (q * q' * l)) *
          (ENNReal.ofReal (lstar / b) * ∫⁻ t in J, BIntegrand lstar Xpos Zpos t) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
    _ = ENNReal.ofReal (B.C_WW C3 L Rmax * b / (q * q' * l)) * BTest J b lstar Xpos Zpos := rfl

/-- Constant for the mixed `B * W` bound in Lemma `l:two`. -/
noncomputable def C_mixed (C3 Rmax : ℝ) : ℝ :=
  Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) * (1 + Rmax) ^ 2

/-- **Lemma `l:two` (mixed bound)**:
`E_Y[B_λ(X, Y) * W_{p',q'}(Y, Z)] ≤ C_mixed * B_1(X, Z)`. -/
theorem lemma_2_2_mixed {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 b lam p' q' Rmax : ℝ}
    (hC3 : 0 < C3) (hb : 0 < b) (hlam : 0 < lam) (hp' : 0 < p') (hq' : 0 < q') (hq'1 : q' ≤ 1)
    (hRmax : 0 ≤ Rmax)
    {Xpos Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hXZ_bdd : ∀ t ∈ J, ‖Xpos t - Zpos t‖ ≤ Rmax) :
    ∫⁻ z : PhasePoint,
        BTest J b lam Xpos (fun s => (B.Ψ 0 s z).1) *
          WTest J C3 p' q' (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
            ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.C_mixed C3 Rmax) * BTest J b 1 Xpos Zpos := by
  let μ0 : Measure PhasePoint := phaseDensity (B.f 0)
  have : SFinite μ0 := sFinite_phaseDensity (B.f 0)
  let Wf : PhasePoint → ℝ≥0∞ := fun z =>
    WTest J C3 p' q' Zpos Zvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2)
  let Bf : PhasePoint → ℝ≥0∞ := fun z =>
    BTest J b lam (fun s => (B.Ψ 0 s z).1) Xpos
  have hWf_meas : Measurable Wf := by
    have hH_joint : Measurable (fun p0 : PhasePoint × ℝ =>
        WIntegrand C3 p' q' Zpos Zvel (fun s => (B.Ψ 0 s p0.1).1) (fun s => (B.Ψ 0 s p0.1).2) p0.2) := by
      have hpos_m : Measurable (fun p0 : PhasePoint × ℝ => (B.Ψ 0 p0.2 p0.1).1) :=
        measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
      have hvel_m : Measurable (fun p0 : PhasePoint × ℝ => (B.Ψ 0 p0.2 p0.1).2) :=
        measurable_snd.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
      have hset : MeasurableSet {p0 : PhasePoint × ℝ |
          ‖Zpos p0.2 - (B.Ψ 0 p0.2 p0.1).1‖ ≤ C3 * p' ∧ ‖Zvel p0.2 - (B.Ψ 0 p0.2 p0.1).2‖ ≤ C3 * q'} :=
        (measurableSet_le ((hZpos.comp measurable_snd).sub hpos_m).norm measurable_const).inter
          (measurableSet_le ((hZvel.comp measurable_snd).sub hvel_m).norm measurable_const)
      exact measurable_const.ite hset measurable_const
    exact hH_joint.lintegral_prod_right'
  have hBf_meas : Measurable Bf := by
    have hG_joint : Measurable (fun p0 : PhasePoint × ℝ =>
        BIntegrand lam (fun s => (B.Ψ 0 s p0.1).1) Xpos p0.2) := by
      have hpos_m : Measurable (fun p0 : PhasePoint × ℝ => (B.Ψ 0 p0.2 p0.1).1) :=
        measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
      exact ENNReal.measurable_ofReal.comp
        (((measurable_const.add (hpos_m.sub (hXpos.comp measurable_snd)).norm).pow_const 2).inv)
    exact measurable_const.mul hG_joint.lintegral_prod_right'
  -- Symmetry: `B(X, Y) * W(Y, Z) = Bf z * Wf z`.
  have hsym : ∀ z : PhasePoint,
      BTest J b lam Xpos (fun s => (B.Ψ 0 s z).1) *
        WTest J C3 p' q' (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel =
      (Bf z * (Wf z) ^ (1 / 2 : ℝ)) * (Wf z) ^ (1 / 2 : ℝ) := fun z => by
    rw [BTest_comm, WTest_comm, mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num; rfl
  simp_rw [hsym]
  -- Cauchy-Schwarz in `z`.
  have hpq : Real.HolderConjugate (2 : ℝ) 2 := by constructor <;> norm_num
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ0 hpq
    (f := fun z => Bf z * (Wf z) ^ (1 / 2 : ℝ))
    (g := fun z => (Wf z) ^ (1 / 2 : ℝ))
    (hBf_meas.mul (hWf_meas.pow_const (1 / 2 : ℝ))).aemeasurable
    (hWf_meas.pow_const (1 / 2 : ℝ)).aemeasurable
  have hL1 : ∀ z, (Bf z * (Wf z) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = Wf z * (Bf z) ^ 2 := fun z => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num; rw [mul_comm]
  have hL2 : ∀ z, ((Wf z) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = Wf z := fun z => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp_rw [hL1, hL2] at hCS
  have hWB2 := B.lemma_2_2_WB2 hJ_meas hJ_sub hC3 hb hlam hp' hq' hZpos hZvel hXpos
  have hW1 := B.lemma_2_2_Wone hJ_meas hJ_sub hC3 hp' hq' hZpos hZvel
  have hprod_le :
      (∫⁻ z : PhasePoint, Wf z * (Bf z) ^ 2 ∂μ0) ^ (1 / 2 : ℝ) *
        (∫⁻ z : PhasePoint, Wf z ∂μ0) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) / b) *
        volume J := by
    have h1 := ENNReal.rpow_le_rpow hWB2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 := ENNReal.rpow_le_rpow hW1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine (mul_le_mul' h1 h2).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    have hvol : (volume J) ^ (1 / 2 : ℝ) * (volume J) ^ (1 / 2 : ℝ) = volume J := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
    calc (ENNReal.ofReal (B.C_WB2 C3 / b ^ 2) ^ (1 / 2 : ℝ) * (volume J) ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2) ^ (1 / 2 : ℝ) *
            (volume J) ^ (1 / 2 : ℝ))
        = (ENNReal.ofReal (B.C_WB2 C3 / b ^ 2) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2) ^ (1 / 2 : ℝ)) *
            ((volume J) ^ (1 / 2 : ℝ) * (volume J) ^ (1 / 2 : ℝ)) := by ring
      _ = (ENNReal.ofReal (B.C_WB2 C3 / b ^ 2) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2) ^ (1 / 2 : ℝ)) *
            volume J := by rw [hvol]
      _ ≤ ENNReal.ofReal (Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) / b) *
            volume J := by
          gcongr
          rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg (B.C_WB2_nonneg hC3) (by positivity)) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by have := B.hCf; have := unitBallVolumeR3_pos; positivity) (by norm_num),
            ← ENNReal.ofReal_mul (by have := B.C_WB2_nonneg hC3; positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
            ← Real.sqrt_mul (div_nonneg (B.C_WB2_nonneg hC3) (by positivity))]
          have hq'2 : q' ^ 2 ≤ 1 := by nlinarith
          have hle_in : B.C_WB2 C3 / b ^ 2 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2) ≤
              B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6) / b ^ 2 := by
            have hnn : 0 ≤ B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6) / b ^ 2 :=
              div_nonneg (mul_nonneg (B.C_WB2_nonneg hC3)
                (by have := B.hCf; have := unitBallVolumeR3_pos; positivity)) (by positivity)
            have heq : B.C_WB2 C3 / b ^ 2 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2) =
                (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6) / b ^ 2) * q' ^ 2 := by ring
            rw [heq]; nlinarith
          calc Real.sqrt (B.C_WB2 C3 / b ^ 2 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2))
              ≤ Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6) / b ^ 2) :=
                Real.sqrt_le_sqrt hle_in
            _ = Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) / b := by
                rw [Real.sqrt_div (mul_nonneg (B.C_WB2_nonneg hC3)
                  (by have := B.hCf; have := unitBallVolumeR3_pos; positivity)),
                  Real.sqrt_sq hb.le]
  -- Lower bound `BTest J b 1 Xpos Zpos` by `(1 / (b * (1 + Rmax)²)) * volume J`.
  have hB1_lb : volume J ≤
      ENNReal.ofReal ((1 + Rmax) ^ 2) * ∫⁻ t in J, BIntegrand 1 Xpos Zpos t := by
    calc volume J
        = ∫⁻ _ in J, (1 : ℝ≥0∞) := by simp
      _ ≤ ∫⁻ t in J, ENNReal.ofReal ((1 + Rmax) ^ 2) * BIntegrand 1 Xpos Zpos t := by
          refine setLIntegral_mono' hJ_meas fun t htJ => ?_
          dsimp only [BIntegrand]
          rw [← ENNReal.ofReal_mul (by positivity)]
          rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
          apply ENNReal.ofReal_le_ofReal
          have h1 : (1 + ‖Xpos t - Zpos t‖) ^ 2 ≤ (1 + Rmax) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith [hXZ_bdd t htJ]) 2
          rw [← div_eq_mul_inv, one_le_div (by positivity)]
          exact h1
      _ = ENNReal.ofReal ((1 + Rmax) ^ 2) * ∫⁻ t in J, BIntegrand 1 Xpos Zpos t :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (((measurable_const.add (hXpos.sub hZpos).norm).pow_const 2).inv))
  refine hCS.trans (hprod_le.trans ?_)
  unfold BTest C_mixed
  calc ENNReal.ofReal (Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) / b) *
          volume J
      ≤ ENNReal.ofReal (Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) / b) *
          (ENNReal.ofReal ((1 + Rmax) ^ 2) * ∫⁻ t in J, BIntegrand 1 Xpos Zpos t) := by
        gcongr
    _ = ENNReal.ofReal (Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) *
          (1 + Rmax) ^ 2) *
          (ENNReal.ofReal (1 / b) * ∫⁻ t in J, BIntegrand 1 Xpos Zpos t) := by
        have hconst :
            ENNReal.ofReal (Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) / b) *
              ENNReal.ofReal ((1 + Rmax) ^ 2) =
            ENNReal.ofReal (Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) *
              (1 + Rmax) ^ 2) * ENNReal.ofReal (1 / b) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        rw [← mul_assoc, hconst, mul_assoc]

/-! ### Part 3: Lemma `l:path` (iterated path integral bound, `eq:path`) -/

/-- Position bound on `[-Tbar, T]` for characteristics starting in `support (B.f 0)`:
`‖(B.Ψ 0 s z).1‖ ≤ 2 * B.C0 + B.Emax`. -/
lemma flow_pos_norm_le_on_support {z : PhasePoint} (hz : B.f 0 z ≠ 0)
    {s : ℝ} (hs : s ∈ Icc (-B.Tbar) B.T) :
    ‖(B.Ψ 0 s z).1‖ ≤ 2 * B.C0 + B.Emax := by
  have hz_supp := B.hf_support 0 ⟨le_rfl, B.hT.le⟩ z hz
  have hx0 : ‖z.1‖ ≤ B.C0 := by linarith [norm_nonneg z.2]
  have h0_mem : (0 : ℝ) ∈ Icc (-B.Tbar) B.T := ⟨by linarith [B.hTbar], B.hT.le⟩
  have hlip := B.flow_pos_lipschitz_on_support hz hs h0_mem
  rw [B.hΨ_self 0 z, sub_zero] at hlip
  have habs : |s| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [hs.1, B.hTbar_le, B.hT_le_one], hs.2.trans B.hT_le_one⟩
  have htri : ‖(B.Ψ 0 s z).1‖ ≤ ‖z.1‖ + ‖(B.Ψ 0 s z).1 - z.1‖ := by
    have h := norm_add_le z.1 ((B.Ψ 0 s z).1 - z.1)
    have heq : z.1 + ((B.Ψ 0 s z).1 - z.1) = (B.Ψ 0 s z).1 := by abel
    rwa [heq] at h
  have hCE : 0 ≤ B.C0 + B.Emax := by linarith [B.hC0, B.hEmax]
  nlinarith

/-- Iterated expectation `E_{Z_1, ..., Z_k}[∏_{j=1}^{k+1} W_{p_j, q_j}(Z_{j-1}, Z_j)]`
along a path of `d = k + 1` encounter tests from `(Xpos, Xvel)` to `(Zpos, Zvel)`
with `k` independent intermediate characteristics distributed according to `phaseDensity (B.f 0)`. -/
noncomputable def pathExpectation (J : Set ℝ) (C3 : ℝ)
    (Xpos Xvel Zpos Zvel : ℝ → R3) :
    ∀ (k : ℕ), (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → ℝ≥0∞
  | 0, p, q => WTest J C3 (p 0) (q 0) Xpos Xvel Zpos Zvel
  | k + 1, p, q =>
      ∫⁻ z : PhasePoint,
        pathExpectation J C3 Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2)
          k (fun i => p i.castSucc) (fun i => q i.castSucc) *
        WTest J C3 (p (Fin.last (k + 1))) (q (Fin.last (k + 1)))
          (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
        ∂(phaseDensity (B.f 0))

/-- Helper: `lintegral` with respect to `phaseDensity (B.f 0)` only sees points with `B.f 0 z ≠ 0`. -/
private lemma lintegral_phaseDensity_mono_on_support {f g : PhasePoint → ℝ≥0∞}
    (h : ∀ z : PhasePoint, B.f 0 z ≠ 0 → f z ≤ g z) :
    ∫⁻ z : PhasePoint, f z ∂(phaseDensity (B.f 0)) ≤
      ∫⁻ z : PhasePoint, g z ∂(phaseDensity (B.f 0)) := by
  refine lintegral_mono_ae ?_
  unfold phaseDensity
  rw [ae_withDensity_iff (B.hf_meas 0).ennreal_ofReal]
  refine Filter.Eventually.of_forall fun z hnz => h z ?_
  intro hf0; apply hnz; simp [hf0]

/-- Path constant `C_path` for `k ≥ 1` intermediate vertices (`d = k + 1 ≥ 2`). -/
noncomputable def C_path (C3 L R0 : ℝ) (k : ℕ) : ℝ :=
  let Lmax : ℝ := max L (B.C0 + B.Emax)
  let Rmax : ℝ := 2 * R0 + 2 * B.C0 + B.Emax
  B.C_WW C3 Lmax Rmax * (B.C_mixed C3 Rmax) ^ (k - 1)

lemma C_WW_nonneg {C3 L Rmax : ℝ} (hC3 : 0 < C3) : 0 ≤ B.C_WW C3 L Rmax := by
  unfold C_WW
  have h1 : 0 ≤ B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 := by
    have := B.hCf; have := unitBallVolumeR3_pos; positivity
  have hM : 0 ≤ max (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)
      (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 6) :=
    le_trans h1 (le_max_left _ _)
  have hK : 0 ≤ max (2 * C3) (B.C0 + B.Emax + L) := le_trans (by positivity) (le_max_left _ _)
  have hmax : 0 ≤ max ((min (max (2 * C3) (B.C0 + B.Emax + L)) 1)⁻¹ ^ 2)
      ((1 + Rmax) ^ 2 / (max (2 * C3) (B.C0 + B.Emax + L)) ^ 2) :=
    le_trans (by positivity) (le_max_left _ _)
  positivity

lemma C_mixed_nonneg {C3 Rmax : ℝ} : 0 ≤ B.C_mixed C3 Rmax := by
  unfold C_mixed; positivity

/-- **Lemma `l:path` (case `d = 2`, i.e., `k = 1`)**:
`pathExpectation ... 1 p q ≤ C_WW * B_{l_*}(X, Z)` with `l_* ∈ [b, 1]`. -/
lemma lemma_2_3_path_two {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 b L Rmax : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (hb1 : b ≤ 1)
    (hL : 0 ≤ L) (hRmax : 0 ≤ Rmax)
    {Xpos Xvel Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hZ_lip : ∀ t ∈ J, ∀ t' ∈ J, ‖Zpos t' - Zpos t‖ ≤ L * |t - t'|)
    (hXZ_bdd : ∀ t ∈ J, ‖Xpos t - Zpos t‖ ≤ Rmax)
    {p q : Fin 2 → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1)
    (hpq : ∀ i, b ≤ p i * q i) :
    ∃ lam : ℝ, lam ∈ Icc b 1 ∧
      B.pathExpectation J C3 Xpos Xvel Zpos Zvel 1 p q ≤
        ENNReal.ofReal (B.C_WW C3 L Rmax) * BTest J b lam Xpos Zpos := by
  let l : ℝ := max (p 0 / q 1) (p 1 / q 0)
  have hl_ge_ratio : p 0 / q 1 ≤ l := le_max_left _ _
  have hl_ge_b : b ≤ l := by
    have h1 : b / (q 0 * q 1) ≤ p 0 / q 1 := by
      rw [div_le_div_iff₀ (mul_pos (hq 0) (hq 1)) (hq 1)]
      have := hpq 0
      nlinarith [hq 1]
    have h2 : b ≤ b / (q 0 * q 1) := by
      rw [le_div_iff₀ (mul_pos (hq 0) (hq 1))]
      have hq01 : q 0 * q 1 ≤ 1 := by nlinarith [hq 0, hq1 0, hq 1, hq1 1]
      nlinarith
    exact (h2.trans h1).trans hl_ge_ratio
  have hcoeff_le : B.C_WW C3 L Rmax * b / (q 0 * q 1 * l) ≤ B.C_WW C3 L Rmax := by
    have hden_ge : b ≤ q 0 * q 1 * l := by
      have h1 : p 0 * q 0 = q 0 * q 1 * (p 0 / q 1) := by field_simp [ne_of_gt (hq 1)]
      have h2 : q 0 * q 1 * (p 0 / q 1) ≤ q 0 * q 1 * l :=
        mul_le_mul_of_nonneg_left hl_ge_ratio (mul_nonneg (hq 0).le (hq 1).le)
      linarith [hpq 0]
    have hden_pos : 0 < q 0 * q 1 * l := lt_of_lt_of_le hb hden_ge
    rw [div_le_iff₀ hden_pos]
    exact mul_le_mul_of_nonneg_left hden_ge (B.C_WW_nonneg hC3)
  refine ⟨min 1 l, ⟨le_min hb1 hl_ge_b, min_le_left 1 l⟩, ?_⟩
  have hWW := B.lemma_2_2_WW hJ_meas hJ_sub hC3 hb (hp 0) (hq 0) (hq1 0) (hp 1) (hq 1) (hq1 1)
    hl_ge_b hL hRmax hXpos hXvel hZpos hZvel hZ_lip hXZ_bdd
  have hrew : B.pathExpectation J C3 Xpos Xvel Zpos Zvel 1 p q =
      ∫⁻ z : PhasePoint,
        WTest J C3 (p 0) (q 0) Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) *
          WTest J C3 (p 1) (q 1) (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
            ∂(phaseDensity (B.f 0)) := rfl
  rw [hrew]
  refine hWW.trans ?_
  gcongr

/-- **Lemma `l:path` (case `d ≥ 3`, i.e., `k ≥ 2`)**:
integrating out `Z_1, ..., Z_k` produces `≤ C_path * B_1(X, Z)` (even when `Z = X`). -/
theorem lemma_2_3_path_B1 {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 b L R0 : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (_hb1 : b ≤ 1)
    (hL : 0 ≤ L) (hR0 : 0 ≤ R0)
    {Xpos Xvel : ℝ → R3} (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hX_bdd : ∀ t ∈ J, ‖Xpos t‖ ≤ R0) :
    ∀ (m : ℕ) {Zpos Zvel : ℝ → R3},
      Measurable Zpos → Measurable Zvel →
      (∀ t ∈ J, ‖Zpos t‖ ≤ R0 + 2 * B.C0 + B.Emax) →
      ∀ {p q : Fin (m + 3) → ℝ},
        (∀ i, 0 < p i) → (∀ i, 0 < q i) → (∀ i, q i ≤ 1) → (∀ i, b ≤ p i * q i) →
        B.pathExpectation J C3 Xpos Xvel Zpos Zvel (m + 2) p q ≤
          ENNReal.ofReal (B.C_path C3 L R0 (m + 2)) * BTest J b 1 Xpos Zpos := by
  intro m
  induction m with
  | zero =>
    intro Zpos Zvel hZpos hZvel hZ_bdd p q hp hq hq1 hpq
    let Lmax : ℝ := max L (B.C0 + B.Emax)
    let Rmax : ℝ := 2 * R0 + 2 * B.C0 + B.Emax
    have hLmax : 0 ≤ Lmax := le_trans hL (le_max_left _ _)
    have hRmax : 0 ≤ Rmax := by linarith [B.hC0, B.hEmax]
    -- Fix `lam ∈ [b, 1]` from the first two scales `(p 0, q 0)` and `(p 1, q 1)`.
    let l : ℝ := max (p 0 / q 1) (p 1 / q 0)
    let lam : ℝ := min 1 l
    have hlam_pos : 0 < lam := by
      have hl_ge : b ≤ l := by
        have h1 : b / (q 0 * q 1) ≤ p 0 / q 1 := by
          rw [div_le_div_iff₀ (mul_pos (hq 0) (hq 1)) (hq 1)]
          nlinarith [hpq 0, hq 1]
        have h2 : b ≤ b / (q 0 * q 1) := by
          rw [le_div_iff₀ (mul_pos (hq 0) (hq 1))]
          have : q 0 * q 1 ≤ 1 := by nlinarith [hq 0, hq1 0, hq 1, hq1 1]
          nlinarith
        exact (h2.trans h1).trans (le_max_left _ _)
      exact lt_min zero_lt_one (lt_of_lt_of_le hb hl_ge)
    -- Step 1: bound the inner `pathExpectation ... 1` for every `z ∈ support (B.f 0)`.
    have hinner : ∀ z : PhasePoint, B.f 0 z ≠ 0 →
        B.pathExpectation J C3 Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2)
          1 (fun i => p i.castSucc) (fun i => q i.castSucc) ≤
          ENNReal.ofReal (B.C_WW C3 Lmax Rmax) * BTest J b lam Xpos (fun s => (B.Ψ 0 s z).1) := by
      intro z hfz
      have hz_pos_m : Measurable (fun s => (B.Ψ 0 s z).1) :=
        measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_id.prodMk (measurable_const (a := z))))
      have hz_vel_m : Measurable (fun s => (B.Ψ 0 s z).2) :=
        measurable_snd.comp (B.hΨ0_joint_meas.comp (measurable_id.prodMk (measurable_const (a := z))))
      have hz_lip : ∀ t ∈ J, ∀ t' ∈ J, ‖(B.Ψ 0 t' z).1 - (B.Ψ 0 t z).1‖ ≤ Lmax * |t - t'| := by
        intro t htJ t' ht'J
        have h1 := B.flow_pos_lipschitz_on_support hfz (hJ_sub ht'J) (hJ_sub htJ)
        rw [abs_sub_comm t' t] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right L _) (abs_nonneg _))
      have hz_bdd : ∀ t ∈ J, ‖Xpos t - (B.Ψ 0 t z).1‖ ≤ Rmax := by
        intro t htJ
        have h1 := norm_sub_le (Xpos t) (B.Ψ 0 t z).1
        have h2 := hX_bdd t htJ
        have h3 := B.flow_pos_norm_le_on_support hfz (hJ_sub htJ)
        dsimp only [Rmax]; linarith
      have hl_ge_ratio : p 0 / q 1 ≤ l := le_max_left _ _
      have hl_ge_b : b ≤ l := by
        have h1 : b / (q 0 * q 1) ≤ p 0 / q 1 := by
          rw [div_le_div_iff₀ (mul_pos (hq 0) (hq 1)) (hq 1)]
          nlinarith [hpq 0, hq 1]
        have h2 : b ≤ b / (q 0 * q 1) := by
          rw [le_div_iff₀ (mul_pos (hq 0) (hq 1))]
          have : q 0 * q 1 ≤ 1 := by nlinarith [hq 0, hq1 0, hq 1, hq1 1]
          nlinarith
        exact (h2.trans h1).trans hl_ge_ratio
      have hcoeff_le : B.C_WW C3 Lmax Rmax * b / (q 0 * q 1 * l) ≤ B.C_WW C3 Lmax Rmax := by
        have hden_ge : b ≤ q 0 * q 1 * l := by
          have h1 : p 0 * q 0 = q 0 * q 1 * (p 0 / q 1) := by field_simp [ne_of_gt (hq 1)]
          have h2 : q 0 * q 1 * (p 0 / q 1) ≤ q 0 * q 1 * l :=
            mul_le_mul_of_nonneg_left hl_ge_ratio (mul_nonneg (hq 0).le (hq 1).le)
          linarith [hpq 0]
        rw [div_le_iff₀ (lt_of_lt_of_le hb hden_ge)]
        exact mul_le_mul_of_nonneg_left hden_ge (B.C_WW_nonneg hC3)
      have hWW := B.lemma_2_2_WW hJ_meas hJ_sub hC3 hb (hp 0) (hq 0) (hq1 0) (hp 1) (hq 1) (hq1 1)
        hl_ge_b hLmax hRmax hXpos hXvel hz_pos_m hz_vel_m hz_lip hz_bdd
      have hrew : B.pathExpectation J C3 Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2)
            1 (fun i => p i.castSucc) (fun i => q i.castSucc) =
          ∫⁻ w : PhasePoint,
            WTest J C3 (p 0) (q 0) Xpos Xvel (fun s => (B.Ψ 0 s w).1) (fun s => (B.Ψ 0 s w).2) *
              WTest J C3 (p 1) (q 1) (fun s => (B.Ψ 0 s w).1) (fun s => (B.Ψ 0 s w).2)
                (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) ∂(phaseDensity (B.f 0)) := rfl
      rw [hrew]
      exact hWW.trans (by gcongr)
    -- Step 2: integrate out `z` via `lemma_2_2_mixed`.
    have hXZ_bdd : ∀ t ∈ J, ‖Xpos t - Zpos t‖ ≤ Rmax := fun t htJ => by
      have := norm_sub_le (Xpos t) (Zpos t)
      have := hX_bdd t htJ
      have := hZ_bdd t htJ
      dsimp only [Rmax]; linarith
    have hstep1 :
        B.pathExpectation J C3 Xpos Xvel Zpos Zvel 2 p q ≤
          ENNReal.ofReal (B.C_WW C3 Lmax Rmax) *
            ∫⁻ z : PhasePoint,
              BTest J b lam Xpos (fun s => (B.Ψ 0 s z).1) *
                WTest J C3 (p (Fin.last 2)) (q (Fin.last 2))
                  (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
                    ∂(phaseDensity (B.f 0)) := by
      rw [← lintegral_const_mul' _ _ (by simp)]
      refine B.lintegral_phaseDensity_mono_on_support fun z hfz => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hinner z hfz) zero_le
    refine hstep1.trans ?_
    have hmix := B.lemma_2_2_mixed hJ_meas hJ_sub hC3 hb hlam_pos
      (hp (Fin.last 2)) (hq (Fin.last 2)) (hq1 (Fin.last 2)) hRmax hXpos hZpos hZvel hXZ_bdd
    calc ENNReal.ofReal (B.C_WW C3 Lmax Rmax) *
            ∫⁻ z : PhasePoint,
              BTest J b lam Xpos (fun s => (B.Ψ 0 s z).1) *
                WTest J C3 (p (Fin.last 2)) (q (Fin.last 2))
                  (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
                    ∂(phaseDensity (B.f 0))
        ≤ ENNReal.ofReal (B.C_WW C3 Lmax Rmax) *
            (ENNReal.ofReal (B.C_mixed C3 Rmax) * BTest J b 1 Xpos Zpos) := by gcongr
      _ = ENNReal.ofReal (B.C_path C3 L R0 2) * BTest J b 1 Xpos Zpos := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (B.C_WW_nonneg hC3)]
          congr 2; dsimp only [C_path, Lmax, Rmax]; ring
  | succ m ih =>
    intro Zpos Zvel hZpos hZvel hZ_bdd p q hp hq hq1 hpq
    let Lmax : ℝ := max L (B.C0 + B.Emax)
    let Rmax : ℝ := 2 * R0 + 2 * B.C0 + B.Emax
    have hRmax : 0 ≤ Rmax := by linarith [B.hC0, B.hEmax]
    have hXZ_bdd : ∀ t ∈ J, ‖Xpos t - Zpos t‖ ≤ Rmax := fun t htJ => by
      have := norm_sub_le (Xpos t) (Zpos t)
      have := hX_bdd t htJ
      have := hZ_bdd t htJ
      dsimp only [Rmax]; linarith
    have hstep1 :
        B.pathExpectation J C3 Xpos Xvel Zpos Zvel (m + 3) p q ≤
          ENNReal.ofReal (B.C_path C3 L R0 (m + 2)) *
            ∫⁻ z : PhasePoint,
              BTest J b 1 Xpos (fun s => (B.Ψ 0 s z).1) *
                WTest J C3 (p (Fin.last (m + 3))) (q (Fin.last (m + 3)))
                  (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
                    ∂(phaseDensity (B.f 0)) := by
      rw [← lintegral_const_mul' _ _ (by simp)]
      refine B.lintegral_phaseDensity_mono_on_support fun z hfz => ?_
      have hz_pos_m : Measurable (fun s => (B.Ψ 0 s z).1) :=
        measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_id.prodMk (measurable_const (a := z))))
      have hz_vel_m : Measurable (fun s => (B.Ψ 0 s z).2) :=
        measurable_snd.comp (B.hΨ0_joint_meas.comp (measurable_id.prodMk (measurable_const (a := z))))
      have hz_bdd : ∀ t ∈ J, ‖(B.Ψ 0 t z).1‖ ≤ R0 + 2 * B.C0 + B.Emax := fun t htJ => by
        linarith [B.flow_pos_norm_le_on_support hfz (hJ_sub htJ)]
      have hih := ih hz_pos_m hz_vel_m hz_bdd
        (fun i => hp i.castSucc) (fun i => hq i.castSucc)
        (fun i => hq1 i.castSucc) (fun i => hpq i.castSucc)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hih zero_le
    refine hstep1.trans ?_
    have hmix := B.lemma_2_2_mixed hJ_meas hJ_sub hC3 hb zero_lt_one
      (hp (Fin.last (m + 3))) (hq (Fin.last (m + 3))) (hq1 (Fin.last (m + 3)))
      hRmax hXpos hZpos hZvel hXZ_bdd
    calc ENNReal.ofReal (B.C_path C3 L R0 (m + 2)) *
            ∫⁻ z : PhasePoint,
              BTest J b 1 Xpos (fun s => (B.Ψ 0 s z).1) *
                WTest J C3 (p (Fin.last (m + 3))) (q (Fin.last (m + 3)))
                  (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
                    ∂(phaseDensity (B.f 0))
        ≤ ENNReal.ofReal (B.C_path C3 L R0 (m + 2)) *
            (ENNReal.ofReal (B.C_mixed C3 Rmax) * BTest J b 1 Xpos Zpos) := by gcongr
      _ = ENNReal.ofReal (B.C_path C3 L R0 (m + 3)) * BTest J b 1 Xpos Zpos := by
          have hCnn : 0 ≤ B.C_path C3 L R0 (m + 2) := by
            unfold C_path
            exact mul_nonneg (B.C_WW_nonneg hC3) (pow_nonneg B.C_mixed_nonneg _)
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCnn]
          congr 2; dsimp only [C_path, Lmax, Rmax]
          rw [show m + 3 - 1 = (m + 2 - 1) + 1 by omega, pow_succ]; ring

/-- **Lemma `l:path` (`eq:path`)**: for any `d = k + 1 ≥ 2` (`k ≥ 1`) with `p_j q_j ≥ b`,
`pathExpectation ... k p q ≤ C_path * ⨆ lam ∈ Icc b 1, BTest J b lam Xpos Zpos`. -/
theorem lemma_2_3_path {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 b L R0 : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (hb1 : b ≤ 1)
    (hL : 0 ≤ L) (hR0 : 0 ≤ R0)
    {Xpos Xvel Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hZ_lip : ∀ t ∈ J, ∀ t' ∈ J, ‖Zpos t' - Zpos t‖ ≤ L * |t - t'|)
    (hX_bdd : ∀ t ∈ J, ‖Xpos t‖ ≤ R0) (hZ_bdd : ∀ t ∈ J, ‖Zpos t‖ ≤ R0)
    {k : ℕ} (hk : 1 ≤ k) {p q : Fin (k + 1) → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1)
    (hpq : ∀ i, b ≤ p i * q i) :
    B.pathExpectation J C3 Xpos Xvel Zpos Zvel k p q ≤
      ENNReal.ofReal (B.C_path C3 L R0 k) *
        ⨆ (lam : ℝ) (_ : lam ∈ Icc b 1), BTest J b lam Xpos Zpos := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      let Lmax : ℝ := max L (B.C0 + B.Emax)
      let Rmax : ℝ := 2 * R0 + 2 * B.C0 + B.Emax
      have hLmax : 0 ≤ Lmax := le_trans hL (le_max_left _ _)
      have hRmax : 0 ≤ Rmax := by linarith [B.hC0, B.hEmax]
      have hZ_lip' : ∀ t ∈ J, ∀ t' ∈ J, ‖Zpos t' - Zpos t‖ ≤ Lmax * |t - t'| :=
        fun t htJ t' ht'J => (hZ_lip t htJ t' ht'J).trans
          (mul_le_mul_of_nonneg_right (le_max_left L _) (abs_nonneg _))
      have hXZ_bdd : ∀ t ∈ J, ‖Xpos t - Zpos t‖ ≤ Rmax := fun t htJ => by
        have := norm_sub_le (Xpos t) (Zpos t)
        have := hX_bdd t htJ; have := hZ_bdd t htJ
        dsimp only [Rmax]; linarith [B.hC0, B.hEmax]
      obtain ⟨lam, hlam_mem, hle⟩ := B.lemma_2_3_path_two hJ_meas hJ_sub hC3 hb hb1 hLmax hRmax
        hXpos hXvel hZpos hZvel hZ_lip' hXZ_bdd hp hq hq1 hpq
      refine hle.trans ?_
      have hCeq : B.C_path C3 L R0 1 = B.C_WW C3 Lmax Rmax := by
        dsimp only [C_path, Lmax, Rmax]; simp
      rw [hCeq]
      gcongr
      exact le_biSup (fun lam => BTest J b lam Xpos Zpos) hlam_mem
    | succ m =>
      have hZ_bdd' : ∀ t ∈ J, ‖Zpos t‖ ≤ R0 + 2 * B.C0 + B.Emax := fun t htJ => by
        linarith [hZ_bdd t htJ, B.hC0, B.hEmax]
      have hle := B.lemma_2_3_path_B1 hJ_meas hJ_sub hC3 hb hb1 hL hR0 hXpos hXvel hX_bdd
        m hZpos hZvel hZ_bdd' hp hq hq1 hpq
      refine hle.trans ?_
      gcongr
      exact le_biSup (fun lam => BTest J b lam Xpos Zpos) ⟨hb1, le_rfl⟩

/-- **Lemma `l:path` (second assertion, `d ≥ 3`)**: for `d = k + 1 ≥ 3` (`k ≥ 2`), the path
expectation is bounded by `2 * C_path / b`, even when `Z = X`. -/
theorem lemma_2_3_path_ge_three {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 b L R0 : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (hb1 : b ≤ 1)
    (hL : 0 ≤ L) (hR0 : 0 ≤ R0)
    {Xpos Xvel Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hX_bdd : ∀ t ∈ J, ‖Xpos t‖ ≤ R0) (hZ_bdd : ∀ t ∈ J, ‖Zpos t‖ ≤ R0)
    {m : ℕ} {p q : Fin (m + 3) → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1)
    (hpq : ∀ i, b ≤ p i * q i) :
    B.pathExpectation J C3 Xpos Xvel Zpos Zvel (m + 2) p q ≤
      ENNReal.ofReal (2 * B.C_path C3 L R0 (m + 2) / b) := by
  have hZ_bdd' : ∀ t ∈ J, ‖Zpos t‖ ≤ R0 + 2 * B.C0 + B.Emax := fun t htJ => by
    linarith [hZ_bdd t htJ, B.hC0, B.hEmax]
  have hle := B.lemma_2_3_path_B1 hJ_meas hJ_sub hC3 hb hb1 hL hR0 hXpos hXvel hX_bdd
    m hZpos hZvel hZ_bdd' hp hq hq1 hpq
  have hB1_le : BTest J b 1 Xpos Zpos ≤ ENNReal.ofReal (2 / b) := by
    unfold BTest
    have hint_le : ∫⁻ t in J, BIntegrand 1 Xpos Zpos t ≤ volume J := by
      calc ∫⁻ t in J, BIntegrand 1 Xpos Zpos t
          ≤ ∫⁻ _ in J, (1 : ℝ≥0∞) := by
            refine setLIntegral_mono' hJ_meas fun t _ => ?_
            dsimp only [BIntegrand]
            rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
            apply ENNReal.ofReal_le_ofReal
            have h1 : (1 : ℝ) ≤ (1 + ‖Xpos t - Zpos t‖) ^ 2 := by
              nlinarith [norm_nonneg (Xpos t - Zpos t)]
            exact inv_le_one_of_one_le₀ h1
        _ = volume J := by simp
    have hvol_le : volume J ≤ ENNReal.ofReal 2 := by
      calc volume J ≤ volume (Icc (-B.Tbar) B.T) := measure_mono hJ_sub
        _ = ENNReal.ofReal (B.T - (-B.Tbar)) := Real.volume_Icc
        _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by linarith [B.hTbar_le, B.hT_le_one])
    calc ENNReal.ofReal (1 / b) * ∫⁻ t in J, BIntegrand 1 Xpos Zpos t
        ≤ ENNReal.ofReal (1 / b) * ENNReal.ofReal 2 := by gcongr; exact hint_le.trans hvol_le
      _ = ENNReal.ofReal (2 / b) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hCnn : 0 ≤ B.C_path C3 L R0 (m + 2) := by
    unfold C_path
    exact mul_nonneg (B.C_WW_nonneg hC3) (pow_nonneg B.C_mixed_nonneg _)
  calc B.pathExpectation J C3 Xpos Xvel Zpos Zvel (m + 2) p q
      ≤ ENNReal.ofReal (B.C_path C3 L R0 (m + 2)) * BTest J b 1 Xpos Zpos := hle
    _ ≤ ENNReal.ofReal (B.C_path C3 L R0 (m + 2)) * ENNReal.ofReal (2 / b) := by gcongr
    _ = ENNReal.ofReal (2 * B.C_path C3 L R0 (m + 2) / b) := by
        rw [← ENNReal.ofReal_mul hCnn]; congr 1; ring

end NewtonExtended

end NewtonI
