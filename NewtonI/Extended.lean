import NewtonI.Background
import CoulombR3.Section2.Kernels
/-! Newton-I §3.4. Two-time separation and the joint density.
The scalar ODE estimates are imported. Flow-dependent proofs are specialized
from CoulombR3.Section2.Kernels to the attractive background. -/
open scoped BigOperators ENNReal MeasureTheory
open MeasureTheory ProbabilityTheory Set CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI
/-! ### Extended background on `[-Tbar, T]` and the two-time joint density bound (`eq:twotime`) -/

/-- A Vlasov background extended by zero to `[-Tbar, 0)` satisfying \eqref{eq:fieldnorm},
together with its two-time characteristic flow `Ψ t t'`. -/
structure NewtonExtended extends NewtonBackground where
  Tbar : ℝ
  hTbar : 0 < Tbar
  hTbar_le : Tbar ≤ T
  D0 : ℝ → ℝ
  hD0_nn : ∀ t, 0 ≤ D0 t
  hD0_zero : ∀ t < 0, D0 t = 0
  hD0_int : IntegrableOn D0 (Icc (0 : ℝ) T) volume
  hE_lip_D0 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : R3, ‖E t x - E t y‖ ≤ D0 t * ‖x - y‖
  hfield : ∫ t in Icc (0 : ℝ) T, (t + Tbar) * D0 t ≤ 1 / 16
  /-- Two-time characteristic flow `Ψ t t' w` transporting phase point `w` from time `t` to `t'`. -/
  Ψ : ℝ → ℝ → PhasePoint → PhasePoint
  hΨ_meas : ∀ t t', Measurable (Ψ t t')
  hΨ0_joint_meas : Measurable (fun p : ℝ × PhasePoint => Ψ 0 p.1 p.2)
  hΨ_self : ∀ t w, Ψ t t w = w
  hΨ_zero : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, Ψ 0 t z = Φ t z
  hΨ_comp : ∀ t ∈ Icc (-Tbar) T, ∀ t' ∈ Icc (-Tbar) T, ∀ z,
    Ψ t t' (Ψ 0 t z) = Ψ 0 t' z
  hΨ_cont_pos : ∀ t ∈ Icc (-Tbar) T, ∀ w, ContinuousOn (fun s => (Ψ t s w).1) (Icc (-Tbar) T)
  hΨ_cont_vel : ∀ t ∈ Icc (-Tbar) T, ∀ w, ContinuousOn (fun s => (Ψ t s w).2) (Icc (-Tbar) T)
  hΨ_ode_pos : ∀ t ∈ Icc (-Tbar) T, ∀ s ∈ Icc (-Tbar) T, ∀ w,
    (Ψ t s w).1 - w.1 = ∫ u in t..s, (Ψ t u w).2
  hΨ_ode_vel : ∀ t ∈ Icc (-Tbar) T, ∀ s ∈ Icc (-Tbar) T, ∀ w,
    (Ψ t s w).2 - w.2 = ∫ u in t..s, (if u < 0 then (0 : R3) else E u (Ψ t u w).1)
  /-- Extended phase density `f_ext t` (equals `f t` on `[0, T]` and free-streamed `f 0` on `[-Tbar, 0)`). -/
  fExt : ℝ → PhasePoint → ℝ
  hfExt_meas : ∀ t, Measurable (fExt t)
  hfExt_nn : ∀ t ∈ Icc (-Tbar) T, ∀ w, 0 ≤ fExt t w
  hfExt_bound : ∀ t ∈ Icc (-Tbar) T, ∀ w, fExt t w ≤ Cf
  hfExt_support : ∀ t ∈ Icc (-Tbar) T, ∀ w, fExt t w ≠ 0 → ‖w.1‖ + ‖w.2‖ ≤ C0 + C0 + Emax
  hΨ_transport : ∀ t ∈ Icc (-Tbar) T,
    Measure.map (Ψ 0 t) (phaseDensity (f 0)) = phaseDensity (fExt t)

namespace NewtonExtended

variable (B : NewtonExtended)

/-- Extended field `E_ext t x = 0` for `t < 0` and `E t x` for `t ≥ 0`. -/
noncomputable def EExt (t : ℝ) (x : R3) : R3 :=
  if t < 0 then 0 else B.E t x

lemma norm_EExt_sub_le {t : ℝ} (ht : t ∈ Icc (-B.Tbar) B.T) (x y : R3) :
    ‖B.EExt t x - B.EExt t y‖ ≤ B.D0 t * ‖x - y‖ := by
  unfold EExt
  split_ifs with h
  · rw [sub_self, norm_zero, B.hD0_zero t h, zero_mul]
  · exact B.hE_lip_D0 t ⟨le_of_not_gt h, ht.2⟩ x y

lemma intervalIntegrable_EExt {t t' : ℝ} (ht : t ∈ Icc (-B.Tbar) B.T)
    (ht' : t' ∈ Icc (-B.Tbar) B.T) (w : PhasePoint) :
    IntervalIntegrable (fun s => B.EExt s (B.Ψ t s w).1) volume t t' := by
  have hsub : uIcc t t' ⊆ Icc (-B.Tbar) B.T := uIcc_subset_Icc ht ht'
  have hcont_pos : ContinuousOn (fun s => B.E s (B.Ψ t s w).1) (Icc (0 : ℝ) B.T) :=
    B.hE_cont.comp (continuousOn_id.prodMk ((B.hΨ_cont_pos t ht w).mono (Icc_subset_Icc (by linarith [B.hTbar]) le_rfl)))
      (fun s hs => ⟨hs, trivial⟩)
  have hint_pos : IntegrableOn (fun s => B.EExt s (B.Ψ t s w).1) (Icc (0 : ℝ) B.T) volume :=
    (hcont_pos.integrableOn_Icc).congr_fun (fun s hs => by simp [EExt, not_lt.mpr hs.1]) measurableSet_Icc
  have hint_neg : IntegrableOn (fun s => B.EExt s (B.Ψ t s w).1) (Ico (-B.Tbar) 0) volume :=
    (integrableOn_zero (s := Ico (-B.Tbar) 0) (μ := volume)).congr_fun
      (fun s hs => by simp [EExt, hs.2]) measurableSet_Ico
  have hsplit : Icc (-B.Tbar) B.T = Ico (-B.Tbar) 0 ∪ Icc (0 : ℝ) B.T := by
    ext s; simp only [mem_Icc, mem_union, mem_Ico]
    constructor
    · intro ⟨h1, h2⟩; by_cases hs : s < 0; exact Or.inl ⟨h1, hs⟩; exact Or.inr ⟨le_of_not_gt hs, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact ⟨h1, h2.le.trans (B.hTbar.le.trans B.hTbar_le)⟩; exact ⟨by linarith [B.hTbar], h2⟩
  have hint_all : IntegrableOn (fun s => B.EExt s (B.Ψ t s w).1) (Icc (-B.Tbar) B.T) volume := by
    rw [hsplit]; exact hint_neg.union hint_pos
  exact (hint_all.mono_set hsub).intervalIntegrable

/-- Velocity-to-position expansion at two distinct times `t, t' ∈ [-Tbar, T]`:
`(14 / 15) * |t' - t| * ‖v₁ - v₂‖ ≤ ‖(Ψ t t' (x, v₁)).1 - (Ψ t t' (x, v₂)).1‖`. -/
lemma flow_vel_expanding {t t' : ℝ} (ht : t ∈ Icc (-B.Tbar) B.T) (ht' : t' ∈ Icc (-B.Tbar) B.T)
    (x v₁ v₂ : R3) :
    (14 / 15 : ℝ) * |t' - t| * ‖v₁ - v₂‖ ≤
      ‖(B.Ψ t t' (x, v₁)).1 - (B.Ψ t t' (x, v₂)).1‖ := by
  have hsub : uIcc t t' ⊆ Icc (-B.Tbar) B.T := uIcc_subset_Icc ht ht'
  let y : ℝ → R3 := fun s => (B.Ψ t s (x, v₁)).1 - (B.Ψ t s (x, v₂)).1
  let y' : ℝ → R3 := fun s => (B.Ψ t s (x, v₁)).2 - (B.Ψ t s (x, v₂)).2
  let y'' : ℝ → R3 := fun s => B.EExt s (B.Ψ t s (x, v₁)).1 - B.EExt s (B.Ψ t s (x, v₂)).1
  have hy_cont : ContinuousOn y (uIcc t t') :=
    ((B.hΨ_cont_pos t ht (x, v₁)).sub (B.hΨ_cont_pos t ht (x, v₂))).mono hsub
  have hy'_cont : ContinuousOn y' (uIcc t t') :=
    ((B.hΨ_cont_vel t ht (x, v₁)).sub (B.hΨ_cont_vel t ht (x, v₂))).mono hsub
  have hy''_int : IntervalIntegrable y'' volume t t' :=
    (B.intervalIntegrable_EExt ht ht' (x, v₁)).sub (B.intervalIntegrable_EExt ht ht' (x, v₂))
  have hya : y t = 0 := by
    dsimp only [y]; rw [B.hΨ_self t (x, v₁), B.hΨ_self t (x, v₂), sub_self]
  have hy'a : y' t = v₁ - v₂ := by
    dsimp only [y']; rw [B.hΨ_self t (x, v₁), B.hΨ_self t (x, v₂)]
  have hy_ode : ∀ s ∈ uIcc t t', y s - y t = ∫ u in t..s, y' u := by
    intro s hs
    have h1 := B.hΨ_ode_pos t ht s (hsub hs) (x, v₁)
    have h2 := B.hΨ_ode_pos t ht s (hsub hs) (x, v₂)
    have hint1 : IntervalIntegrable (fun u => (B.Ψ t u (x, v₁)).2) volume t s :=
      ((B.hΨ_cont_vel t ht (x, v₁)).mono ((uIcc_subset_uIcc left_mem_uIcc hs).trans hsub)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun u => (B.Ψ t u (x, v₂)).2) volume t s :=
      ((B.hΨ_cont_vel t ht (x, v₂)).mono ((uIcc_subset_uIcc left_mem_uIcc hs).trans hsub)).intervalIntegrable
    dsimp only [y, y']
    rw [intervalIntegral.integral_sub hint1 hint2, ← h1, ← h2, B.hΨ_self t (x, v₁), B.hΨ_self t (x, v₂)]
    exact sub_sub_sub_comm _ _ _ _
  have hy'_ode : ∀ s ∈ uIcc t t', y' s - y' t = ∫ u in t..s, y'' u := by
    intro s hs
    have h1 : (B.Ψ t s (x, v₁)).2 - v₁ = ∫ u in t..s, B.EExt u (B.Ψ t u (x, v₁)).1 := by
      simpa only [EExt] using B.hΨ_ode_vel t ht s (hsub hs) (x, v₁)
    have h2 : (B.Ψ t s (x, v₂)).2 - v₂ = ∫ u in t..s, B.EExt u (B.Ψ t u (x, v₂)).1 := by
      simpa only [EExt] using B.hΨ_ode_vel t ht s (hsub hs) (x, v₂)
    have hsub_ts : uIcc t s ⊆ uIcc t t' := uIcc_subset_uIcc left_mem_uIcc hs
    have hi1 := (B.intervalIntegrable_EExt ht ht' (x, v₁)).mono_set hsub_ts
    have hi2 := (B.intervalIntegrable_EExt ht ht' (x, v₂)).mono_set hsub_ts
    dsimp only [y', y'']
    rw [intervalIntegral.integral_sub hi1 hi2, ← h1, ← h2, B.hΨ_self t (x, v₁), B.hΨ_self t (x, v₂)]
    exact sub_sub_sub_comm _ _ _ _
  have hbound : ∀ s ∈ uIcc t t', ‖y'' s‖ ≤ B.D0 s * ‖y s‖ :=
    fun s hs => B.norm_EExt_sub_le (hsub hs) (B.Ψ t s (x, v₁)).1 (B.Ψ t s (x, v₂)).1
  exact lemma_2_1_lower_sep (y := y) (y' := y') (y'' := y'') (v := v₁ - v₂)
    B.hTbar B.hTbar_le B.hT_le_one B.hD0_nn B.hD0_zero B.hD0_int B.hfield
    ht ht' hy_cont hy'_cont hy''_int hya hy'a hy_ode hy'_ode hbound

/-- **Lemma `l:separation` (Part 2, `eq:twotime`)**: for any `t ≠ t'` in `[-Tbar, T]` and any
measurable `g : R3 × R3 → ℝ≥0∞`, the two-time expectation against `phaseDensity (B.f 0)` is
bounded by `C * |t - t'|⁻³ * ∫⁻ x, ∫⁻ y, g (x, y)` with `C = B.Cf * (15 / 14)^3`. -/
theorem two_time_lintegral_le {t t' : ℝ}
    (ht : t ∈ Icc (-B.Tbar) B.T) (ht' : t' ∈ Icc (-B.Tbar) B.T) (hne : t ≠ t')
    {g : R3 × R3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z : PhasePoint, g ((B.Ψ 0 t z).1, (B.Ψ 0 t' z).1) ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.Cf * (15 / 14 : ℝ) ^ 3 * (|t - t'| ^ 3)⁻¹) *
        ∫⁻ x : R3, ∫⁻ y : R3, g (x, y) := by
  have hd_pos : 0 < |t' - t| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hc_pos : 0 < (14 / 15 : ℝ) * |t' - t| := by positivity
  have hcomp_eq : ∀ z : PhasePoint, g ((B.Ψ 0 t z).1, (B.Ψ 0 t' z).1) =
      (fun w : PhasePoint => g (w.1, (B.Ψ t t' w).1)) (B.Ψ 0 t z) := by
    intro z; simp only [B.hΨ_comp t ht t' ht' z]
  have hg_w : Measurable (fun w : PhasePoint => g (w.1, (B.Ψ t t' w).1)) :=
    hg.comp (measurable_fst.prodMk (measurable_fst.comp (B.hΨ_meas t t')))
  simp_rw [hcomp_eq]
  rw [← lintegral_map hg_w (B.hΨ_meas 0 t), B.hΨ_transport t ht]
  unfold phaseDensity
  rw [lintegral_withDensity_eq_lintegral_mul _ (B.hfExt_meas t).ennreal_ofReal hg_w]
  have hCf_le : ∫⁻ w : PhasePoint, ENNReal.ofReal (B.fExt t w) * g (w.1, (B.Ψ t t' w).1) ≤
      ENNReal.ofReal B.Cf * ∫⁻ w : PhasePoint, g (w.1, (B.Ψ t t' w).1) := by
    rw [← lintegral_const_mul _ hg_w]
    exact lintegral_mono fun w => by gcongr; exact B.hfExt_bound t ht w
  refine hCf_le.trans ?_
  rw [Measure.volume_eq_prod, lintegral_prod _ hg_w.aemeasurable]
  have hinner : ∀ x : R3, ∫⁻ v : R3, g (x, (B.Ψ t t' (x, v)).1) ≤
      ENNReal.ofReal (((14 / 15 : ℝ) * |t' - t|)⁻¹ ^ 3) * ∫⁻ y : R3, g (x, y) := by
    intro x
    let φ : R3 → R3 := fun v => (B.Ψ t t' (x, v)).1
    have hφ_meas : Measurable φ :=
      measurable_fst.comp ((B.hΨ_meas t t').comp (measurable_const.prodMk measurable_id))
    have hh_meas : Measurable (fun y : R3 => g (x, y)) :=
      hg.comp (measurable_const.prodMk measurable_id)
    exact lintegral_comp_le_of_expanding hc_pos hφ_meas (fun v₁ v₂ => B.flow_vel_expanding ht ht' x v₁ v₂) hh_meas
  calc ENNReal.ofReal B.Cf * ∫⁻ x : R3, ∫⁻ v : R3, g (x, (B.Ψ t t' (x, v)).1)
      ≤ ENNReal.ofReal B.Cf * ∫⁻ x : R3,
          (ENNReal.ofReal (((14 / 15 : ℝ) * |t' - t|)⁻¹ ^ 3) * ∫⁻ y : R3, g (x, y)) := by
        gcongr with x; exact hinner x
    _ = ENNReal.ofReal B.Cf * ENNReal.ofReal (((14 / 15 : ℝ) * |t' - t|)⁻¹ ^ 3) *
          ∫⁻ x : R3, ∫⁻ y : R3, g (x, y) := by
        rw [lintegral_const_mul _ (hg.lintegral_prod_right'), mul_assoc]
    _ = ENNReal.ofReal (B.Cf * (15 / 14 : ℝ) ^ 3 * (|t - t'| ^ 3)⁻¹) *
          ∫⁻ x : R3, ∫⁻ y : R3, g (x, y) := by
        congr 1
        rw [← ENNReal.ofReal_mul B.hCf.le]
        congr 1
        rw [abs_sub_comm t t']
        field_simp [ne_of_gt hd_pos]

end NewtonExtended

end NewtonI
