import NewtonI.Probe.Third
import NewtonI.Probe.FieldBias
 
/-! Newton-I, §3.2. Adapted from CoulombR3.Section1.ProbeConcentration.
The characteristics follow the attractive field. -/
open scoped BigOperators Classical ENNReal
open MeasureTheory ProbabilityTheory Set
open CoulombR3.Section1
namespace NewtonI
universe u
set_option maxHeartbeats 1500000

open CoulombR3.Section1.Prob
/-- Pointwise bound `‖pull_probeFieldVar B X X' R (Icc a b) (S.Z j ω)‖ ≤ pull_probeAVar B X X' R (Icc a b) (S.Z j ω)`. -/
lemma pull_norm_probeFieldVar_le_probeAVar
    {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (j : Fin N)
    (R : ℝ) {a b : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) (ω : Ω) :
    ‖pull_probeFieldVar B X X' R (Icc a b) (S.Z j ω)‖ ≤
      pull_probeAVar B X X' R (Icc a b) (S.Z j ω) := by
  let Yj : ℝ → R3 := fun u => S.Y j u ω
  let Uj : ℝ → R3 := fun u => S.U j u ω
  let D : Set ℝ := Icc a b ∩ {t | probeD R X' Uj t ≤ probeR X Yj t}
  have hnorm_K : ∀ y : R3, ‖gravity y‖ = (‖y‖ ^ 2)⁻¹ := norm_gravity
  have h1 : ‖pull_probeFieldVar B X X' R (Icc a b) (S.Z j ω)‖ ≤
      probeSingularIntegral X X' Yj Uj R (Icc a b) 2 := by
    change ‖∫ t in D, gravity (X t - Yj t) ∂volume‖ ≤ ∫ t in D, (probeR X Yj t ^ 2)⁻¹ ∂volume
    calc ‖∫ t in D, gravity (X t - Yj t) ∂volume‖
        ≤ ∫ t in D, ‖gravity (X t - Yj t)‖ ∂volume := norm_integral_le_integral_norm _
      _ = ∫ t in D, (probeR X Yj t ^ 2)⁻¹ ∂volume :=
          integral_congr_ae (Filter.Eventually.of_forall fun t => by
            dsimp only; rw [hnorm_K (X t - Yj t)]; rfl)
  have h2 : probeSingularIntegral X X' Yj Uj R (Icc a b) 2 ≤
      pull_probeAVar B X X' R (Icc a b) (S.Z j ω) := by
    simpa [Yj, Uj, pull_probeAVar, NewtonSample.Y, NewtonSample.U] using
      pull_probeSingularIntegral_le_raw_half S X X' j R 2 hR hR1 hsub hX hX' ω
  exact h1.trans h2

/-- **Mean and second moment of each coordinate of the truncated field integral.**  The mean
agrees with `∫_{J'} E(t,X)` up to `O(h R)` (this is the omitted-ball estimate; the paper's
Lipschitz/oddness argument gives the sharper `O(h R^2)`), and the second moment is `O(h L)`. -/
lemma pull_probeFieldVar_mean_and_second (B : NewtonBackground) (k_star : ℕ) :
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
          ∀ j : Fin N, ∀ r : Fin 3,
            (|(∫ ω, pull_probeFieldVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω) ∂S.P) r -
                ∫ t in Icc a b, (B.E t (TG.x i t)) r| ≤ C * probeH N * R) ∧
            (∫ ω, ((pull_probeFieldVar B (TG.x i) (TG.v i) R (Icc a b) (S.Z j ω)) r) ^ 2 ∂S.P ≤
                C * probeH N * probeLog N) := by
  obtain ⟨CA, hCA_pos, hCA⟩ := pull_probeAVar_mean_and_second B k_star
  let Cm : ℝ := 128 * B.Cf * (33 + B.C0 ^ 3) * unitBallVolumeR3 ^ 2 + 1
  let C : ℝ := max Cm CA
  have hC_pos : 0 < C := lt_of_lt_of_le hCA_pos (le_max_right _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro N hN Ω _ S R s hR0 hR1 hRlow hRL2 h0s hsB k TG i hIs a b h0a hab hbs hlen j r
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
  have hA := hCA hN S R s hR0 hR1 hRlow hRL2 h0s hsB TG i hIs0 a b h0a hab hbs hlen j
  constructor
  · -- Part 1: Mean bound `O(h R)`.
    have hswap := NewtonSample.integral_pullIntegral_swap_phase S X X' j R hab hsub hR0 hX hX'
    have hE_cont : ContinuousOn (fun t => B.E t (X t)) (Icc a b) :=
      B.hE_cont.comp (continuousOn_id.prodMk hX) (fun t ht => ⟨hsub ht, trivial⟩)
    have hE_int : IntegrableOn (fun t => B.E t (X t)) (Icc a b) volume :=
      hE_cont.integrableOn_compact isCompact_Icc
    -- Integrability of `t ↦ ∫ z, probeFieldCutIntegrandPhase ... ∂(phaseDensity (B.f t))` on `Icc a b`.
    have hphase_int : IntegrableOn (fun t =>
        ∫ z : PhasePoint, NewtonSample.probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t)))
        (Icc a b) volume := by
      have hmeas_t : AEStronglyMeasurable (fun t =>
          ∫ z : PhasePoint, NewtonSample.probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t)))
          (volume.restrict (Icc a b)) := by
        let Xe : ℝ → R3 := extendByZero X a b
        let X'e : ℝ → R3 := extendByZero X' a b
        have h1 : AEStronglyMeasurable
            (fun t : ℝ => ∫ ω, NewtonSample.probeFieldCutIntegrand S Xe X'e j R (ω, t) ∂S.P)
            (volume.restrict (Icc a b)) :=
          ((NewtonSample.measurable_probeFieldCutIntegrand S Xe X'e j R
            (measurable_extendByZero hX) (measurable_extendByZero hX')).stronglyMeasurable.integral_prod_left').aestronglyMeasurable
        refine h1.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hXe_t : Xe t = X t := by simp [Xe, extendByZero, ht]
        have hX'e_t : X'e t = X' t := by simp [X'e, extendByZero, ht]
        have hEq : (fun ω => NewtonSample.probeFieldCutIntegrand S Xe X'e j R (ω, t)) =
            (fun ω => NewtonSample.probeFieldCutIntegrand S X X' j R (ω, t)) := by
          funext ω
          simp only [NewtonSample.probeFieldCutIntegrand, probeR, probeD, probeB, hXe_t, hX'e_t]
          rfl
        rw [hEq]
        exact NewtonSample.integral_probeFieldCutIntegrand_eq_phaseDensity S X X' j R (hsub ht)
      refine IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
        hmeas_t (R ^ 2)⁻¹ ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [← NewtonSample.integral_probeFieldCutIntegrand_eq_phaseDensity S X X' j R (hsub ht)]
      calc ‖∫ ω, NewtonSample.probeFieldCutIntegrand S X X' j R (ω, t) ∂S.P‖
          ≤ ∫ ω, ‖NewtonSample.probeFieldCutIntegrand S X X' j R (ω, t)‖ ∂S.P :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ω, (R ^ 2)⁻¹ ∂S.P := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun ω => ?_)
            exact NewtonSample.norm_probeFieldCutIntegrand_le S X X' j hR0 (ω, t)
        _ = (R ^ 2)⁻¹ := by simp
    -- Coordinate projection commutes with Bochner integral.
    have hcoord_E : (∫ t in Icc a b, B.E t (X t) ∂volume) r =
        ∫ t in Icc a b, (B.E t (X t)) r ∂volume := by
      have h := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj r) hE_int
      exact h.symm
    have hdiff_coord :
        |(∫ ω, pull_probeFieldVar B X X' R (Icc a b) (S.Z j ω) ∂S.P) r -
          ∫ t in Icc a b, (B.E t (X t)) r ∂volume| ≤
        ‖(∫ ω, pull_probeFieldVar B X X' R (Icc a b) (S.Z j ω) ∂S.P) -
          ∫ t in Icc a b, B.E t (X t) ∂volume‖ := by
      rw [← hcoord_E]
      have hsub_r : (∫ ω, pull_probeFieldVar B X X' R (Icc a b) (S.Z j ω) ∂S.P) r -
            (∫ t in Icc a b, B.E t (X t) ∂volume) r =
          ((∫ ω, pull_probeFieldVar B X X' R (Icc a b) (S.Z j ω) ∂S.P) -
            ∫ t in Icc a b, B.E t (X t) ∂volume) r := rfl
      rw [hsub_r]
      exact PiLp.norm_apply_le _ r
    have hvar_eq : (∫ ω, pull_probeFieldVar B X X' R (Icc a b) (S.Z j ω) ∂S.P) =
        ∫ t in Icc a b, (∫ z : PhasePoint,
          NewtonSample.probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t))) ∂volume := by
      simpa [pull_probeFieldVar, NewtonSample.Y, NewtonSample.U] using hswap
    have hnorm_total :
        ‖(∫ ω, pull_probeFieldVar B X X' R (Icc a b) (S.Z j ω) ∂S.P) -
          ∫ t in Icc a b, B.E t (X t) ∂volume‖ ≤
        (b - a) * (64 * B.Cf * (33 + B.C0 ^ 3) * unitBallVolumeR3 ^ 2 * R) := by
      rw [hvar_eq, ← integral_sub hphase_int hE_int]
      calc ‖∫ t in Icc a b, ((∫ z : PhasePoint,
              NewtonSample.probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t))) - B.E t (X t)) ∂volume‖
          ≤ ∫ t in Icc a b, ‖(∫ z : PhasePoint,
              NewtonSample.probeFieldCutIntegrandPhase X X' R t z ∂(phaseDensity (B.f t))) - B.E t (X t)‖ ∂volume :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _t in Icc a b, (64 * B.Cf * (33 + B.C0 ^ 3) * unitBallVolumeR3 ^ 2 * R) ∂volume := by
            refine setIntegral_mono_on (hphase_int.sub hE_int).norm
              (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
              measurableSet_Icc fun t ht => ?_
            exact pull_norm_integral_probeFieldCutIntegrandPhase_sub_E_le B X X' hR0 hR1 (hsub ht)
        _ = (b - a) * (64 * B.Cf * (33 + B.C0 ^ 3) * unitBallVolumeR3 ^ 2 * R) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    have hV : 0 ≤ unitBallVolumeR3 := unitBallVolumeR3_nonneg
    have hCf : 0 < B.Cf := B.hCf
    have hC0 : 0 ≤ B.C0 := by linarith [B.hC0]
    have hCm_le : Cm ≤ C := le_max_left _ _
    have hh_nn : 0 ≤ probeH N := (probeH_pos (by omega : 1 < N)).le
    calc |(∫ ω, pull_probeFieldVar B X X' R (Icc a b) (S.Z j ω) ∂S.P) r -
            ∫ t in Icc a b, (B.E t (X t)) r ∂volume|
        ≤ (b - a) * (64 * B.Cf * (33 + B.C0 ^ 3) * unitBallVolumeR3 ^ 2 * R) :=
          hdiff_coord.trans hnorm_total
      _ ≤ (2 * probeH N) * (64 * B.Cf * (33 + B.C0 ^ 3) * unitBallVolumeR3 ^ 2 * R) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = (128 * B.Cf * (33 + B.C0 ^ 3) * unitBallVolumeR3 ^ 2) * probeH N * R := by ring
      _ ≤ Cm * probeH N * R := by
          have : 128 * B.Cf * (33 + B.C0 ^ 3) * unitBallVolumeR3 ^ 2 ≤ Cm := by dsimp [Cm]; linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hh_nn) hR0.le
      _ ≤ C * probeH N * R :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCm_le hh_nn) hR0.le
  · -- Part 2: Second moment bound `O(h L)` via `pull_probeAVar_mean_and_second`.
    have hA_meas : Measurable (fun ω : Ω => pull_probeAVar B X X' R (Icc a b) (S.Z j ω)) := by
      simpa [Function.comp_def] using
        (pull_measurable_probeAVar B X X' R hX hX').comp (S.hZ_meas j)
    have hA_bound : ∀ ω : Ω, ‖pull_probeAVar B X X' R (Icc a b) (S.Z j ω)‖ ≤ (b - a) * (2 / R) ^ 2 :=
      fun ω => pull_norm_probeAVar_le S X X' j R hR0 hsub hab hX hX' ω
    have hA2_int : Integrable (fun ω : Ω => (pull_probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2) S.P := by
      refine Integrable.of_bound (hA_meas.pow_const 2).aestronglyMeasurable
        (((b - a) * (2 / R) ^ 2) ^ 2) ?_
      filter_upwards with ω
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hA_bound ω) 2
    have hsq_le : ∀ ω : Ω,
        ((pull_probeFieldVar B X X' R (Icc a b) (S.Z j ω)) r) ^ 2 ≤
          (pull_probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 := by
      intro ω
      have h1 : |(pull_probeFieldVar B X X' R (Icc a b) (S.Z j ω)) r| ≤
          ‖pull_probeFieldVar B X X' R (Icc a b) (S.Z j ω)‖ := PiLp.norm_apply_le _ r
      have h2 := h1.trans (pull_norm_probeFieldVar_le_probeAVar S X X' j R hR0 hR1 hsub hX hX' ω)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hmono : (∫ ω, ((pull_probeFieldVar B X X' R (Icc a b) (S.Z j ω)) r) ^ 2 ∂S.P) ≤
        ∫ ω, (pull_probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hA2_int
        (Filter.Eventually.of_forall hsq_le)
    have hCA_le : CA ≤ C := le_max_right _ _
    have hh_nn : 0 ≤ probeH N := (probeH_pos (by omega : 1 < N)).le
    have hL_nn : 0 ≤ probeLog N := (probeLog_pos (by omega : 1 < N)).le
    calc (∫ ω, ((pull_probeFieldVar B X X' R (Icc a b) (S.Z j ω)) r) ^ 2 ∂S.P)
        ≤ ∫ ω, (pull_probeAVar B X X' R (Icc a b) (S.Z j ω)) ^ 2 ∂S.P := hmono
      _ ≤ CA * probeH N * probeLog N := hA.2
      _ ≤ C * probeH N * probeLog N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA_le hh_nn) hL_nn

/-- The absolute value integrals for the wider domain in the grid event. -/
noncomputable def halfIntegral (X V Y U : ℝ → R3) (R : ℝ) (J : Set ℝ) (ν : ℕ) : ℝ :=
  probeRawIntegral X Y (J ∩ {t | probeD R V U t / 2 ≤ probeR X Y t}) ν

/-- Grid bounds use 20d for hits, d/2 for the absolute integrals and d
for the signed integral. -/
noncomputable def pull_probeIntervalBounds (B : NewtonBackground) {N : ℕ}
    (X X' : ℝ → R3) (Y U : Fin N → ℝ → R3) (R C : ℝ) (J' : Set ℝ) : Prop :=
  ((probeHits20 X X' Y U R J').card : ℝ) ≤ C * (N : ℝ) * R ^ 2 * probeH N ∧
    (N : ℝ)⁻¹ * (∑ j : Fin N,
        halfIntegral X X' (Y j) (U j) R J' 2) ≤ C * probeH N ∧
    (N : ℝ)⁻¹ * (∑ j : Fin N,
        halfIntegral X X' (Y j) (U j) R J' 3) ≤
        C * probeLog N * probeH N ∧
    ‖(N : ℝ)⁻¹ • (∑ j : Fin N,
          pullIntegral X X' (Y j) (U j) R J') -
        ∫ t in J', B.E t (X t)‖ ≤ C * R * probeLog N * probeH N

end NewtonI
