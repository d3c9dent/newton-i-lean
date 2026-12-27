import CoulombR3.Section1.Probe

set_option linter.style.haveILetI false

/-!
# Section 1.4: initial separation of the exact system

This file formalizes the final probability statement of Proposition `p:bulk`
(Section 1.4, *A comparison on prefixes of the exact system*): for a sample of `N`
independent initial phase points with law `phaseDensity (B.f 0)`, the probability that
two initial positions are closer than `1 / N` is `O(1 / N)`.

The proof is a direct union bound.  The only input from the background is the bound
`f 0 ≤ Cf` and the support `‖x‖ + ‖v‖ ≤ C0` of `f 0`.  For a single characteristic, the
spatial marginal of `phaseDensity (B.f 0)` is bounded by
`Cf * volume {v | ‖v‖ ≤ C0} * volume A`; consequently, for two distinct indices `i ≠ j`,
the probability that their positions are within `r` is at most
`Cf * volume {v | ‖v‖ ≤ C0} * volume (ball 0 r) = O(r ^ 3)`.  Summing over the `N ^ 2`
ordered pairs gives `O(N ^ 2 * N ^ (-3)) = O(1 / N)`.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

namespace CoulombR3
namespace Section1

universe u

/-- The Lebesgue volume of the ball of radius `C0`, the velocity support of `f 0`. -/
noncomputable def velocitySupportVolume (B : VlasovBackground) : ℝ :=
  (volume (Metric.closedBall (0 : R3) B.C0)).toReal

/-- The bound on the mass of a spatial marginal of `phaseDensity (B.f 0)`:
`Cf` times the volume of the velocity support. -/
noncomputable def spatialMarginalBound (B : VlasovBackground) : ℝ :=
  B.Cf * velocitySupportVolume B

/-- The constant in the pair position estimate
`P{‖X_i - X_j‖ < r} ≤ pairPositionBound B * r ^ 3`. -/
noncomputable def pairPositionBound (B : VlasovBackground) : ℝ :=
  spatialMarginalBound B * (Real.pi * 4 / 3)

/-- An explicit `O(1 / N)` constant for the initial-separation failure probability. -/
noncomputable def initialSeparationBound (B : VlasovBackground) : ℝ :=
  pairPositionBound B + 1

lemma velocitySupportVolume_nonneg (B : VlasovBackground) :
    0 ≤ velocitySupportVolume B :=
  ENNReal.toReal_nonneg

lemma spatialMarginalBound_nonneg (B : VlasovBackground) :
    0 ≤ spatialMarginalBound B := by
  unfold spatialMarginalBound
  exact mul_nonneg B.hCf.le (velocitySupportVolume_nonneg B)

lemma pairPositionBound_nonneg (B : VlasovBackground) :
    0 ≤ pairPositionBound B := by
  unfold pairPositionBound
  exact mul_nonneg (spatialMarginalBound_nonneg B) (by positivity)

lemma initialSeparationBound_pos (B : VlasovBackground) :
    0 < initialSeparationBound B := by
  unfold initialSeparationBound
  linarith [pairPositionBound_nonneg B]

/-- The spatial marginal of `phaseDensity (B.f t)` is bounded by `Cf` times the volume
of the velocity support times the Lebesgue measure of the spatial set. -/
lemma phaseDensity_marginal_le (B : VlasovBackground) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) B.T) {A : Set R3} (hA : MeasurableSet A) :
    phaseDensity (B.f t) (A ×ˢ (univ : Set R3)) ≤
      ENNReal.ofReal (spatialMarginalBound B) * volume A := by
  let K : Set PhasePoint := {z | ‖z.1‖ + ‖z.2‖ ≤ B.C0}
  have hKmeas : MeasurableSet K := by
    have h : Measurable (fun z : PhasePoint => ‖z.1‖ + ‖z.2‖) :=
      (measurable_fst.norm).add measurable_snd.norm
    exact measurableSet_le h measurable_const
  -- `f t` vanishes off the compact phase-space support `K`.
  have hzero : phaseDensity (B.f t) Kᶜ = 0 := by
    rw [phaseDensity, withDensity_apply _ hKmeas.compl]
    have hcongr : ∫⁻ z in Kᶜ, ENNReal.ofReal (B.f t z) ∂volume =
        ∫⁻ z in Kᶜ, (0 : ℝ≥0∞) ∂volume := by
      apply setLIntegral_congr_fun hKmeas.compl
      intro z hz
      have hf0 : B.f t z = 0 := by
        by_contra hne
        exact hz (B.hf_support t ht z hne)
      simp [hf0]
    rw [hcongr]
    simp
  have hnull : phaseDensity (B.f t) ((A ×ˢ (univ : Set R3)) \ K) = 0 :=
    measure_mono_null (fun z hz => hz.2) hzero
  have hdiff : (A ×ˢ (univ : Set R3)) \ ((A ×ˢ (univ : Set R3)) ∩ K) =
      (A ×ˢ (univ : Set R3)) \ K := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have heq : phaseDensity (B.f t) ((A ×ˢ (univ : Set R3)) ∩ K) =
      phaseDensity (B.f t) (A ×ˢ (univ : Set R3)) := by
    refine measure_eq_measure_of_null_sdiff (s := (A ×ˢ (univ : Set R3)) ∩ K)
      (t := A ×ˢ (univ : Set R3)) ?_ ?_
    · intro z hz
      exact hz.1
    · rw [hdiff]
      exact hnull
  have hmeasInter : MeasurableSet ((A ×ˢ (univ : Set R3)) ∩ K) :=
    (hA.prod MeasurableSet.univ).inter hKmeas
  have hKinter : (A ×ˢ (univ : Set R3)) ∩ K ⊆
      A ×ˢ Metric.closedBall (0 : R3) B.C0 := by
    rintro z ⟨⟨hzA, -⟩, hzK⟩
    refine ⟨hzA, ?_⟩
    have hnorm : ‖z.2‖ ≤ B.C0 := by
      change ‖z.1‖ + ‖z.2‖ ≤ B.C0 at hzK
      have h1 : 0 ≤ ‖z.1‖ := norm_nonneg _
      linarith
    simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm
  have hvol_ne_top : volume (Metric.closedBall (0 : R3) B.C0) ≠ ⊤ := by
    rw [EuclideanSpace.volume_closedBall_fin_three]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have hvol_real : volume (Metric.closedBall (0 : R3) B.C0) =
      ENNReal.ofReal (velocitySupportVolume B) := by
    unfold velocitySupportVolume
    exact (ENNReal.ofReal_toReal hvol_ne_top).symm
  calc
    phaseDensity (B.f t) (A ×ˢ (univ : Set R3))
        = phaseDensity (B.f t) ((A ×ˢ (univ : Set R3)) ∩ K) := heq.symm
    _ ≤ ENNReal.ofReal B.Cf * volume ((A ×ˢ (univ : Set R3)) ∩ K) :=
        CharacteristicSample.phaseDensity_apply_le B ht hmeasInter
    _ ≤ ENNReal.ofReal B.Cf *
          volume (A ×ˢ Metric.closedBall (0 : R3) B.C0) := by
        gcongr
    _ = ENNReal.ofReal B.Cf *
          (volume A * volume (Metric.closedBall (0 : R3) B.C0)) := by
        rw [MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod]
    _ = ENNReal.ofReal (spatialMarginalBound B) * volume A := by
        rw [hvol_real]
        unfold spatialMarginalBound
        rw [mul_comm (volume A) (ENNReal.ofReal (velocitySupportVolume B))]
        rw [← mul_assoc]
        rw [← ENNReal.ofReal_mul B.hCf.le]

/-- For two distinct indices `i ≠ j`, the probability that their initial positions are
within distance `r` is at most `pairPositionBound B * r ^ 3`. -/
lemma initial_position_pair_le (B : VlasovBackground) {N : ℕ} {Ω : Type u}
    [MeasurableSpace Ω] (S : CharacteristicSample B N Ω) {i j : Fin N} (hij : i ≠ j)
    {r : ℝ} (hr : 0 ≤ r) :
    S.P.real {ω | ‖(S.Z i ω).1 - (S.Z j ω).1‖ < r} ≤
      pairPositionBound B * r ^ 3 := by
  let μ : Measure PhasePoint := phaseDensity (B.f 0)
  let ν : Measure R3 := Measure.map (Prod.fst : PhasePoint → R3) μ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) B.T := ⟨le_rfl, B.hT.le⟩
  haveI hμprob : IsProbabilityMeasure μ := B.hf_prob 0 h0
  haveI hνprob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hμprob
  haveI hPfin : IsFiniteMeasure S.P := ⟨by
    rw [S.hP.measure_univ]
    exact ENNReal.one_lt_top⟩
  -- Independence of the two initial positions.
  have hind : IndepFun (fun ω : Ω => (S.Z i ω).1) (fun ω : Ω => (S.Z j ω).1) S.P := by
    have h := S.hZ_iIndep.indepFun hij
    simpa [Function.comp_def] using h.comp measurable_fst measurable_fst
  have hmi : Measurable (fun ω : Ω => (S.Z i ω).1) :=
    measurable_fst.comp (S.hZ_meas i)
  have hmj : Measurable (fun ω : Ω => (S.Z j ω).1) :=
    measurable_fst.comp (S.hZ_meas j)
  have hXi_law : Measure.map (fun ω : Ω => (S.Z i ω).1) S.P = ν := by
    change Measure.map (Prod.fst ∘ S.Z i) S.P = Measure.map Prod.fst μ
    rw [← Measure.map_map measurable_fst (S.hZ_meas i), S.hZ_law i]
  have hXj_law : Measure.map (fun ω : Ω => (S.Z j ω).1) S.P = ν := by
    change Measure.map (Prod.fst ∘ S.Z j) S.P = Measure.map Prod.fst μ
    rw [← Measure.map_map measurable_fst (S.hZ_meas j), S.hZ_law j]
  have hpair_law :
      Measure.map (fun ω : Ω => ((S.Z i ω).1, (S.Z j ω).1)) S.P = ν.prod ν := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map
      hmi.aemeasurable hmj.aemeasurable).mp hind
    rwa [hXi_law, hXj_law] at h
  -- The event is the preimage of `Bset` under the pair of positions.
  let Bset : Set (R3 × R3) := {p | ‖p.1 - p.2‖ < r}
  let E : Set Ω := {ω | ‖(S.Z i ω).1 - (S.Z j ω).1‖ < r}
  have hcont : Continuous (fun p : R3 × R3 => ‖p.1 - p.2‖) :=
    (continuous_fst.sub continuous_snd).norm
  have hBmeas : MeasurableSet Bset := by
    have h : MeasurableSet {p : R3 × R3 | ‖p.1 - p.2‖ < r} :=
      measurableSet_lt hcont.measurable measurable_const
    simpa [Bset] using h
  have hpair_meas : Measurable (fun ω : Ω => ((S.Z i ω).1, (S.Z j ω).1)) :=
    hmi.prodMk hmj
  have hEmeas : MeasurableSet E := by
    have h := hBmeas.preimage hpair_meas
    simpa [E, Bset] using h
  have hmapE : S.P E =
      (Measure.map (fun ω : Ω => ((S.Z i ω).1, (S.Z j ω).1)) S.P) Bset := by
    rw [Measure.map_apply hpair_meas hBmeas]
    simp [E, Bset]
  have hrealE : S.P.real E = (ν.prod ν).real Bset := by
    rw [measureReal_def, measureReal_def, hmapE, hpair_law]
  -- The spatial marginal of `ν`.
  have hmarginal : ∀ A : Set R3, MeasurableSet A →
      ν A ≤ ENNReal.ofReal (spatialMarginalBound B) * volume A := by
    intro A hA
    change Measure.map (Prod.fst : PhasePoint → R3) μ A ≤ _
    rw [Measure.map_apply measurable_fst hA]
    have hpre : (Prod.fst : PhasePoint → R3) ⁻¹' A = A ×ˢ (univ : Set R3) := by
      ext z
      simp
    rw [hpre]
    exact phaseDensity_marginal_le B h0 hA
  let c : ℝ≥0∞ :=
    ENNReal.ofReal (spatialMarginalBound B) * ENNReal.ofReal (Real.pi * 4 / 3)
  have hinner : ∀ x : R3, ν (Prod.mk x ⁻¹' Bset) ≤ c * ENNReal.ofReal r ^ 3 := by
    intro x
    have hball : Prod.mk x ⁻¹' Bset = Metric.ball x r := by
      ext y
      simp [Bset, Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    rw [hball]
    calc
      ν (Metric.ball x r)
          ≤ ENNReal.ofReal (spatialMarginalBound B) * volume (Metric.ball x r) :=
        hmarginal _ measurableSet_ball
      _ = ENNReal.ofReal (spatialMarginalBound B) *
            (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
        rw [EuclideanSpace.volume_ball_fin_three]
      _ = c * ENNReal.ofReal r ^ 3 := by
        unfold c
        rw [mul_comm (ENNReal.ofReal r ^ 3) (ENNReal.ofReal (Real.pi * 4 / 3))]
        rw [← mul_assoc]
  have hprod_bound : (ν.prod ν) Bset ≤ c * ENNReal.ofReal r ^ 3 := by
    rw [Measure.prod_apply hBmeas]
    calc
      ∫⁻ x, ν (Prod.mk x ⁻¹' Bset) ∂ν
          ≤ ∫⁻ x, c * ENNReal.ofReal r ^ 3 ∂ν := lintegral_mono hinner
      _ = c * ENNReal.ofReal r ^ 3 := by
        rw [lintegral_const, measure_univ, mul_one]
  have hfin : c * ENNReal.ofReal r ^ 3 ≠ ⊤ := by
    unfold c
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  calc
    S.P.real E = (ν.prod ν).real Bset := hrealE
    _ = ((ν.prod ν) Bset).toReal := measureReal_def _ _
    _ ≤ (c * ENNReal.ofReal r ^ 3).toReal := ENNReal.toReal_mono hfin hprod_bound
    _ = pairPositionBound B * r ^ 3 := by
      unfold c pairPositionBound spatialMarginalBound
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (mul_nonneg B.hCf.le (velocitySupportVolume_nonneg B)),
        ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ Real.pi * 4 / 3),
        ENNReal.toReal_ofReal hr]


/-- **Final probability statement of Proposition `p:bulk`.**

For every `N ≥ 1`, every `VlasovBackground` `B`, and every sample `S` of `N`
independent initial phase points with law `phaseDensity (B.f 0)`, the probability that
two initial positions are closer than `1 / N` is at most
`initialSeparationBound B / N`. -/
theorem initialSeparation_probability_le (B : VlasovBackground) {N : ℕ} (hN : 1 ≤ N)
    {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω) :
    S.P.real {ω | ∃ i j : Fin N, i ≠ j ∧
      ‖(S.Z i ω).1 - (S.Z j ω).1‖ < (1 : ℝ) / (N : ℝ)} ≤
      initialSeparationBound B / (N : ℝ) := by
  let K : ℝ := pairPositionBound B
  have hKnonneg : 0 ≤ K := pairPositionBound_nonneg B
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let F : Fin N × Fin N → Set Ω := fun p =>
    {ω | p.1 ≠ p.2 ∧ ‖(S.Z p.1 ω).1 - (S.Z p.2 ω).1‖ < (1 : ℝ) / (N : ℝ)}
  let E : Set Ω := {ω | ∃ i j : Fin N, i ≠ j ∧
    ‖(S.Z i ω).1 - (S.Z j ω).1‖ < (1 : ℝ) / (N : ℝ)}
  have hE : E = ⋃ p : Fin N × Fin N, F p := by
    ext ω
    constructor
    · rintro ⟨i, j, hij, hd⟩
      exact Set.mem_iUnion.mpr ⟨(i, j), hij, hd⟩
    · intro h
      rcases Set.mem_iUnion.mp h with ⟨p, hp⟩
      exact ⟨p.1, p.2, hp.1, hp.2⟩
  have hterm : ∀ p : Fin N × Fin N, S.P.real (F p) ≤ K / (N : ℝ) ^ 3 := by
    intro p
    by_cases hp : p.1 = p.2
    · have hEmpty : F p = ∅ := by
        ext ω
        simp [F, hp]
      rw [hEmpty, measureReal_empty]
      exact div_nonneg hKnonneg (pow_nonneg hNpos.le 3)
    · have hEq : F p =
          {ω | ‖(S.Z p.1 ω).1 - (S.Z p.2 ω).1‖ < (1 : ℝ) / (N : ℝ)} := by
        ext ω
        simp [F, hp]
      rw [hEq]
      have hpair := initial_position_pair_le B S hp
        (r := (1 : ℝ) / (N : ℝ)) (by positivity)
      calc
        S.P.real {ω | ‖(S.Z p.1 ω).1 - (S.Z p.2 ω).1‖ < (1 : ℝ) / (N : ℝ)}
            ≤ K * ((1 : ℝ) / (N : ℝ)) ^ 3 := hpair
        _ = K / (N : ℝ) ^ 3 := by
          field_simp [hNpos.ne']
  calc
    S.P.real E = S.P.real (⋃ p : Fin N × Fin N, F p) := by rw [hE]
    _ ≤ ∑ p : Fin N × Fin N, S.P.real (F p) :=
        measureReal_iUnion_fintype_le F
    _ ≤ ∑ p : Fin N × Fin N, K / (N : ℝ) ^ 3 :=
        Finset.sum_le_sum fun p _ => hterm p
    _ = (N : ℝ) * (N : ℝ) * (K / (N : ℝ) ^ 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring
    _ = K / (N : ℝ) := by
        field_simp [hNpos.ne']
    _ ≤ initialSeparationBound B / (N : ℝ) := by
        apply div_le_div_of_nonneg_right _ hNpos.le
        unfold K initialSeparationBound
        linarith [pairPositionBound_nonneg B]

/-- The existence form of the final probability statement of Proposition `p:bulk`. -/
theorem proposition_bulk_initial_separation (B : VlasovBackground) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ (N : ℕ), N0 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω),
        S.P.real {ω | ∃ i j : Fin N, i ≠ j ∧
          ‖(S.Z i ω).1 - (S.Z j ω).1‖ < (1 : ℝ) / (N : ℝ)} ≤ C / (N : ℝ) := by
  refine ⟨initialSeparationBound B, initialSeparationBound_pos B, 1, ?_⟩
  intro N hN Ω _ S
  exact initialSeparation_probability_le B hN S


end Section1
end CoulombR3
