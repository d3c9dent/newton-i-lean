import NewtonI.Fan.Sampling

/-! Newton-I §3.5. Adapted from the Fan proofs in CoulombR3.Section2.
The new tests use Newtonian characteristics, with the shared FanWalk and FanCandidate. -/
open Set MeasureTheory ProbabilityTheory NewtonI
open scoped BigOperators Classical ENNReal
namespace CoulombR3.Section2
open CoulombR3.Section1
set_option maxHeartbeats 3600000
set_option maxRecDepth 4200

def pull_fanScaleHit (B : NewtonBackground) (X V : ℝ → R3) (s b Q D : ℝ) :
    Set PhasePoint :=
  {z | ∃ t ∈ Icc 0 s, ‖X t - (B.Φ t z).1‖ ≤ D * (b / Q) ∧
    ‖V t - (B.Φ t z).2‖ ≤ D * Q}

/-- The encounter test with its second path given by an initial phase point. -/
noncomputable def pull_fanEdgeTest (B : NewtonBackground) (X V : ℝ → R3)
    (s b Q C : ℝ) (z : PhasePoint) : ℝ≥0∞ :=
  WTest (Icc 0 s) C (b / Q) Q X V (fun t => (B.Φ t z).1) (fun t => (B.Φ t z).2)

private theorem fan_phase_position_increment (B : NewtonBackground) (z : PhasePoint)
    {t u : ℝ} (ht : t ∈ Icc 0 B.T) (hu : u ∈ Icc 0 B.T) :
    (B.Φ u z).1 - (B.Φ t z).1 = ∫ v in t..u, (B.Φ v z).2 := by
  have hI (a b : ℝ) (ha : a ∈ Icc 0 B.T) (hb : b ∈ Icc 0 B.T) :
      IntervalIntegrable (fun v => (B.Φ v z).2) volume a b :=
    ((B.hΦ_cont_vel z).mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hI 0 t ⟨le_rfl, B.hT.le⟩ ht) (hI t u ht hu)
  rw [← B.hΦ_ode_pos t ht z, ← B.hΦ_ode_pos u hu z] at h
  rw [eq_sub_of_add_eq' h]
  abel

private theorem fan_phase_velocity_increment (B : NewtonBackground) (z : PhasePoint)
    {t u : ℝ} (ht : t ∈ Icc 0 B.T) (hu : u ∈ Icc 0 B.T) :
    ‖(B.Φ u z).2 - (B.Φ t z).2‖ ≤ B.Emax * |u - t| := by
  have hcont : ContinuousOn (fun v => B.E v (B.Φ v z).1) (Icc 0 B.T) :=
    B.hE_cont.comp (continuousOn_id.prodMk (B.hΦ_cont_pos z)) (fun v hv => ⟨hv, trivial⟩)
  have hI (a b : ℝ) (ha : a ∈ Icc 0 B.T) (hb : b ∈ Icc 0 B.T) :
      IntervalIntegrable (fun v => B.E v (B.Φ v z).1) volume a b :=
    (hcont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hI 0 t ⟨le_rfl, B.hT.le⟩ ht) (hI t u ht hu)
  rw [← B.hΦ_ode_vel t ht z, ← B.hΦ_ode_vel u hu z] at h
  have heq : (B.Φ u z).2 - (B.Φ t z).2 = ∫ v in t..u, B.E v (B.Φ v z).1 := by
    rw [eq_sub_of_add_eq' h]
    abel
  rw [heq]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun v hv =>
    B.hE_bound v (uIcc_subset_Icc ht hu (uIoc_subset_uIcc hv)) _

set_option maxHeartbeats 1200000 in
/-- The same deterministic grid of phase balls works for every realization
of the independent point. The witness velocity constant may be smaller than
the one in the encounter test. -/
theorem pull_fan_short_cell_probability
    (B : NewtonBackground) {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (j : Fin N) (X V : ℝ → R3)
    {s b Q D H A : ℝ} (hb : 0 < b) (hQ : 0 < Q) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hs : s ≤ B.T) (hn : (n : ℝ) ≤ A / Q)
    (hV : ContinuousOn V (Icc 0 s))
    (hX : ∀ t ∈ Icc 0 s, ∀ u ∈ Icc 0 s, X u - X t = ∫ v in t..u, V v)
    (l r : Fin n → ℝ)
    (hcell : ∀ a, Icc (l a) (r a) ⊆ Icc 0 s ∧ l a ≤ r a ∧ r a - l a ≤ Q ∧
      ∀ t ∈ Icc (l a) (r a), ∀ u ∈ Icc (l a) (r a), ‖V u - V t‖ ≤ H * Q)
    (hcover : ∀ t ∈ Icc 0 s, ∃ a, t ∈ Icc (l a) (r a)) :
    let C := D + H + B.Emax
    (phaseDensity (B.f 0)).real
      (pull_fanScaleHit B X V s b Q D ∩ {z | pull_fanEdgeTest B X V s b Q (2 * C) z <
        ENNReal.ofReal ((b ^ 2)⁻¹)}) ≤
      A * (B.Cf * ((4 * Real.pi / 3) ^ 2) * (2 * C) ^ 6) * b ^ 3 / Q := by
  dsimp only
  let C := D + H + B.Emax
  have hC : 0 ≤ C := add_nonneg (add_nonneg hD hH) B.hEmax
  have hDC : D ≤ C := by dsimp [C]; linarith [B.hEmax]
  let E := fun a => pull_fanPhaseBall B X V (l a) ((2 * C) * (b / Q)) ((2 * C) * Q)
  have hsub : pull_fanScaleHit B X V s b Q D ∩ {z | pull_fanEdgeTest B X V s b Q (2 * C) z <
        ENNReal.ofReal ((b ^ 2)⁻¹)} ⊆ ⋃ a, E a := by
    rintro z ⟨⟨t, ht, hx, hv⟩, htest⟩
    obtain ⟨a, ha⟩ := hcover t ht
    obtain ⟨hsub, hlr, hwidth, hosc⟩ := hcell a
    have hsub' := hsub.trans (Icc_subset_Icc (le_refl (0 : ℝ)) hs)
    have hvel (u : ℝ) (hu : u ∈ Icc (l a) (r a)) :
        ‖(B.Φ u z).2 - (B.Φ t z).2‖ ≤ B.Emax * Q := by
      apply (fan_phase_velocity_increment B z (hsub' ha) (hsub' hu)).trans
      apply mul_le_mul_of_nonneg_left _ B.hEmax
      rw [abs_le]
      exact ⟨by linarith [hu.1, ha.2], by linarith [hu.2, ha.1]⟩
    have hrel := fan_relative_motion_of_cell (X := X) (V := V)
      (Y := fun t => (B.Φ t z).1) (U := fun t => (B.Φ t z).2) ha
      (fun t ht u hu => hX t (hsub ht) u (hsub hu))
      (fun t ht u hu => fan_phase_position_increment B z (hsub' ht) (hsub' hu))
      ((hV.mono hsub).intervalIntegrable_of_Icc hlr)
      (((B.hΦ_cont_vel z).mono hsub').intervalIntegrable_of_Icc hlr)
      hv (fun u hu => hosc t ha u hu) hvel
    have hout := fan_small_test_left_endpoint (X := X) (V := V)
      (Y := fun t => (B.Φ t z).1) (U := fun t => (B.Φ t z).2) hb hQ hC ha hsub
      (hx.trans (mul_le_mul_of_nonneg_right hDC (by positivity)))
      (fun u hu => (hrel u hu).1) (fun u hu => (hrel u hu).2) htest
    exact Set.mem_iUnion.mpr ⟨a, hout.2⟩
  have := B.hf_prob 0 ⟨le_rfl, B.hT.le⟩
  refine (measureReal_mono (h₂ := measure_ne_top _ _) hsub).trans ?_
  have he : MeasurableSet (⋃ a, E a) :=
    MeasurableSet.iUnion fun a => pull_fanPhaseBall_measurable B X V _ _ _
  have hmap := Measure.map_apply (μ := S.P) (S.hZ_meas j) he
  rw [S.hZ_law j] at hmap
  have hpre : S.Z j ⁻¹' (⋃ a, E a) = ⋃ a, {ω |
      probeR X (fun t => S.Y j t ω) (l a) ≤ (2 * C) * (b / Q) ∧
      ‖V (l a) - S.U j (l a) ω‖ ≤ (2 * C) * Q} := by
    ext ω
    simp [E, pull_fanPhaseBall, probeR, NewtonSample.Y, NewtonSample.U]
  have hreal : (phaseDensity (B.f 0)).real (⋃ a, E a) = S.P.real (S.Z j ⁻¹' (⋃ a, E a)) := by
    simp only [Measure.real, hmap]
  rw [hreal, hpre]
  have hl (a : Fin n) : l a ∈ Icc 0 B.T :=
    Icc_subset_Icc le_rfl hs ((hcell a).1 ⟨le_rfl, (hcell a).2.1⟩)
  refine (pull_fan_grid_probe_prob B S j X V l hl (by positivity : 0 ≤ (2 * C) * (b / Q))
    (by positivity : 0 ≤ (2 * C) * Q)).trans ?_
  let K := B.Cf * ((4 * Real.pi / 3) ^ 2) * (2 * C) ^ 6
  have hK : 0 ≤ K := by have := B.hCf; dsimp [K]; positivity
  have heq : B.Cf * ((4 * Real.pi / 3) ^ 2) * ((2 * C) * (b / Q)) ^ 3 * ((2 * C) * Q) ^ 3 =
      K * b ^ 3 := by
    dsimp [K]
    field_simp
  rw [heq]
  calc
    (n : ℝ) * (K * b ^ 3) ≤ (A / Q) * (K * b ^ 3) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by dsimp [K, C]; ring

theorem pull_fan_large_test_probability (B : NewtonExtended) (X V : ℝ → R3)
    (hX : Measurable X) (hV : Measurable V) {s b Q C : ℝ}
    (hs : s ≤ B.T) (hb : 0 < b) (hQ : 0 < Q) (hC : 0 < C) :
    (phaseDensity (B.f 0)).real {z | ENNReal.ofReal ((b ^ 2)⁻¹) ≤
      pull_fanEdgeTest B.toNewtonBackground X V s b Q C z} ≤
      B.Cf * unitBallVolumeR3 ^ 2 * C ^ 6 * b ^ 2 * Q ^ 2 := by
  let f := pull_fanEdgeTest B.toNewtonBackground X V s b Q C
  have hswap : Measurable (fun a : PhasePoint × ℝ => (a.2, a.1)) :=
    measurable_snd.prodMk measurable_fst
  have hf : Measurable f := fan_WTest_measurable _ _ _ _ (hX.comp measurable_snd)
    (hV.comp measurable_snd) (measurable_fst.comp (B.hΦ_joint.comp hswap))
    (measurable_snd.comp (B.hΦ_joint.comp hswap))
  have hJ : Icc (0 : ℝ) s ⊆ Icc (-B.Tbar) B.T :=
    Icc_subset_Icc (by linarith [B.hTbar]) hs
  have heq (z : PhasePoint) :
      f z = WTest (Icc 0 s) C (b / Q) Q X V
        (fun t => (B.Ψ 0 t z).1) (fun t => (B.Ψ 0 t z).2) := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    have ht' := Icc_subset_Icc (le_refl (0 : ℝ)) hs ht
    simp only [WIntegrand, B.hΨ_zero t ht' z]
  have hlin : ∫⁻ z, f z ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C ^ 6 * Q ^ 2) * volume (Icc 0 s) := by
    simp_rw [heq]
    exact B.lemma_2_2_Wone measurableSet_Icc hJ hC (div_pos hb hQ) hQ hX hV
  have hvol : volume (Icc (0 : ℝ) s) ≤ 1 := by
    rw [Real.volume_Icc, sub_zero, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hs.trans B.hT_le_one)
  have hmark := fan_markov_ennreal (phaseDensity (B.f 0)) hf (inv_pos.mpr (pow_pos hb 2))
  rw [inv_inv] at hmark
  have hlin' : ∫⁻ z, f z ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C ^ 6 * Q ^ 2) := by
    refine hlin.trans ?_
    exact mul_le_of_le_one_right' hvol
  have hbound := hmark.trans (mul_le_mul_of_nonneg_left hlin'
    (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (b ^ 2) from bot_le))
  rw [← ENNReal.ofReal_mul (sq_nonneg b)] at hbound
  have hnonneg : 0 ≤ b ^ 2 * (B.Cf * unitBallVolumeR3 ^ 2 * C ^ 6 * Q ^ 2) := by
    have := B.hCf
    positivity
  have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal hnonneg] at hm
  exact hm.trans_eq (by ring)
theorem pull_fan_one_edge_scale_sum_of_scales (B : NewtonExtended) {N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (S : NewtonSample B.toNewtonBackground N Ω)
    (j : Fin N) (X V : ℝ → R3) {s b D H A : ℝ}
    (hs : s ≤ B.T) (hb : 0 < b) (hb1 : b ≤ 1) (hD : 10 ≤ D) (hH : 0 ≤ H)
    (hA : 0 ≤ A) (hXm : Measurable X) (hVm : Measurable V)
    (hV : ContinuousOn V (Icc 0 s))
    (hX : ∀ t ∈ Icc 0 s, ∀ u ∈ Icc 0 s, X u - X t = ∫ v in t..u, V v)
    {ι : Type*} [Fintype ι] (Q : ι → ℝ)
    (hQ : ∀ a, Q a ∈ Icc (Real.sqrt b) 1)
    (hcover : ∀ u ∈ Icc (Real.sqrt b) 1, ∃ a, Q a / 2 < u ∧ u ≤ Q a)
    (hsumS : (∑ a, b ^ 3 / Q a) ≤ 3 * (b ^ 2 * Real.sqrt b))
    (hsumL : (∑ a, Q a ^ 2) ≤ 3)
    (hpartition : ∀ Q ∈ Icc (Real.sqrt b) 1,
      ∃ (n : ℕ) (l r : Fin n → ℝ), (n : ℝ) ≤ A / Q ∧
        (∀ a, Icc (l a) (r a) ⊆ Icc 0 s ∧ l a ≤ r a ∧ r a - l a ≤ Q ∧
          ∀ t ∈ Icc (l a) (r a), ∀ u ∈ Icc (l a) (r a), ‖V u - V t‖ ≤ H * Q) ∧
        ∀ t ∈ Icc 0 s, ∃ a, t ∈ Icc (l a) (r a)) :
    let C := 2 * (D + H + B.Emax)
      let short := ⋃ a, pull_fanScaleHit B.toNewtonBackground X V s b (Q a) D ∩
        {z | pull_fanEdgeTest B.toNewtonBackground X V s b (Q a) C z < ENNReal.ofReal ((b ^ 2)⁻¹)}
      let large := ⋃ a, {z | ENNReal.ofReal ((b ^ 2)⁻¹) ≤
        pull_fanEdgeTest B.toNewtonBackground X V s b (Q a) C z}
      (phaseDensity (B.f 0)).real short ≤
        3 * A * (B.Cf * ((4 * Real.pi / 3) ^ 2) * C ^ 6) * b ^ 2 * Real.sqrt b ∧
      (phaseDensity (B.f 0)).real large ≤
        3 * (B.Cf * unitBallVolumeR3 ^ 2 * C ^ 6) * b ^ 2 ∧
      ∀ z, (∃ t ∈ Icc 0 s, ‖V t - (B.Φ t z).2‖ ≤ D ∧
          fanHitScore b (X t, V t) (B.Φ t z) < 5 * b) → z ∈ short ∪ large := by
  dsimp only
  let C := 2 * (D + H + B.Emax)
  let Ks := A * (B.Cf * ((4 * Real.pi / 3) ^ 2) * C ^ 6)
  let Kl := B.Cf * unitBallVolumeR3 ^ 2 * C ^ 6
  have hC : 0 < C := by dsimp [C]; linarith [B.hEmax]
  have hKs : 0 ≤ Ks := by have := B.hCf; dsimp [Ks]; positivity
  have hKl : 0 ≤ Kl := by have := B.hCf; dsimp [Kl]; positivity
  have hQpos (a) : 0 < Q a := (Real.sqrt_pos.mpr hb).trans_le (hQ a).1
  let μ := phaseDensity (B.f 0)
  have : IsProbabilityMeasure μ := B.hf_prob 0 ⟨le_rfl, B.hT.le⟩
  let E (a) := pull_fanScaleHit B.toNewtonBackground X V s b (Q a) D ∩
    {z | pull_fanEdgeTest B.toNewtonBackground X V s b (Q a) C z < ENNReal.ofReal ((b ^ 2)⁻¹)}
  let F (a) := {z | ENNReal.ofReal ((b ^ 2)⁻¹) ≤
    pull_fanEdgeTest B.toNewtonBackground X V s b (Q a) C z}
  refine ⟨?_, ?_, ?_⟩
  · change μ.real (⋃ a, E a) ≤ _
    have hS (a) : μ.real (E a) ≤ Ks * (b ^ 3 / Q a) := by
      obtain ⟨m, l, r, hcnt, hcell, hcov⟩ := hpartition (Q a) (hQ a)
      have ht := pull_fan_short_cell_probability B.toNewtonBackground S j X V hb (hQpos a)
        (by linarith : 0 ≤ D) hH hs hcnt hV hX l r hcell hcov
      exact ht.trans_eq (by dsimp [Ks, C]; ring)
    calc
      _ ≤ ∑ a, μ.real (E a) := measureReal_iUnion_fintype_le E
      _ ≤ ∑ a, Ks * (b ^ 3 / Q a) := Finset.sum_le_sum fun a _ => hS a
      _ = Ks * (∑ a, b ^ 3 / Q a) := (Finset.mul_sum ..).symm
      _ ≤ Ks * (3 * (b ^ 2 * Real.sqrt b)) := mul_le_mul_of_nonneg_left hsumS hKs
      _ = _ := by dsimp [Ks, C]; ring
  · change μ.real (⋃ a, F a) ≤ _
    have hL (a) : μ.real (F a) ≤ (Kl * b ^ 2) * Q a ^ 2 :=
      pull_fan_large_test_probability B X V hXm hVm hs hb (hQpos a) hC
    calc
      _ ≤ ∑ a, μ.real (F a) := measureReal_iUnion_fintype_le F
      _ ≤ ∑ a, (Kl * b ^ 2) * Q a ^ 2 := Finset.sum_le_sum fun a _ => hL a
      _ = (Kl * b ^ 2) * ∑ a, Q a ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ (Kl * b ^ 2) * 3 := mul_le_mul_of_nonneg_left hsumL (by positivity)
      _ = _ := by dsimp [Kl, C]; ring
  · rintro z ⟨t, ht, hv, hh⟩
    let U := min 1 (max (Real.sqrt b) ‖V t - (B.Φ t z).2‖)
    have hU : U ∈ Icc (Real.sqrt b) 1 :=
      ⟨le_min (by simpa using Real.sqrt_le_sqrt hb1) (le_max_left ..), min_le_left ..⟩
    obtain ⟨a, hlo, hhi⟩ := hcover U hU
    have hit := fan_hitScore_to_scale (z := (X t, V t)) (w := B.Φ t z)
      (b := b) (D := D) (hQpos a) (max_le hD hv) hlo hhi hh
    rcases lt_or_ge (pull_fanEdgeTest B.toNewtonBackground X V s b (Q a) C z)
        (ENNReal.ofReal ((b ^ 2)⁻¹)) with hsmall | hlarge
    · exact Or.inl (mem_iUnion.mpr ⟨a, ⟨⟨t, ht, hit⟩, hsmall⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨a, hlarge⟩)

end CoulombR3.Section2
