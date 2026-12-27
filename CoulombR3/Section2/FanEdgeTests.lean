import CoulombR3.Section2.FanDirectory

/-! The one-edge short-cell estimate and the large-test first moment for
the same encounter test on a closed prefix. -/

open Set MeasureTheory
open scoped BigOperators Classical ENNReal

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- A hit at a prescribed position and velocity scale. -/
def fanScaleHit (B : VlasovBackground) (X V : ℝ → R3) (s b Q D : ℝ) :
    Set PhasePoint :=
  {z | ∃ t ∈ Icc 0 s, ‖X t - (B.Φ t z).1‖ ≤ D * (b / Q) ∧
    ‖V t - (B.Φ t z).2‖ ≤ D * Q}

/-- The encounter test with its second path given by an initial phase point. -/
noncomputable def fanEdgeTest (B : VlasovBackground) (X V : ℝ → R3)
    (s b Q C : ℝ) (z : PhasePoint) : ℝ≥0∞ :=
  WTest (Icc 0 s) C (b / Q) Q X V (fun t => (B.Φ t z).1) (fun t => (B.Φ t z).2)

private theorem fan_phase_position_increment (B : VlasovBackground) (z : PhasePoint)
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

private theorem fan_phase_velocity_increment (B : VlasovBackground) (z : PhasePoint)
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
theorem fan_short_cell_probability
    (B : VlasovBackground) {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (j : Fin N) (X V : ℝ → R3)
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
      (fanScaleHit B X V s b Q D ∩ {z | fanEdgeTest B X V s b Q (2 * C) z <
        ENNReal.ofReal ((b ^ 2)⁻¹)}) ≤
      A * (B.Cf * ((4 * Real.pi / 3) ^ 2) * (2 * C) ^ 6) * b ^ 3 / Q := by
  dsimp only
  let C := D + H + B.Emax
  have hC : 0 ≤ C := add_nonneg (add_nonneg hD hH) B.hEmax
  have hDC : D ≤ C := by dsimp [C]; linarith [B.hEmax]
  let E := fun a => fanPhaseBall B X V (l a) ((2 * C) * (b / Q)) ((2 * C) * Q)
  have hsub : fanScaleHit B X V s b Q D ∩ {z | fanEdgeTest B X V s b Q (2 * C) z <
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
    MeasurableSet.iUnion fun a => fanPhaseBall_measurable B X V _ _ _
  have hmap := Measure.map_apply (μ := S.P) (S.hZ_meas j) he
  rw [S.hZ_law j] at hmap
  have hpre : S.Z j ⁻¹' (⋃ a, E a) = ⋃ a, {ω |
      probeR X (fun t => S.Y j t ω) (l a) ≤ (2 * C) * (b / Q) ∧
      ‖V (l a) - S.U j (l a) ω‖ ≤ (2 * C) * Q} := by
    ext ω
    simp [E, fanPhaseBall, probeR, CharacteristicSample.Y, CharacteristicSample.U]
  have hreal : (phaseDensity (B.f 0)).real (⋃ a, E a) = S.P.real (S.Z j ⁻¹' (⋃ a, E a)) := by
    simp only [Measure.real, hmap]
  rw [hreal, hpre]
  have hl (a : Fin n) : l a ∈ Icc 0 B.T :=
    Icc_subset_Icc le_rfl hs ((hcell a).1 ⟨le_rfl, (hcell a).2.1⟩)
  refine (fan_grid_probe_prob B S j X V l hl (by positivity : 0 ≤ (2 * C) * (b / Q))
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


/-- Joint measurability of a test whose two input trajectories depend on
parameters. This permits both the single-edge Markov bound and product laws. -/
theorem fan_WTest_measurable {α : Type*} [MeasurableSpace α]
    (J : Set ℝ) (C p Q : ℝ) {X V Y U : α → ℝ → R3}
    (hX : Measurable (fun a : α × ℝ => X a.1 a.2))
    (hV : Measurable (fun a : α × ℝ => V a.1 a.2))
    (hY : Measurable (fun a : α × ℝ => Y a.1 a.2))
    (hU : Measurable (fun a : α × ℝ => U a.1 a.2)) :
    Measurable (fun a => WTest J C p Q (X a) (V a) (Y a) (U a)) := by
  have hm : Measurable (fun a : α × ℝ => WIntegrand C p Q (X a.1) (V a.1) (Y a.1) (U a.1) a.2) :=
    measurable_const.ite
      ((measurableSet_le (hX.sub hY).norm measurable_const).inter
        (measurableSet_le (hV.sub hU).norm measurable_const)) measurable_const
  exact hm.lintegral_prod_right'

/-- Large tests for one independent point are controlled by the first
moment of the test on the entire prefix. -/
theorem fan_large_test_probability (B : ExtendedBackground) (X V : ℝ → R3)
    (hX : Measurable X) (hV : Measurable V) {s b Q C : ℝ}
    (hs : s ≤ B.T) (hb : 0 < b) (hQ : 0 < Q) (hC : 0 < C) :
    (phaseDensity (B.f 0)).real {z | ENNReal.ofReal ((b ^ 2)⁻¹) ≤
      fanEdgeTest B.toVlasovBackground X V s b Q C z} ≤
      B.Cf * unitBallVolumeR3 ^ 2 * C ^ 6 * b ^ 2 * Q ^ 2 := by
  let f := fanEdgeTest B.toVlasovBackground X V s b Q C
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

/-- The deterministic partition for a net representative is supplied by
its corrected acceleration bound and the net's perturbation bound. -/
theorem FanEndpointPair.time_cells {B : VlasovBackground} {e : FanEndpointPair}
    {b0 N Q : ℝ} (h0 : 0 ≤ e.time)
    (he : IsNetGroup B.E B.L0 B.C0 B.Emax b0 N e.time e.group.cls e.group)
    (hQ : 0 < Q) (hQ1 : Q ≤ 1) (hbQ : b0 ≤ Q)
    {kmax : ℕ} (hk : e.size ≤ kmax) (i : Fin e.size) :
    ∃ (n : ℕ) (l r : Fin n → ℝ),
      (n : ℝ) ≤ (e.time + TestGroup.gmConst kmax 1 B.C0 B.Emax + 1) / Q ∧
      (∀ a, Icc (l a) (r a) ⊆ Icc 0 e.time ∧ l a ≤ r a ∧ r a - l a ≤ Q ∧
        ∀ t ∈ Icc (l a) (r a), ∀ u ∈ Icc (l a) (r a),
          ‖e.group.v i u - e.group.v i t‖ ≤ 3 * Q) ∧
      ∀ t ∈ Icc 0 e.time, ∃ a, t ∈ Icc (l a) (r a) := by
  obtain ⟨_, ht, _, hC, hE, hG, _, _, hg⟩ := he
  have hJ : e.group.J = Icc 0 e.time := by rw [GroupSystem.J, e.group.ht₀, ht]
  have hi := e.group.uDeriv_intervalIntegrable i
  have hv := e.group.hv_eq i
  have hu := e.group.hu_int i
  have hM := (e.group.apriori_bounds hk).2.1 i
  rw [e.group.ht₀, ht] at hi hv hu hM
  rw [hG, hC, hE] at hM
  exact fan_corrected_velocity_partition h0 hQ hQ1 hi hu hv
    (fun t ht => (hg i t (hJ.symm ▸ ht)).trans hbQ) hM


/-- The speed scales are the dyadic progression from `√b`, capped by an
additional scale at one. The cap covers witnesses whose speed is clipped. -/
theorem fan_edge_dyadic_scales {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ (n : ℕ) (Q : Option (Fin n) → ℝ),
      n = ⌊Real.logb 2 (1 / Real.sqrt b)⌋₊ + 1 ∧
      (∀ a, Q a ∈ Icc (Real.sqrt b) 1) ∧
      (∀ u ∈ Icc (Real.sqrt b) 1, ∃ a, Q a / 2 < u ∧ u ≤ Q a) ∧
      (∑ a, b ^ 3 / Q a) ≤ 3 * (b ^ 2 * Real.sqrt b) ∧
      (∑ a, Q a ^ 2) ≤ 3 := by
  let S := Real.sqrt b
  have hS : 0 < S := Real.sqrt_pos.mpr hb
  have hS1 : S ≤ 1 := by simpa [S] using Real.sqrt_le_sqrt hb1
  let n := ⌊Real.logb 2 (1 / S)⌋₊ + 1
  let q (j : ℕ) := S * (2 : ℝ) ^ j
  let Q : Option (Fin n) → ℝ := fun a => a.elim 1 (fun j => q j.1)
  have hqlo (j : ℕ) : S ≤ q j := by
    simpa [q] using mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)) hS.le
  have hqhi (j : ℕ) (hj : j < n) : q j ≤ 1 :=
    fan_dyadic_in_range hb hS1 (n := n) rfl hj
  have hnext : 1 ≤ q n := by
    have hlog : Real.logb 2 (1 / S) < (n : ℝ) := by
      simpa [n] using Nat.lt_floor_add_one (Real.logb 2 (1 / S))
    have hh := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by positivity :
      0 < 1 / S)).mp hlog
    rw [Real.rpow_natCast] at hh
    exact (by simpa [q, mul_comm] using (div_lt_iff₀ hS).mp hh : 1 < q n).le
  refine ⟨n, Q, rfl, ?_, ?_, ?_, ?_⟩
  · rintro (_ | a)
    · exact ⟨hS1, le_rfl⟩
    · exact ⟨hqlo a.1, hqhi a.1 a.2⟩
  · intro u hu
    have hex : ∃ j : ℕ, u ≤ q j := ⟨n, hu.2.trans hnext⟩
    have hn := Nat.find_min' hex (hu.2.trans hnext)
    have huq := Nat.find_spec hex
    have hhalf : q (Nat.find hex) / 2 < u := by
      cases h : Nat.find hex with
      | zero =>
        have hq0 : q 0 = S := by simp [q]
        linarith [hu.1]
      | succ j =>
        have hj := lt_of_not_ge (Nat.find_min hex (show j < Nat.find hex by omega))
        have hqs : q (j + 1) / 2 = q j := by simp [q, pow_succ]; ring
        simpa only [h, hqs] using hj
    rcases lt_or_eq_of_le hn with hj | hj
    · exact ⟨some ⟨_, hj⟩, hhalf, huq⟩
    · have hq : 1 ≤ q (Nat.find hex) := by rw [hj]; exact hnext
      exact ⟨none, (div_le_div_of_nonneg_right hq (by norm_num)).trans_lt hhalf, hu.2⟩
  · have hsum := fan_dyadic_untested hb n
    rw [fan_rpow_five_halves hb] at hsum
    rw [Fintype.sum_option]
    change b ^ 3 / 1 + (∑ a : Fin n, b ^ 3 / q a.1) ≤ _
    rw [Fin.sum_univ_eq_sum_range (fun j => b ^ 3 / q j)]
    have hfloor : b ≤ S := by nlinarith [Real.sq_sqrt hb.le, mul_nonneg hS.le (sub_nonneg.mpr hS1)]
    have hcube : b ^ 3 ≤ b ^ 2 * S := by
      simpa [pow_succ] using mul_le_mul_of_nonneg_left hfloor (sq_nonneg b)
    have htotal := add_le_add hcube hsum
    dsimp only [q, S]
    rw [div_one]
    linarith
  · rw [Fintype.sum_option]
    change (1 : ℝ) ^ 2 + (∑ a : Fin n, q a.1 ^ 2) ≤ 3
    rw [Fin.sum_univ_eq_sum_range (fun j => q j ^ 2)]
    have hsum : ∑ j ∈ Finset.range n, q j ^ 2 ≤ ∑ j ∈ Finset.range n, q j := by
      refine Finset.sum_le_sum fun j hj => ?_
      simpa [pow_two] using mul_le_mul_of_nonneg_left (hqhi j (Finset.mem_range.mp hj))
        (hS.le.trans (hqlo j))
    have htotal := hsum.trans (fan_dyadic_Q_sum hb zero_lt_one hS1 n hqhi)
    dsimp only [q] at htotal
    linarith

/-- The strict product hit test implies a position and velocity test at the
selected scale. The velocity factor handles the clipped top bin. -/
theorem fan_hitScore_to_scale {b Q D : ℝ} {z w : PhasePoint}
    (hQ : 0 < Q) (hD : max 10 ‖z.2 - w.2‖ ≤ D)
    (hbin : Q / 2 < min 1 (max (Real.sqrt b) ‖z.2 - w.2‖))
    (hupper : min 1 (max (Real.sqrt b) ‖z.2 - w.2‖) ≤ Q)
    (hhit : fanHitScore b z w < 5 * b) :
    ‖z.1 - w.1‖ ≤ D * (b / Q) ∧ ‖z.2 - w.2‖ ≤ D * Q := by
  have hb : 0 < b := by
    have hhit' := (mul_nonneg (norm_nonneg (z.1 - w.1)) (by linarith :
      0 ≤ min 1 (max (Real.sqrt b) ‖z.2 - w.2‖))).trans_lt hhit
    linarith
  have hD10 := (le_max_left (10 : ℝ) _).trans hD
  refine ⟨?_, ?_⟩
  · have hmul := (mul_le_mul_of_nonneg_left hbin.le (norm_nonneg (z.1 - w.1))).trans_lt hhit
    have hpos : ‖z.1 - w.1‖ ≤ 10 * (b / Q) := by
      rw [← mul_div_assoc, le_div_iff₀ hQ]
      linarith
    exact hpos.trans (mul_le_mul_of_nonneg_right hD10 (by positivity))
  · by_cases hclip : max (Real.sqrt b) ‖z.2 - w.2‖ ≤ 1
    · rw [min_eq_right hclip] at hupper
      exact ((le_max_right _ _).trans hupper).trans (by nlinarith)
    · have h1 : 1 ≤ Q := by rwa [min_eq_left (le_of_not_ge hclip)] at hupper
      calc ‖z.2 - w.2‖ ≤ D := (le_max_right _ _).trans hD
        _ ≤ D * Q := by nlinarith


set_option maxHeartbeats 3000000 in
/-- Short-cell hit and large-test unions over the same scale list. -/
theorem fan_one_edge_scale_sum_of_scales (B : ExtendedBackground) {N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (S : CharacteristicSample B.toVlasovBackground N Ω)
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
      let short := ⋃ a, fanScaleHit B.toVlasovBackground X V s b (Q a) D ∩
        {z | fanEdgeTest B.toVlasovBackground X V s b (Q a) C z < ENNReal.ofReal ((b ^ 2)⁻¹)}
      let large := ⋃ a, {z | ENNReal.ofReal ((b ^ 2)⁻¹) ≤
        fanEdgeTest B.toVlasovBackground X V s b (Q a) C z}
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
  let E (a) := fanScaleHit B.toVlasovBackground X V s b (Q a) D ∩
    {z | fanEdgeTest B.toVlasovBackground X V s b (Q a) C z < ENNReal.ofReal ((b ^ 2)⁻¹)}
  let F (a) := {z | ENNReal.ofReal ((b ^ 2)⁻¹) ≤
    fanEdgeTest B.toVlasovBackground X V s b (Q a) C z}
  refine ⟨?_, ?_, ?_⟩
  · change μ.real (⋃ a, E a) ≤ _
    have hS (a) : μ.real (E a) ≤ Ks * (b ^ 3 / Q a) := by
      obtain ⟨m, l, r, hcnt, hcell, hcov⟩ := hpartition (Q a) (hQ a)
      have ht := fan_short_cell_probability B.toVlasovBackground S j X V hb (hQpos a)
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
      fan_large_test_probability B X V hXm hVm hs hb (hQpos a) hC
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
    rcases lt_or_ge (fanEdgeTest B.toVlasovBackground X V s b (Q a) C z)
        (ENNReal.ofReal ((b ^ 2)⁻¹)) with hsmall | hlarge
    · exact Or.inl (mem_iUnion.mpr ⟨a, ⟨⟨t, ht, hit⟩, hsmall⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨a, hlarge⟩)


set_option maxHeartbeats 3000000 in
/-- Short-cell hit and large-test unions over the same scale list. -/
theorem fan_one_edge_scale_sum (B : ExtendedBackground) {N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (S : CharacteristicSample B.toVlasovBackground N Ω)
    (j : Fin N) (X V : ℝ → R3) {s b D H A : ℝ}
    (hs : s ≤ B.T) (hb : 0 < b) (hb1 : b ≤ 1) (hD : 10 ≤ D) (hH : 0 ≤ H)
    (hA : 0 ≤ A) (hXm : Measurable X) (hVm : Measurable V)
    (hV : ContinuousOn V (Icc 0 s))
    (hX : ∀ t ∈ Icc 0 s, ∀ u ∈ Icc 0 s, X u - X t = ∫ v in t..u, V v)
    (hpartition : ∀ Q ∈ Icc (Real.sqrt b) 1,
      ∃ (n : ℕ) (l r : Fin n → ℝ), (n : ℝ) ≤ A / Q ∧
        (∀ a, Icc (l a) (r a) ⊆ Icc 0 s ∧ l a ≤ r a ∧ r a - l a ≤ Q ∧
          ∀ t ∈ Icc (l a) (r a), ∀ u ∈ Icc (l a) (r a), ‖V u - V t‖ ≤ H * Q) ∧
        ∀ t ∈ Icc 0 s, ∃ a, t ∈ Icc (l a) (r a)) :
    let C := 2 * (D + H + B.Emax)
    ∃ (n : ℕ) (Q : Option (Fin n) → ℝ), n = ⌊Real.logb 2 (1 / Real.sqrt b)⌋₊ + 1 ∧
      (∀ a, Q a ∈ Icc (Real.sqrt b) 1) ∧
      let short := ⋃ a, fanScaleHit B.toVlasovBackground X V s b (Q a) D ∩
        {z | fanEdgeTest B.toVlasovBackground X V s b (Q a) C z < ENNReal.ofReal ((b ^ 2)⁻¹)}
      let large := ⋃ a, {z | ENNReal.ofReal ((b ^ 2)⁻¹) ≤
        fanEdgeTest B.toVlasovBackground X V s b (Q a) C z}
      (phaseDensity (B.f 0)).real short ≤
        3 * A * (B.Cf * ((4 * Real.pi / 3) ^ 2) * C ^ 6) * b ^ 2 * Real.sqrt b ∧
      (phaseDensity (B.f 0)).real large ≤
        3 * (B.Cf * unitBallVolumeR3 ^ 2 * C ^ 6) * b ^ 2 ∧
      ∀ z, (∃ t ∈ Icc 0 s, ‖V t - (B.Φ t z).2‖ ≤ D ∧
          fanHitScore b (X t, V t) (B.Φ t z) < 5 * b) → z ∈ short ∪ large := by
  obtain ⟨n, Q, hn, hQ, hcover, hsumS, hsumL⟩ := fan_edge_dyadic_scales hb hb1
  exact ⟨n, Q, hn, hQ, fan_one_edge_scale_sum_of_scales B S j X V hs hb hb1 hD hH hA hXm hVm
    hV hX Q hQ hcover hsumS hsumL hpartition⟩

/-- Apply the short-cell estimate directly to either representative trajectory
in the endpoint directory. Only the background and the bound on the group
size enter the constant. -/
theorem FanEndpointPair.short_cell_probability
    {B : VlasovBackground} {N kmax : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (j : Fin N) (e : FanEndpointPair)
    (ht : e.time ∈ Icc 0 B.T) (hk : e.size ≤ kmax)
    (he : IsNetGroup B.E B.L0 B.C0 B.Emax (fanInner N) N e.time e.group.cls e.group)
    (i : Fin e.size) {b Q D : ℝ} (hb : 0 < b) (hD : 0 ≤ D)
    (hQ : 0 < Q) (hQ1 : Q ≤ 1) (hbQ : fanInner N ≤ Q) :
    let C := 2 * (D + 3 + B.Emax)
    (phaseDensity (B.f 0)).real
      (fanScaleHit B (e.group.x i) (e.group.v i) e.time b Q D ∩
        {z | fanEdgeTest B (e.group.x i) (e.group.v i) e.time b Q C z <
          ENNReal.ofReal ((b ^ 2)⁻¹)}) ≤
      (2 + TestGroup.gmConst kmax 1 B.C0 B.Emax) *
        (B.Cf * ((4 * Real.pi / 3) ^ 2) * C ^ 6) * b ^ 3 / Q := by
  obtain ⟨n, l, r, hn, hcell, hcover⟩ := e.time_cells ht.1 he hQ hQ1 hbQ hk i
  have hn' : (n : ℝ) ≤ (2 + TestGroup.gmConst kmax 1 B.C0 B.Emax) / Q :=
    hn.trans (div_le_div_of_nonneg_right (by linarith [ht.2.trans B.hT_le_one]) hQ.le)
  have ht₁ : e.group.t₁ = e.time := he.2.1
  have hV : ContinuousOn (e.group.v i) (Icc 0 e.time) := by
    simpa only [e.group.ht₀, ht₁] using e.group.hv_cont i
  have hX : ∀ t ∈ Icc 0 e.time, ∀ u ∈ Icc 0 e.time,
      e.group.x i u - e.group.x i t = ∫ v in t..u, e.group.v i v := by
    simpa only [e.group.ht₀, ht₁] using e.group.hx_int i
  exact fan_short_cell_probability B S j (e.group.x i) (e.group.v i) hb hQ hD
    (by norm_num : (0 : ℝ) ≤ 3) ht.2 hn' hV hX l r hcell hcover


/-- A weak hit is Borel because the score attains its minimum on the
closed prefix. This includes the singleton prefix at zero. -/
theorem fan_measurable_weak_prefix_hit {α : Type*} [MeasurableSpace α]
    {s c : ℝ} {score : α → ℝ → ℝ} (hs : 0 ≤ s)
    (hm : ∀ t, Measurable (fun a => score a t))
    (hc : ∀ a, ContinuousOn (score a) (Icc 0 s)) :
    MeasurableSet {a | ∃ t ∈ Icc 0 s, score a t ≤ c} := by
  let E (k : ℕ) := {a | ∃ t ∈ Icc 0 s, score a t < c + ((k : ℝ) + 1)⁻¹}
  have heq : {a | ∃ t ∈ Icc 0 s, score a t ≤ c} = ⋂ k, E k := by
    ext a
    rw [Set.mem_iInter]
    change (∃ t ∈ Icc 0 s, score a t ≤ c) ↔
      ∀ k : ℕ, ∃ t ∈ Icc 0 s, score a t < c + ((k : ℝ) + 1)⁻¹
    constructor
    · rintro ⟨t, ht, ht'⟩ k
      exact ⟨t, ht, ht'.trans_lt (lt_add_of_pos_right _ (by positivity))⟩
    · intro hall
      obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs) (hc a)
      refine ⟨t, ht, ?_⟩
      by_contra! hbad
      obtain ⟨k, hk⟩ := exists_nat_gt ((score a t - c)⁻¹)
      obtain ⟨u, hu, hu'⟩ := hall k
      have hpos : 0 < score a t - c := sub_pos.mpr hbad
      have hk' : (score a t - c)⁻¹ < (k : ℝ) + 1 := by linarith
      have hlt : ((k : ℝ) + 1)⁻¹ < score a t - c := by
        simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hpos) hk'
      linarith [show score a t ≤ score a u from hmin hu]
  rw [heq]
  exact MeasurableSet.iInter fun _ => measurableSet_exists_strict_prefix_hit hs hm hc

/-- Joint Borel measurability of a scale hit, including the two-characteristic
case in which the anchor is itself a sample coordinate. -/
theorem fan_measurable_scale_hit {α : Type*} [MeasurableSpace α]
    {X V Y U : α → ℝ → R3} {s b Q D : ℝ} (hs : 0 ≤ s)
    (hXm : ∀ t, Measurable (fun a => X a t)) (hVm : ∀ t, Measurable (fun a => V a t))
    (hYm : ∀ t, Measurable (fun a => Y a t)) (hUm : ∀ t, Measurable (fun a => U a t))
    (hXc : ∀ a, ContinuousOn (X a) (Icc 0 s)) (hVc : ∀ a, ContinuousOn (V a) (Icc 0 s))
    (hYc : ∀ a, ContinuousOn (Y a) (Icc 0 s)) (hUc : ∀ a, ContinuousOn (U a) (Icc 0 s)) :
    MeasurableSet {a | ∃ t ∈ Icc 0 s, ‖X a t - Y a t‖ ≤ D * (b / Q) ∧
      ‖V a t - U a t‖ ≤ D * Q} := by
  let score (a : α) (t : ℝ) :=
    max (‖X a t - Y a t‖ - D * (b / Q)) (‖V a t - U a t‖ - D * Q)
  have hm (t : ℝ) : Measurable (fun a => score a t) :=
    (((hXm t).sub (hYm t)).norm.sub measurable_const).max
      (((hVm t).sub (hUm t)).norm.sub measurable_const)
  have hc (a : α) : ContinuousOn (score a) (Icc 0 s) :=
    (((hXc a).sub (hYc a)).norm.sub continuousOn_const).sup'
      (((hVc a).sub (hUc a)).norm.sub continuousOn_const)
  simpa only [score, max_le_iff, sub_nonpos] using fan_measurable_weak_prefix_hit hs hm hc (c := 0)

end CoulombR3.Section2
