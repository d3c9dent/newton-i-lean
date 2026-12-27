import NewtonI.Probe.Member
 
/-! Newton-I, §3.2. Adapted from CoulombR3.Section1.ProbeSingle.
The characteristics follow the attractive field. -/
open scoped BigOperators Classical ENNReal
open MeasureTheory ProbabilityTheory Set
open CoulombR3.Section1
namespace NewtonI
universe u
set_option maxHeartbeats 1500000

/-- A finite union bound for lower Lebesgue integrals. -/
private lemma lintegral_biUnion_finset_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (t : ι → Set ℝ) (f : ℝ → ENNReal) :
    (∫⁻ x in (⋃ i ∈ s, t i), f x) ≤ ∑ i ∈ s, (∫⁻ x in t i, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.set_biUnion_insert]
      have h1 : (∫⁻ x in t a ∪ (⋃ i ∈ s, t i), f x) ≤
          (∫⁻ x in t a, f x) + (∫⁻ x in (⋃ i ∈ s, t i), f x) :=
        lintegral_union_le (μ := volume) f (t a) (⋃ i ∈ s, t i)
      calc (∫⁻ x in t a ∪ (⋃ i ∈ s, t i), f x)
          ≤ (∫⁻ x in t a, f x) + (∫⁻ x in (⋃ i ∈ s, t i), f x) := h1
        _ ≤ (∫⁻ x in t a, f x) + ∑ i ∈ s, (∫⁻ x in t i, f x) := by
            gcongr
        _ = ∑ i ∈ insert a s, (∫⁻ x in t i, f x) := by
            rw [Finset.sum_insert ha]

/-- A finite sum of identical finite numbers. -/
private lemma sum_ofReal_const {ι : Type*} (s : Finset ι) (c : ℝ) :
    ∑ _i ∈ s, ENNReal.ofReal c = ENNReal.ofReal ((s.card : ℝ) * c) := by
  rw [Finset.sum_const, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast]
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg s.card)]

/-- The number `M` of dyadic shells above `√R` satisfies `M + 1 ≤ 2 log N`, under
`√R ≥ N^{-1/3}` (which is weaker than the paper's lower bound on `R`). -/
private lemma shell_count_le_log {R N : ℝ} (hN : 3 ≤ N) (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hRlo : N ^ (-(1 / 3 : ℝ)) ≤ Real.sqrt R) :
    ((Nat.floor (Real.logb 2 (1 / Real.sqrt R)) + 1 : ℕ) : ℝ) ≤ 2 * Real.log N := by
  have hNpos : 0 < N := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
  have hsqrt_le_one : Real.sqrt R ≤ 1 := Real.sqrt_le_one.mpr hR1
  have hinv : 1 / Real.sqrt R ≤ N ^ (1 / 3 : ℝ) := by
    have h := inv_anti₀ (Real.rpow_pos_of_pos hNpos (-(1 / 3 : ℝ))) hRlo
    rw [one_div, Real.rpow_neg hNpos.le, inv_inv] at h
    simpa [one_div] using h
  have hlogb_le : Real.logb 2 (1 / Real.sqrt R) ≤ Real.logb 2 (N ^ (1 / 3 : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hinv
  have hlogb_eq : Real.logb 2 (N ^ (1 / 3 : ℝ)) = (1 / 3 : ℝ) * Real.log N / Real.log 2 := by
    simp [Real.logb, Real.log_rpow hNpos]
  have hlogb_nn : 0 ≤ Real.logb 2 (1 / Real.sqrt R) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    rw [one_div]
    exact (one_le_inv₀ hsqrt_pos).mpr hsqrt_le_one
  have hM_le : (Nat.floor (Real.logb 2 (1 / Real.sqrt R)) : ℝ) ≤
      (1 / 3 : ℝ) * Real.log N / Real.log 2 := by
    calc (Nat.floor (Real.logb 2 (1 / Real.sqrt R)) : ℝ)
        ≤ Real.logb 2 (1 / Real.sqrt R) := Nat.floor_le hlogb_nn
      _ ≤ Real.logb 2 (N ^ (1 / 3 : ℝ)) := hlogb_le
      _ = _ := by rw [hlogb_eq]
  have hlogN_gt1 : 1 < Real.log N := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := by simp
      _ < Real.log N := Real.log_lt_log (Real.exp_pos 1)
          (Real.exp_one_lt_three.trans_le (by exact_mod_cast hN))
  have hlogN_nn : 0 ≤ Real.log N := by linarith
  have hcoef : (1 / Real.log 2) ≤ 2 := by
    rw [div_le_iff₀ hlog2_pos]
    linarith
  have hbound : (1 / 3 : ℝ) * Real.log N / Real.log 2 ≤ (2 / 3 : ℝ) * Real.log N := by
    have : (1 / 3 : ℝ) * Real.log N / Real.log 2 =
        (1 / 3 : ℝ) * Real.log N * (1 / Real.log 2) := by ring
    rw [this]
    calc (1 / 3 : ℝ) * Real.log N * (1 / Real.log 2)
        ≤ (1 / 3 : ℝ) * Real.log N * 2 := by
          apply mul_le_mul_of_nonneg_left hcoef
          positivity
      _ = (2 / 3 : ℝ) * Real.log N := by ring
  have hM1 : ((Nat.floor (Real.logb 2 (1 / Real.sqrt R)) + 1 : ℕ) : ℝ) =
      (Nat.floor (Real.logb 2 (1 / Real.sqrt R)) : ℝ) + 1 := by push_cast; ring
  rw [hM1]
  linarith

/-- The dyadic shell lengths sum to less than `2`. -/
private lemma sum_Qn_eq (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), ((2 : ℝ) ^ n)⁻¹ = 2 - ((2 : ℝ) ^ M)⁻¹ := by
  induction M with
  | zero => norm_num
  | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have hpow : ((2 : ℝ) ^ (M + 1))⁻¹ = ((2 : ℝ) ^ M)⁻¹ / 2 := by
        rw [pow_succ, mul_inv]
        ring
      rw [hpow]
      ring

private lemma sum_Qn_le_two (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), ((2 : ℝ) ^ n)⁻¹ ≤ 2 := by
  rw [sum_Qn_eq]
  have : 0 < ((2 : ℝ) ^ M)⁻¹ := by positivity
  linarith


/-- `N^{-1/3} ≤ √R` follows from the weaker bound `R ≥ N^{-1/2}`. -/
private lemma rlo_of_half_le {N R : ℝ} (hN : 1 ≤ N)
    (hR : N ^ (-(1 / 2 : ℝ)) ≤ R) :
    N ^ (-(1 / 3 : ℝ)) ≤ Real.sqrt R := by
  have hNpos : 0 < N := by linarith
  have h1 : N ^ (-(1 / 3 : ℝ)) ≤ N ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have h2 : N ^ (-(1 / 4 : ℝ)) = Real.sqrt (N ^ (-(1 / 2 : ℝ))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
    norm_num
  calc N ^ (-(1 / 3 : ℝ)) ≤ N ^ (-(1 / 4 : ℝ)) := h1
    _ = Real.sqrt (N ^ (-(1 / 2 : ℝ))) := h2
    _ ≤ Real.sqrt R := Real.sqrt_le_sqrt hR

theorem probeSingleBounds_of_isProbeMember
    (B : NewtonBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (S : NewtonSample B N Ω) (ω : Ω)
        (R s : ℝ), 0 < R → R ≤ 1 → 0 ≤ s → s ≤ B.T →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        ∀ {k : ℕ} (TG : Net.TestGroup k) (i : Fin k),
          IsPullMember B N k_star R s TG i →
          probeSingleBounds (TG.x i) (TG.v i)
            (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R s C := by

  refine ⟨32 * max 8 (probeCap k_star), by positivity, ?_⟩
  intro N hN Ω _ S ω R s hR0 hR1 hs0 hsB hRlower k TG i hIs j
  obtain ⟨_,_,hTGs,facts,_⟩ := hIs
  have hs1 := hsB.trans B.hT_le_one
  have h3 : 3 ≤ (N:ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
  have hRlo := rlo_of_half_le (by linarith : 1 ≤ (N:ℝ)) hRlower
  let Y : ℝ → R3 := fun t => S.Y j t ω
  let U : ℝ → R3 := fun t => S.U j t ω
  have hY_cont : ContinuousOn Y (Icc 0 s) :=
    (S.continuousOn_Y j ω).mono (Icc_subset_Icc_right hsB)
  have hU_cont : ContinuousOn U (Icc 0 s) :=
    (S.continuousOn_U j ω).mono (Icc_subset_Icc_right hsB)
  let X : ℝ → R3 := TG.x i
  let X' : ℝ → R3 := TG.v i
  let b : ℝ → ℝ := probeB R X' U
  let r : ℝ → ℝ := probeR X Y
  have hX_cont : ContinuousOn X (Icc 0 s) := by
    simpa [X, TG.ht₀, hTGs] using TG.hx_cont i
  have hX'_cont : ContinuousOn X' (Icc 0 s) := by
    simpa [X', TG.ht₀, hTGs] using TG.hv_cont i
  have hb_cont : ContinuousOn b (Icc 0 s) := by
    unfold b probeB
    exact continuous_min.comp_continuousOn
      ((continuousOn_const (c := (1 : ℝ))).prodMk (continuous_max.comp_continuousOn
        ((continuousOn_const (c := Real.sqrt R)).prodMk ((hX'_cont.sub hU_cont).norm))))
  have hr_cont : ContinuousOn r (Icc 0 s) := by
    unfold r probeR
    exact (hX_cont.sub hY_cont).norm
  let be : ℝ → ℝ := (Icc 0 s).piecewise b (fun _ => 0)
  let re : ℝ → ℝ := (Icc 0 s).piecewise r (fun _ => 0)
  have hbe_meas : Measurable be := by
    have h := ContinuousOn.measurable_piecewise (s := Icc 0 s) (f := b)
      (g := fun _ : ℝ => (0 : ℝ)) hb_cont continuousOn_const measurableSet_Icc
    simpa [be, Set.piecewise] using h
  have hre_meas : Measurable re := by
    have h := ContinuousOn.measurable_piecewise (s := Icc 0 s) (f := r)
      (g := fun _ : ℝ => (0 : ℝ)) hr_cont continuousOn_const measurableSet_Icc
    simpa [re, Set.piecewise] using h
  have hbe_eq : ∀ t ∈ Icc 0 s, be t = b t := fun t ht => by simp [be, ht]
  have hre_eq : ∀ t ∈ Icc 0 s, re t = r t := fun t ht => by simp [re, ht]
  -- The set `A = probeSingleDomain ...` and its measurable extension description.
  let A : Set ℝ := probeSingleDomain X X' Y U R s
  let Ae : Set ℝ := Icc 0 s ∩ {t : ℝ | R / (2 * be t) ≤ re t}
  have hD_eq : ∀ t : ℝ, probeD R X' U t / 2 = R / (2 * b t) := by
    intro t
    unfold probeD b
    have hbpos : probeB R X' U t ≠ 0 := ne_of_gt (probeB_pos hR0 X' U t)
    field_simp
  have hA_eq : A = Ae := by
    ext t
    constructor
    · intro ht
      have htI : t ∈ Icc 0 s := ht.1
      have hbe := hbe_eq t htI
      have hre := hre_eq t htI
      refine ⟨htI, ?_⟩
      change R / (2 * be t) ≤ re t
      rw [hbe, hre]
      rw [← hD_eq t]
      exact ht.2
    · intro ht
      rcases ht with ⟨htI, hle⟩
      have hbe := hbe_eq t htI
      have hre := hre_eq t htI
      refine ⟨htI, ?_⟩
      change probeD R X' U t / 2 ≤ probeR X Y t
      rw [hD_eq t]
      change R / (2 * be t) ≤ re t at hle
      rw [hbe, hre] at hle
      exact hle
  have hA_sub : ∀ t ∈ A, t ∈ Icc 0 s := by
    intro t ht
    rw [hA_eq] at ht
    exact ht.1
  have hA_meas : MeasurableSet A := by
    rw [hA_eq]
    have hm : Measurable (fun t : ℝ => R / (2 * be t)) := by
      exact measurable_const.div (measurable_const.mul hbe_meas)
    exact measurableSet_Icc.inter (measurableSet_le hm hre_meas)
  -- The mesoscopic cutoff.
  let Cdist : ℝ := max 8 (probeCap k_star)
  have hCdist_nn : 0 ≤ Cdist := le_trans (by norm_num) (le_max_left 8 _)
  have hCdist_ge8 : (8 : ℝ) ≤ Cdist := le_max_left _ _
  have hCdist_ge_occ : probeCap k_star ≤ Cdist := le_max_right _ _
  -- Dyadic shells of `b`.
  let Qn : ℕ → ℝ := fun n => ((2 : ℝ) ^ n)⁻¹
  have hQn_pos : ∀ n : ℕ, 0 < Qn n := fun n => by positivity
  let M : ℕ := Nat.floor (Real.logb 2 (1 / Real.sqrt R))
  let Shell : ℕ → Set ℝ := fun n =>
    Icc 0 s ∩ {t : ℝ | Qn n / 2 < be t ∧ be t ≤ Qn n} ∩ {t : ℝ | R / (2 * Qn n) ≤ re t}
  have hShell_meas : ∀ n : ℕ, MeasurableSet (Shell n) := by
    intro n
    have h1 : MeasurableSet {t : ℝ | Qn n / 2 < be t ∧ be t ≤ Qn n} := by
      exact (measurableSet_lt measurable_const hbe_meas).inter
        (measurableSet_le hbe_meas measurable_const)
    have h2 : MeasurableSet {t : ℝ | R / (2 * Qn n) ≤ re t} := by
      have hm : Measurable (fun t : ℝ => R / (2 * Qn n)) := measurable_const
      exact measurableSet_le hm hre_meas
    exact (measurableSet_Icc.inter h1).inter h2
  -- Occupation/duration bound for every dyadic shell.
  have hdur : ∀ (n : ℕ) (p : ℝ), 0 < p →
      volume (Shell n ∩ {t : ℝ | re t ≤ p}) ≤
        ENNReal.ofReal (Cdist * p / Qn n) := by
    intro n p hp
    have hQpos : 0 < Qn n := hQn_pos n
    by_cases hp_small : p < R / (2 * Qn n)
    · have hempty : Shell n ∩ {t : ℝ | re t ≤ p} = ∅ := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro ⟨htShell, hle⟩
        have hd0le : R / (2 * Qn n) ≤ re t := htShell.2
        linarith
      rw [hempty, measure_empty]
      exact bot_le
    · push Not at hp_small
      have hsub_dur : Shell n ∩ {t : ℝ | re t ≤ p} ⊆
          Icc 0 s ∩ {t : ℝ | Qn n / 2 < be t ∧ be t ≤ Qn n} ∩ {t : ℝ | re t ≤ p} := by
        intro t ht
        rcases ht with ⟨htShell, htp⟩
        exact ⟨htShell.1, htp⟩
      by_cases hQsmall : Qn n ≤ 2 * Real.sqrt R
      · -- Trivial shell: the duration bound follows from `s ≤ 1`.
        have hvol_le : volume (Shell n ∩ {t : ℝ | re t ≤ p}) ≤ ENNReal.ofReal 1 := by
          calc volume (Shell n ∩ {t : ℝ | re t ≤ p})
              ≤ volume (Icc 0 s) := measure_mono (fun t ht => ht.1.1.1)
            _ = ENNReal.ofReal (s - 0) := by rw [Real.volume_Icc]
            _ = ENNReal.ofReal s := by norm_num
            _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hs1
        have hQ2_le : Qn n ^ 2 ≤ 4 * R := by
          calc Qn n ^ 2 ≤ (2 * Real.sqrt R) ^ 2 :=
                pow_le_pow_left₀ hQpos.le hQsmall 2
            _ = 4 * R := by rw [mul_pow, Real.sq_sqrt hR0.le]; ring
        have hpQ_ge : (1 / 8 : ℝ) ≤ p / Qn n := by
          have h1 : R / (2 * Qn n * Qn n) ≤ p / Qn n := by
            have hstep := div_le_div_of_nonneg_right hp_small hQpos.le
            have heq : R / (2 * Qn n) / Qn n = R / (2 * Qn n * Qn n) := by
              field_simp
            rwa [heq] at hstep
          have h2 : (1 / 8 : ℝ) ≤ R / (2 * Qn n * Qn n) := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Qn n * Qn n)]
            nlinarith
          exact h2.trans h1
        have hCge : (1 : ℝ) ≤ Cdist * p / Qn n := by
          have h1 : (8 : ℝ) * (p / Qn n) ≥ 8 * (1 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_left hpQ_ge (by norm_num)
          have h2 : Cdist * (p / Qn n) ≥ (8 : ℝ) * (p / Qn n) :=
            mul_le_mul_of_nonneg_right hCdist_ge8 (by positivity)
          have h3 : Cdist * p / Qn n = Cdist * (p / Qn n) := by ring
          nlinarith [h1, h2, h3]
        exact hvol_le.trans (ENNReal.ofReal_le_ofReal hCge)
      · -- Nontrivial shell: apply the occupation-time estimate to the combined group.
        have hQbig : 2 * Real.sqrt R < Qn n := lt_of_not_ge hQsmall

        apply le_trans (measure_mono hsub_dur)
        apply le_trans _ (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCdist_ge_occ hp.le) hQpos.le))
        apply le_trans _ (facts.duration (S.Z j ω) (Qn n) p hQbig hp_small)
        apply measure_mono
        rintro t ⟨⟨ht,hl,hu⟩,hr⟩
        rw [hbe_eq t ht] at hl hu
        change re t ≤ p at hr
        rw [hre_eq t ht] at hr
        exact ⟨⟨ht,hl,hu⟩,hr⟩
  -- The ordered-impulse bound on each dyadic shell.
  have hshell2 : ∀ n : ℕ,
      (∫⁻ t in Shell n, ENNReal.ofReal ((re t ^ 2)⁻¹)) ≤
        ENNReal.ofReal (8 * Cdist / R) := by
    intro n
    have hd0pos : 0 < R / (2 * Qn n) := by positivity
    have hpow := ordered_impulse_lintegral_pow (hShell_meas n) hre_meas
      (fun t ht => lt_of_lt_of_le hd0pos (by
        have hd0le : R / (2 * Qn n) ≤ re t := ht.2
        exact hd0le))
      hCdist_nn (hQn_pos n) (fun p hp => hdur n p hp)
      (d := R / (2 * Qn n)) hd0pos (ν := 2) le_rfl
    have hset : Shell n ∩ {t : ℝ | R / (2 * Qn n) ≤ re t} = Shell n :=
      Set.inter_eq_left.mpr (fun t ht => ht.2)
    rw [hset] at hpow
    have hcalc : 4 * Cdist * (((R / (2 * Qn n)) ^ 1)⁻¹) / Qn n =
        8 * Cdist / R := by
      have hRne : R ≠ 0 := ne_of_gt hR0
      have hQne : Qn n ≠ 0 := ne_of_gt (hQn_pos n)
      rw [pow_one]
      field_simp [hRne, hQne]
      ring
    rw [hcalc] at hpow
    exact hpow
  have hshell3 : ∀ n : ℕ,
      (∫⁻ t in Shell n, ENNReal.ofReal ((re t ^ 3)⁻¹)) ≤
        ENNReal.ofReal (16 * Cdist * Qn n / R ^ 2) := by
    intro n
    have hd0pos : 0 < R / (2 * Qn n) := by positivity
    have hpow := ordered_impulse_lintegral_pow (hShell_meas n) hre_meas
      (fun t ht => lt_of_lt_of_le hd0pos (by
        have hd0le : R / (2 * Qn n) ≤ re t := ht.2
        exact hd0le))
      hCdist_nn (hQn_pos n) (fun p hp => hdur n p hp)
      (d := R / (2 * Qn n)) hd0pos (ν := 3) (by norm_num)
    have hset : Shell n ∩ {t : ℝ | R / (2 * Qn n) ≤ re t} = Shell n :=
      Set.inter_eq_left.mpr (fun t ht => ht.2)
    rw [hset] at hpow
    have hcalc : 4 * Cdist * (((R / (2 * Qn n)) ^ 2)⁻¹) / Qn n =
        16 * Cdist * Qn n / R ^ 2 := by
      have hRne : R ≠ 0 := ne_of_gt hR0
      have hQne : Qn n ≠ 0 := ne_of_gt (hQn_pos n)
      field_simp [hRne, hQne]
      ring
    rw [hcalc] at hpow
    exact hpow
  -- The domain `A` is covered by the finitely many shells `n ≤ M`.
  have hA_cover : A ⊆ ⋃ n ∈ Finset.range (M + 1), Shell n := by
    intro t htA
    have htAe : t ∈ Ae := by rwa [hA_eq] at htA
    rcases htAe with ⟨htI, hle⟩
    have hbe := hbe_eq t htI
    have hre := hre_eq t htI
    have hbpos : 0 < b t := probeB_pos hR0 X' U t
    have hbge : Real.sqrt R ≤ b t := probeB_ge_sqrt hR1 X' U t
    have hble : b t ≤ 1 := probeB_le_one R X' U t
    have h1b : (1 : ℝ) ≤ 1 / b t := (one_le_div hbpos).mpr hble
    let n : ℕ := Nat.floor (Real.logb 2 (1 / b t))
    have hlog_nn : 0 ≤ Real.logb 2 (1 / b t) :=
      Real.logb_nonneg (by norm_num) h1b
    have hn_le : (n : ℝ) ≤ Real.logb 2 (1 / b t) := Nat.floor_le hlog_nn
    have hn_lt : Real.logb 2 (1 / b t) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2_le : (2 : ℝ) ^ n ≤ 1 / b t := by
      have h1 : (2 : ℝ) ^ (n : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (1 / b t)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hn_le
      rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num)
        (by positivity : (0 : ℝ) < 1 / b t)] at h1
      exact h1
    have h2_lt : 1 / b t < (2 : ℝ) ^ (n + 1) := by
      have h1 : (2 : ℝ) ^ (Real.logb 2 (1 / b t)) < (2 : ℝ) ^ ((n : ℝ) + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hn_lt
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity : (0 : ℝ) < 1 / b t),
        show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast] at h1
      exact h1
    have hb_le_Q : b t ≤ Qn n := by
      have h2npos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hmul : (2 : ℝ) ^ n * b t ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right h2_le hbpos.le
        rw [one_div, inv_mul_cancel₀ (ne_of_gt hbpos)] at h
        exact h
      change b t ≤ ((2 : ℝ) ^ n)⁻¹
      rw [← one_div]
      exact (le_div_iff₀ h2npos).mpr (by simpa [mul_comm] using hmul)
    have hb_gt_Q2 : Qn n / 2 < b t := by
      have h2np1pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      have hmul : 1 < (2 : ℝ) ^ (n + 1) * b t := by
        have h := mul_lt_mul_of_pos_right h2_lt hbpos
        rw [one_div, inv_mul_cancel₀ (ne_of_gt hbpos)] at h
        exact h
      have hdiv : 1 / (2 : ℝ) ^ (n + 1) < b t := by
        rw [div_lt_iff₀ h2np1pos]
        simpa [mul_comm] using hmul
      have hcalc : Qn n / 2 = 1 / (2 : ℝ) ^ (n + 1) := by
        change ((2 : ℝ) ^ n)⁻¹ / 2 = 1 / (2 : ℝ) ^ (n + 1)
        rw [pow_succ]
        field_simp
      rw [hcalc]
      exact hdiv
    have hnM : n ≤ M := by
      change Nat.floor (Real.logb 2 (1 / b t)) ≤
        Nat.floor (Real.logb 2 (1 / Real.sqrt R))
      apply Nat.floor_le_floor
      apply Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hR0) hbge
    rw [Set.mem_iUnion]
    refine ⟨n, ?_⟩
    rw [Set.mem_iUnion]
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hnM), ?_⟩
    refine ⟨⟨htI, ?_⟩, ?_⟩
    · refine ⟨?_, ?_⟩
      · simpa [hbe] using hb_gt_Q2
      · simpa [hbe] using hb_le_Q
    · have hdiv : R / (2 * Qn n) ≤ R / (2 * b t) := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Qn n)
          (by positivity : (0 : ℝ) < 2 * b t)]
        nlinarith [hb_le_Q, hR0]
      have hle' : R / (2 * b t) ≤ r t := by
        simpa [hbe, hre] using hle
      change R / (2 * Qn n) ≤ re t
      rw [hre]
      exact hdiv.trans hle'
  -- Summing the shell bounds over the finitely many dyadic shells.
  have hlogN_nn : 0 ≤ Real.log (N:ℝ) := by
    have hMc := shell_count_le_log h3 hR0 hR1 hRlo
    have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    nlinarith [hMc]
  have hlogN_ge1 : 1 ≤ Real.log (N:ℝ) := by
    have h3x : (3 : ℝ) ≤ (N:ℝ) := h3
    calc (1 : ℝ) = Real.log (Real.exp 1) := by simp
      _ ≤ Real.log (N:ℝ) := (Real.log_lt_log (Real.exp_pos 1)
          (Real.exp_one_lt_three.trans_le h3)).le
  have hlint2 : (∫⁻ t in A, ENNReal.ofReal ((re t ^ 2)⁻¹)) ≤
      ENNReal.ofReal (32 * Cdist * Real.log (N:ℝ) / R) := by
    calc (∫⁻ t in A, ENNReal.ofReal ((re t ^ 2)⁻¹))
        ≤ (∫⁻ t in (⋃ n ∈ Finset.range (M + 1), Shell n),
            ENNReal.ofReal ((re t ^ 2)⁻¹)) := lintegral_mono_set hA_cover
      _ ≤ ∑ n ∈ Finset.range (M + 1),
            (∫⁻ t in Shell n, ENNReal.ofReal ((re t ^ 2)⁻¹)) :=
          lintegral_biUnion_finset_le _ _ _
      _ ≤ ∑ _n ∈ Finset.range (M + 1), ENNReal.ofReal (8 * Cdist / R) :=
          Finset.sum_le_sum (fun n _ => hshell2 n)
      _ = ENNReal.ofReal (((M + 1 : ℕ) : ℝ) * (8 * Cdist / R)) := by
          rw [sum_ofReal_const, Finset.card_range]
      _ ≤ ENNReal.ofReal (32 * Cdist * Real.log (N:ℝ) / R) := by
          apply ENNReal.ofReal_le_ofReal
          have hMc := shell_count_le_log h3 hR0 hR1 hRlo
          have hmul : (((M + 1 : ℕ) : ℝ) * (8 * Cdist)) ≤
              32 * Cdist * Real.log (N:ℝ) := by
            have h1 := mul_le_mul_of_nonneg_right hMc
              (mul_nonneg (by norm_num) hCdist_nn : (0 : ℝ) ≤ 8 * Cdist)
            have h2 : (2 * Real.log (N:ℝ)) * (8 * Cdist) ≤
                32 * Cdist * Real.log (N:ℝ) := by
              have hnn : (0 : ℝ) ≤ 16 * Cdist * Real.log (N:ℝ) :=
                mul_nonneg (mul_nonneg (by norm_num) hCdist_nn) hlogN_nn
              calc (2 * Real.log (N:ℝ)) * (8 * Cdist)
                  = 16 * Cdist * Real.log (N:ℝ) := by ring
                _ ≤ 16 * Cdist * Real.log (N:ℝ) + 16 * Cdist * Real.log (N:ℝ) := by linarith
                _ = 32 * Cdist * Real.log (N:ℝ) := by ring
            exact h1.trans h2
          have hgoal : (((M + 1 : ℕ) : ℝ) * (8 * Cdist / R)) =
              ((((M + 1 : ℕ) : ℝ) * (8 * Cdist)) / R) := by ring
          rw [hgoal]
          exact div_le_div_of_nonneg_right hmul hR0.le
  have hlint3 : (∫⁻ t in A, ENNReal.ofReal ((re t ^ 3)⁻¹)) ≤
      ENNReal.ofReal (32 * Cdist * Real.log (N:ℝ) / R ^ 2) := by
    calc (∫⁻ t in A, ENNReal.ofReal ((re t ^ 3)⁻¹))
        ≤ (∫⁻ t in (⋃ n ∈ Finset.range (M + 1), Shell n),
            ENNReal.ofReal ((re t ^ 3)⁻¹)) := lintegral_mono_set hA_cover
      _ ≤ ∑ n ∈ Finset.range (M + 1),
            (∫⁻ t in Shell n, ENNReal.ofReal ((re t ^ 3)⁻¹)) :=
          lintegral_biUnion_finset_le _ _ _
      _ ≤ ∑ n ∈ Finset.range (M + 1), ENNReal.ofReal (16 * Cdist * Qn n / R ^ 2) :=
          Finset.sum_le_sum (fun n _ => hshell3 n)
      _ = ENNReal.ofReal (∑ n ∈ Finset.range (M + 1), 16 * Cdist * Qn n / R ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro n _
          positivity
      _ ≤ ENNReal.ofReal (32 * Cdist / R ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have hsum : ∑ n ∈ Finset.range (M + 1), 16 * Cdist * Qn n / R ^ 2 =
              (16 * Cdist / R ^ 2) * ∑ n ∈ Finset.range (M + 1), Qn n := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro n _
            ring
          rw [hsum]
          calc (16 * Cdist / R ^ 2) * ∑ n ∈ Finset.range (M + 1), Qn n
              ≤ (16 * Cdist / R ^ 2) * 2 := by
                apply mul_le_mul_of_nonneg_left (sum_Qn_le_two M)
                positivity
            _ = 32 * Cdist / R ^ 2 := by ring
      _ ≤ ENNReal.ofReal (32 * Cdist * Real.log (N:ℝ) / R ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : 32 * Cdist ≤ 32 * Cdist * Real.log (N:ℝ) := by
            have := mul_le_mul_of_nonneg_left hlogN_ge1
              (by positivity : (0 : ℝ) ≤ 32 * Cdist)
            simpa using this
          exact div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ R ^ 2)
  -- From lower Lebesgue integrals to the ordinary integrals.
  have hr_lower_A : ∀ t ∈ A, R / 2 ≤ r t := by
    intro t ht
    have hd : R ≤ probeD R X' U t := le_probeD hR0 X' U t
    have h : probeD R X' U t / 2 ≤ probeR X Y t := ht.2
    have hle : R / 2 ≤ probeR X Y t := by linarith
    simpa [r] using hle
  have hpow2_meas : Measurable (fun t : ℝ => (re t ^ 2)⁻¹) :=
    (hre_meas.pow_const 2).inv
  have hpow3_meas : Measurable (fun t : ℝ => (re t ^ 3)⁻¹) :=
    (hre_meas.pow_const 3).inv
  have hA_fin : volume A < ⊤ := by
    have hle : volume A ≤ volume (Icc 0 s) := measure_mono hA_sub
    have hfin : volume (Icc 0 s) < ⊤ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt hle hfin
  have hint2 : IntegrableOn (fun t : ℝ => (re t ^ 2)⁻¹) A volume := by
    refine MeasureTheory.IntegrableOn.of_bound (μ := volume) (s := A)
      (hs := hA_fin) (f := fun t : ℝ => (re t ^ 2)⁻¹)
      (hf := hpow2_meas.aestronglyMeasurable.restrict)
      (C := ((R / 2) ^ 2)⁻¹) ?_
    rw [MeasureTheory.ae_restrict_iff' hA_meas]
    refine Filter.Eventually.of_forall ?_
    intro t ht
    have hrt : R / 2 ≤ r t := hr_lower_A t ht
    have hre : re t = r t := hre_eq t (hA_sub t ht)
    have hRpos : 0 < R / 2 := by positivity
    have hpos : 0 < r t := lt_of_lt_of_le hRpos hrt
    have hnn : 0 ≤ (re t ^ 2)⁻¹ := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, hre]
    apply inv_anti₀ (pow_pos hRpos 2)
    exact pow_le_pow_left₀ hRpos.le hrt 2
  have hint3 : IntegrableOn (fun t : ℝ => (re t ^ 3)⁻¹) A volume := by
    refine MeasureTheory.IntegrableOn.of_bound (μ := volume) (s := A)
      (hs := hA_fin) (f := fun t : ℝ => (re t ^ 3)⁻¹)
      (hf := hpow3_meas.aestronglyMeasurable.restrict)
      (C := ((R / 2) ^ 3)⁻¹) ?_
    rw [MeasureTheory.ae_restrict_iff' hA_meas]
    refine Filter.Eventually.of_forall ?_
    intro t ht
    have hrt : R / 2 ≤ r t := hr_lower_A t ht
    have hre : re t = r t := hre_eq t (hA_sub t ht)
    have hRpos : 0 < R / 2 := by positivity
    have hpos : 0 < r t := lt_of_lt_of_le hRpos hrt
    have hrepos : 0 < re t := by rw [hre]; exact hpos
    have hnn : 0 ≤ (re t ^ 3)⁻¹ := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, hre]
    apply inv_anti₀ (pow_pos hRpos 3)
    exact pow_le_pow_left₀ hRpos.le hrt 3
  have hconv2 : ENNReal.ofReal (∫ t in A, (r t ^ 2)⁻¹) =
      ∫⁻ t in A, ENNReal.ofReal ((re t ^ 2)⁻¹) := by
    have hcongr : (∫ t in A, (r t ^ 2)⁻¹) = ∫ t in A, (re t ^ 2)⁻¹ := by
      apply setIntegral_congr_fun hA_meas
      intro t ht
      dsimp only
      rw [hre_eq t (hA_sub t ht)]
    rw [hcongr]
    exact ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict A) hint2
      (Filter.Eventually.of_forall (fun _ => by positivity))
  have hconv3 : ENNReal.ofReal (∫ t in A, (r t ^ 3)⁻¹) =
      ∫⁻ t in A, ENNReal.ofReal ((re t ^ 3)⁻¹) := by
    have hcongr : (∫ t in A, (r t ^ 3)⁻¹) = ∫ t in A, (re t ^ 3)⁻¹ := by
      apply setIntegral_congr_fun hA_meas
      intro t ht
      dsimp only
      rw [hre_eq t (hA_sub t ht)]
    rw [hcongr]
    exact ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict A) hint3
      (by
        change ∀ᵐ (t : ℝ) ∂volume.restrict A, 0 ≤ (re t ^ 3)⁻¹
        rw [MeasureTheory.ae_restrict_iff' hA_meas]
        refine Filter.Eventually.of_forall ?_
        intro t ht
        have hre : re t = r t := hre_eq t (hA_sub t ht)
        have hrt : R / 2 ≤ r t := hr_lower_A t ht
        have hRpos : 0 < R / 2 := by positivity
        have hpos : 0 < r t := lt_of_lt_of_le hRpos hrt
        have hrepos : 0 < re t := by rw [hre]; exact hpos
        positivity)
  have hRHSnn2 : (0 : ℝ) ≤ 32 * Cdist * Real.log (N:ℝ) / R :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCdist_nn) hlogN_nn) hR0.le
  have hRHSnn3 : (0 : ℝ) ≤ 32 * Cdist * Real.log (N:ℝ) / R ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCdist_nn) hlogN_nn)
      (by positivity : (0 : ℝ) ≤ R ^ 2)
  have hreal2 : (∫ t in A, (r t ^ 2)⁻¹) ≤ 32 * Cdist * Real.log (N:ℝ) / R :=
    (ENNReal.ofReal_le_ofReal_iff hRHSnn2).mp (hconv2.trans_le hlint2)
  have hreal3 : (∫ t in A, (r t ^ 3)⁻¹) ≤ 32 * Cdist * Real.log (N:ℝ) / R ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff hRHSnn3).mp (hconv3.trans_le hlint3)
  constructor
  · change (∫ t in A, (r t ^ 2)⁻¹) ≤
      (32 * max 8 (probeCap k_star)) * Real.log (N:ℝ) / R
    change (∫ t in A, (r t ^ 2)⁻¹) ≤ 32 * Cdist * Real.log (N:ℝ) / R
    exact hreal2
  · change (∫ t in A, (r t ^ 3)⁻¹) ≤
      (32 * max 8 (probeCap k_star)) * Real.log (N:ℝ) / R ^ 2
    change (∫ t in A, (r t ^ 3)⁻¹) ≤ 32 * Cdist * Real.log (N:ℝ) / R ^ 2
    exact hreal3

theorem probeShell_duration_of_isProbeMember
    (B : NewtonBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (S : NewtonSample B N Ω) (ω : Ω)
        (R s : ℝ), 0 < R → R ≤ 1 → 0 ≤ s → s ≤ B.T →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        ∀ {k : ℕ} (TG : Net.TestGroup k) (i : Fin k),
          IsPullMember B N k_star R s TG i →
          ∀ (j : Fin N) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ s →
          ∀ {Q p : ℝ}, 0 < Q → 2 * Real.sqrt R < Q → R / (2 * Q) ≤ p →
            volume (Icc a b ∩
                {t : ℝ | Q / 2 < probeB R (TG.v i) (fun u => S.U j u ω) t ∧
                  probeB R (TG.v i) (fun u => S.U j u ω) t ≤ Q} ∩
                {t : ℝ | probeR (TG.x i) (fun u => S.Y j u ω) t ≤ p}) ≤
              ENNReal.ofReal (C * p / Q) := by

  refine ⟨probeCap k_star,probeCap_pos _,?_⟩
  intro N _ Ω _ S ω R s _ _ _ _ _ k TG i h j a b ha _ hb Q p _ hQ hp
  exact h.2.2.2.1.restrict ha hb (S.Z j ω) hQ hp

end NewtonI
