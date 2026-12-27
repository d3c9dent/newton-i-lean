import CoulombR3.Section2.LocalBulk

/-! Uniform initial-speed pulse profiles of the isolated physical edges. -/

open Set MeasureTheory
open scoped Interval

namespace CoulombR3.Section2
open CoulombR3.Section1

set_option maxHeartbeats 2200000 in
theorem localProfiles_of_bulk (B : ExtendedBackground) (β : ℝ) :
    ∃ ε c C Cq Θ : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧ 1 ≤ Cq ∧ 0 < Θ ∧
      ∀ {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
        {S : CharacteristicSample B.toVlasovBackground N Ω} {ω : Ω} {s : ℝ}
        {P : GroupSystem N} (hP : IsPhysicalSystem B.toVlasovBackground S ω s P)
        {G : SimpleGraph (Fin N)},
        (∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
          FormsBulkTestGroupOn B.toVlasovBackground P s (bulkKStar β) U) →
        ∀ e : LocalEdge P, e.IsolatedAtSpeed B.toVlasovBackground ε →
          ∃ F : PulseProfile P e.left e.right,
            F.Q = e.initialScale ∧ F.c = c ∧ F.C = C ∧ F.Cq = Cq ∧
            pulseTheta P.N F.p F.Q ≤ Θ := by
  obtain ⟨R, I, hR, hI, hIR, hbulk⟩ := localPair_profile_bounds B.toVlasovBackground β
  let G₀ := Real.exp (3 + B.L0)
  let K := 1 + I * ((I + 2) * G₀ + 1) + 2 * I ^ 2 * G₀
  let J := 2 + 2 * I * K
  let η := (2 * I * G₀)⁻¹
  let H := (I + J) * G₀
  let L := 5 * (1 + 2 * H) + (17 / 4 : ℝ)
  let ε := min (1 / 4 : ℝ) (min (J * (2 * I * G₀))⁻¹ (min (η / 2) (η / (4 * L))))
  have hIp : 0 < I := by linarith
  have hK : 0 < K := by dsimp [K, G₀]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  have hη : 0 < η := by dsimp [η, G₀]; positivity
  have hH : 0 < H := by dsimp [H, G₀]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by dsimp [G₀]; positivity)
    (lt_min (by positivity) (by positivity)))
  have hε₀ : ε ≤ 1 / 4 := min_le_left ..
  have hε₁ : ε * J * (2 * I * G₀) ≤ 1 := by
    rw [mul_assoc]
    exact (le_div_iff₀ (by dsimp [G₀]; positivity)).mp
      ((min_le_right ..).trans ((min_le_left ..).trans_eq (one_div _).symm))
  have hε_sq : ε ^ 2 ≤ ε := by nlinarith only [mul_nonneg hε.le (show 0 ≤ 1 - ε by linarith)]
  have hε₂ : ε ^ 2 ≤ η / 2 :=
    hε_sq.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hε₃ : 5 * ε * (1 + 2 * H) + (17 / 4 : ℝ) * ε ^ 2 ≤ η / 4 := by
    have hh := (le_div_iff₀ (show 0 < 4 * L by positivity)).mp
      ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)) : ε ≤ η / (4 * L))
    dsimp [L] at hh
    nlinarith only [hh, hε_sq]
  let c := (1 + 2 * (2 * (7 + 10 * (∫ t in Icc (0 : ℝ) B.T, B.D0 t)) *
    (1 + 2 * H) / η))⁻¹
  let C := max 1 ((1 + 2 * H) + ε)
  let Cq := max 1 (max (Real.sqrt (12 * H + 6)) (Real.sqrt (8 * R ^ 2 / η)))
  have hD : 0 ≤ ∫ t in Icc (0 : ℝ) B.T, B.D0 t :=
    setIntegral_nonneg measurableSet_Icc fun t _ => B.hD0_nn t
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left ..)
  have hCq : 1 ≤ Cq := le_max_left ..
  refine ⟨ε, c / Cq, C * Cq, Cq ^ 2, (H / 2) * Cq ^ 2, hε, by positivity, by positivity,
    one_le_pow₀ hCq, by positivity, ?_⟩
  intro N Ω _ S ω s P hP graph hgroups e he
  obtain ⟨u, hu, hg⟩ := he
  have hs : P.t₁ = s := hP.2.2.2.1
  have hQ : 0 < P.qScale e.left e.right u :=
    P.qScale_pos_of_r_pos (P.hsep _ _ e.property.2.1 e.property.2.2 u
      (by simpa only [hP.2.2.1] using hu))
  let Z := physicalIsolatedPair hP e hQ hε.le (by simpa only [hs] using hg)
  have hZs : Z.s = P.t₁ := hs.symm
  have hZr (t : ℝ) : Z.r t = P.r e.left e.right t := rfl
  have hZq (t : ℝ) : Z.phaseScale t = P.qScale e.left e.right t := rfl
  have hz0 : (0 : ℝ) ∈ Icc 0 Z.s := ⟨le_rfl, Z.hs⟩
  obtain ⟨τ, hτ, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, hz0⟩ Z.hy_cont.norm
  obtain ⟨hraw, hscale⟩ := hbulk hP hgroups e.left e.right e.property.2.2
  have hrawZ : ∀ t ∈ Icc 0 Z.s, Z.rawPhaseScale t ≤ R :=
    fun t ht => hraw t (hZs ▸ ht)
  have hIs : ∀ tm ∈ Icc 0 Z.s, (∀ t ∈ Icc 0 Z.s, Z.phaseScale t ≤ Z.phaseScale tm) →
      (∫ t in (0 : ℝ)..Z.s, (Z.N * Z.r t ^ 2)⁻¹) ≤ I * Z.phaseScale tm := by
    intro tm htm hm
    have hqpos : 0 ≤ Z.phaseScale tm := by
      rw [hZq]
      exact (P.qScale_pos_of_r_pos (P.hsep _ _ e.property.2.1 e.property.2.2 tm
        (by simpa only [hP.2.2.1, ← hZs] using htm))).le
    have hUse := hscale (Z.phaseScale tm) hqpos (fun t ht => (hZq t).symm ▸ hm t (hZs.symm ▸ ht))
    have hEq : (∫ t in (0 : ℝ)..Z.s, (Z.N * Z.r t ^ 2)⁻¹) =
        P.I_int e.left e.right (Icc 0 P.t₁) := by
      rw [intervalIntegral.integral_of_le Z.hs, ← integral_Icc_eq_integral_Ioc, hZs]
      simp only [show Z.N = P.N by rfl, hZr, mul_inv, integral_const_mul, GroupSystem.I_int]
    exact hEq ▸ hUse
  have hE : ∀ t ∈ Icc 0 Z.s, ‖Z.E t‖ ≤ B.D0 t * Z.r t :=
    fun t ht => B.hE_lip_D0 t ⟨ht.1, ht.2.trans hP.2.1⟩ _ _
  obtain ⟨F, _, _, hθ, hFc, hFC, hFq⟩ :=
    Z.exists_physicalPulseProfile_uniform B P e.left e.right hZs rfl hP.2.2.1 e.property.2
      (fun _ _ => rfl) (fun _ _ => rfl) hP.2.1 hR hI hIR hτ (fun t ht => hmin ht)
      (hZs.symm ▸ hu) rfl hrawZ hIs hE hε₀ hε₁ hε₂ hε₃
  have hFc' : F.c = c := hFc
  have hFC' : F.C = C := hFC
  have hFq' : F.Cq = Cq := hFq
  have hθ' : pulseTheta P.N F.p F.Q ≤ H / 2 := hθ
  have hp : F.withInitialSpeed.p = F.p := rfl
  have hZen : (0 : ℝ) ∈ Icc 0 P.t₁ := hZs ▸ hz0
  obtain ⟨hlo, _⟩ := F.hq 0 hZen
  have hLo : F.Q / Cq ≤ e.initialScale := by rw [← hFq']; exact hlo
  refine ⟨F.withInitialSpeed, rfl, ?_, ?_, ?_, ?_⟩
  · change F.c / F.Cq = _
    rw [hFc', hFq']
  · change F.C * F.Cq = _
    rw [hFC', hFq']
  · change F.Cq ^ 2 = _
    rw [hFq']
  · change pulseTheta P.N F.withInitialSpeed.p e.initialScale ≤ _
    rw [hp]
    have hcq : 0 < Cq := zero_lt_one.trans_le hCq
    have hknown : 0 < e.initialScale := (div_pos F.hQ hcq).trans_le hLo
    have hscale : 0 < F.Q / Cq := div_pos F.hQ hcq
    have hNp : 0 < P.N * F.p := mul_pos P.hN F.p_pos
    unfold pulseTheta at hθ' ⊢
    simp only [one_div] at hθ' ⊢
    refine (inv_anti₀ (mul_pos hNp (sq_pos_of_pos hscale))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hscale.le hLo 2) hNp.le)).trans ?_
    convert mul_le_mul_of_nonneg_right hθ' (sq_nonneg Cq) using 1
    field_simp [P.hN.ne', F.p_pos.ne', F.hQ.ne', hcq.ne']

set_option maxHeartbeats 1800000 in
/-- The angular-window conclusion on the actual prefix, with uniform
isolation and profile constants chosen before the particle data. -/
theorem localAngular_of_bulk (B : ExtendedBackground) (β A₀ : ℝ)
    (hA₀ : 0 < A₀) (params : LocalTestParams) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℝ,
      ∀ {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
        {S : CharacteristicSample B.toVlasovBackground N Ω} {ω : Ω} {s : ℝ}
        {P : GroupSystem N} (hP : IsPhysicalSystem B.toVlasovBackground S ω s P)
        {G : SimpleGraph (Fin N)},
        (∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
          FormsBulkTestGroupOn B.toVlasovBackground P s (bulkKStar β) U) →
        N₀ ≤ P.N → 3 ≤ P.N → NoStrictPhysicalLocalTests P params B.T B.Tbar A₀ →
        ∀ e : LocalEdge P, e.IsolatedAtSpeed B.toVlasovBackground ε →
          ∃ F : PulseProfile P e.left e.right, F.Q = e.initialScale ∧
            (P.N ^ (-params.chi) ≤ pulseTheta P.N F.p F.Q →
              P.N ^ (-(1 / 3 : ℝ) + params.nu) ≤ e.initialScale →
              F.h ≤ P.N ^ (-3 * params.nu + params.chi) ∧
              (∑ f ∈ e.neighbors, f.localD ({t | |t - F.tau| ≤ P.N ^ (-params.nu) / 4} ∩
                Icc (-B.Tbar) B.T)) ≤ P.N ^ (-10 * params.chi)) := by
  obtain ⟨ε, c, C, Cq, Θ, hε, hc, hC, hCq, _, hprofile⟩ := localProfiles_of_bulk B β
  obtain ⟨N₀, hwindow⟩ := localAngularWindow_eventually B.hT B.hTbar hA₀ hc hC hCq params
  refine ⟨ε, hε, N₀, ?_⟩
  intro N Ω _ S ω s P hP G hgroups hlarge hN3 htest e he
  obtain ⟨F, hQ, hFc, hFC, hFq, _⟩ := hprofile hP hgroups e he
  refine ⟨F, hQ, fun hθ hfast => ⟨?_, ?_⟩⟩
  · exact (localAngular_scales P.hN F.p_pos F.hQ (hQ.symm ▸ hfast) hθ).1
  · exact hwindow e F hlarge hN3 (hP.2.2.2.1 ▸ hP.2.1) hFc hFC hFq hQ htest hfast hθ

set_option maxHeartbeats 2000000 in
/-- The deflection test and uniform pulse lower bound give the angular
matching for the profiles of all isolated physical edges. -/
theorem localAngularMatching_of_bulk (B : ExtendedBackground) (β A₀ : ℝ)
    (hA₀ : 0 < A₀) (params : LocalTestParams) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℝ,
      ∀ {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
        {S : CharacteristicSample B.toVlasovBackground N Ω} {ω : Ω} {s : ℝ}
        {P : GroupSystem N} (hP : IsPhysicalSystem B.toVlasovBackground S ω s P)
        {G : SimpleGraph (Fin N)},
        (∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
          FormsBulkTestGroupOn B.toVlasovBackground P s (bulkKStar β) U) →
        N₀ ≤ P.N → 3 ≤ N → NoStrictPhysicalLocalTests P params B.T B.Tbar A₀ →
        ∃ profile : ∀ e : LocalEdge P, Option (PulseProfile P e.left e.right),
          (∀ e, (∃ F, profile e = some F) ↔ e.IsolatedAtSpeed B.toVlasovBackground ε) ∧
          (∀ e F, profile e = some F → F.Q = e.initialScale) ∧
          (∀ e F, profile e = some F → P.N ^ (-params.chi) ≤ pulseTheta P.N F.p F.Q →
            ∀ f, e.Adj f → (f.omega B.T B.Tbar A₀).real univ ≤ P.N ^ params.lamStar) ∧
          IsMatching LocalEdge.Adj {e | ∃ F, profile e = some F ∧
            P.N ^ (-params.chi) ≤ pulseTheta P.N F.p F.Q} := by
  classical
  obtain ⟨ε, c, C, Cq, Θ, hε, _, hC, hCq, _, hprofile⟩ := localProfiles_of_bulk B β
  let qf := Cq * (1 + Real.log Cq) ^ 2
  let K := min ((4 * C ^ 2 * Cq ^ 2)⁻¹) (((8 * C ^ 3) * qf)⁻¹)
  have hCq' : 0 < Cq := zero_lt_one.trans_le hCq
  have hK : 0 < K := by
    have hqf : 0 < qf := by dsimp [qf]; positivity [Real.log_nonneg hCq]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨N₀, hlarge⟩ := Filter.eventually_atTop.1
    (eventually_log_lt_power params.chi_pos (show 0 < A₀ / K by positivity))
  refine ⟨ε, hε, N₀, ?_⟩
  intro N Ω _ S ω s P hP G hgroups hN hN3 htest
  have hN3P : 3 ≤ P.N := by rw [hP.2.2.2.2.1]; exact_mod_cast hN3
  have hN1 : 1 < P.N := by linarith
  have hsT : P.t₁ ≤ B.T := hP.2.2.2.1 ▸ hP.2.1
  have hz : (0 : ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl, hP.2.2.2.1 ▸ hP.1⟩
  have hq0 (e : LocalEdge P) : P.N ^ (-(1 / 3 : ℝ)) ≤ e.initialScale :=
    (localPair_trace_of_bulk hP hN3 hA₀ hgroups e.property.2.2 hz).1
  let profile (e : LocalEdge P) : Option (PulseProfile P e.left e.right) :=
    if he : e.IsolatedAtSpeed B.toVlasovBackground ε then some (hprofile hP hgroups e he).choose
    else none
  have hprof (e : LocalEdge P) (F : PulseProfile P e.left e.right) (hF : profile e = some F) :
      F.Q = e.initialScale ∧ F.c = c ∧ F.C = C ∧ F.Cq = Cq := by
    unfold profile at hF
    split at hF
    · rename_i he
      have hEq := Option.some.inj hF
      rw [← hEq]
      exact ⟨(hprofile hP hgroups e he).choose_spec.1, (hprofile hP hgroups e he).choose_spec.2.1,
        (hprofile hP hgroups e he).choose_spec.2.2.1, (hprofile hP hgroups e he).choose_spec.2.2.2.1⟩
    · simp at hF
  let cw := (A₀ * Real.log P.N)⁻¹ * K
  have hL : 0 < Real.log P.N := Real.log_pos hN1
  have hl : P.N ^ (-params.chi) ≤ cw := by
    have hh := hlarge P.N hN
    rw [div_mul_eq_mul_div, div_lt_iff₀ hK] at hh
    rw [Real.rpow_neg P.hN.le]
    have hAP : 0 < A₀ * Real.log P.N := mul_pos hA₀ hL
    have hχ : 0 < P.N ^ params.chi := Real.rpow_pos_of_pos P.hN _
    change (P.N ^ params.chi)⁻¹ ≤ (A₀ * Real.log P.N)⁻¹ * K
    rw [← div_eq_inv_mul, inv_eq_one_div, div_le_div_iff₀ hχ hAP]
    simpa only [one_mul, mul_comm] using hh.le
  have hmass (e : LocalEdge P) (F : PulseProfile P e.left e.right) (hF : profile e = some F) :
      cw * F.Wscale ≤ (e.omega B.T B.Tbar A₀).real univ := by
    obtain ⟨_, _, hFC, hFq⟩ := hprof e F hF
    have hqeq : F.qFactor = qf := by unfold PulseProfile.qFactor qf; rw [hFq]
    have hW := F.totalWeight_lower B.hT hA₀ hN3P hsT
    rw [hFC, hFq, hqeq, ← mul_assoc] at hW
    rw [show (e.omega B.T B.Tbar A₀).real univ = P.totalWeight e.left e.right B.T A₀ from
      P.pulseWeightMeasure_real_univ _ _ F.h0 F.hsim F.hsep B.hT B.hTbar hA₀ hN3P hsT]
    exact hW
  obtain ⟨hnb, hmatch, _⟩ := htest.angular_matching hN1 hl profile hq0
    (fun e F hF => (hprof e F hF).1) hmass
  refine ⟨profile, ?_, fun e F hF => (hprof e F hF).1, hnb, hmatch⟩
  intro e
  unfold profile
  by_cases he : e.IsolatedAtSpeed B.toVlasovBackground ε <;> simp [he]

set_option maxHeartbeats 2000000 in
/-- The remaining fuse-scale estimates from a physical initial-speed
profile, with explicit constants independent of the particle count. -/
theorem localFuse_profile {k : ℕ} {P : GroupSystem k} (e : LocalEdge P)
    (F : PulseProfile P e.left e.right) {T Tbar A₀ ν Θ : ℝ}
    (hT : 0 < T) (hTbar : 0 < Tbar) (hA₀ : 0 < A₀) (hN3 : 3 ≤ P.N)
    (hsT : P.t₁ ≤ T) (hν : ν < 1 / 3)
    (hQ : F.Q = e.initialScale) (hslow : e.initialScale ≤ P.N ^ (-(1 / 3 : ℝ) + ν))
    (hΘ : 0 < Θ) (hθ : pulseTheta P.N F.p F.Q ≤ Θ) :
    let D := ((F.c ^ 2)⁻¹ * F.Cq + (F.c ^ 3)⁻¹) * Θ ^ 2
    let W := ((F.Cq / F.c) ^ 2 + (2 / T) * (2 / F.c ^ 2) * F.c⁻¹ +
        F.qFactor * (F.c ^ 3)⁻¹ * (2 + Real.log F.Cq) ^ 2) * Θ ^ 2 / A₀
    (e.omega T Tbar A₀).real univ ≤ W * Real.log P.N * P.N ^ (1 / 3 + 2 * ν) ∧
    (e.dStar Tbar).real univ ≤ D * P.N ^ (3 * ν) ∧
    Θ⁻¹ * P.N ^ (-3 * ν) ≤ F.h ∧ F.c * P.N ^ (-3 * ν) ≤ pulseTheta P.N F.p F.Q := by
  dsimp only
  have hN1 : 1 < P.N := by linarith
  have hq : F.Q ≤ P.N ^ (-(1 / 3 : ℝ) + ν) := hQ.symm ▸ hslow
  have hq1 : F.Q < 1 := hq.trans_lt (by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt hN1 (show -(1 / 3 : ℝ) + ν < 0 by linarith))
  have hz : (0 : ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl, F.htau.1.trans F.htau.2⟩
  have hQr : P.r e.left e.right 0 ≤ F.Q := by
    rw [hQ] at hq1 ⊢
    change min 1 _ < _ at hq1
    unfold LocalEdge.initialScale GroupSystem.qScale
    rw [min_eq_right ((min_lt_iff.mp hq1).resolve_left (lt_irrefl _)).le]
    linarith only [norm_nonneg (P.vRel e.left e.right 0),
      inv_nonneg.mpr (Real.sqrt_nonneg (P.N * P.r e.left e.right 0))]
  have hcpr : F.c * F.p ≤ F.Q := by
    have hh := (F.hr 0 hz).1
    have hn : 0 ≤ F.c * (F.Q * |0 - F.tau|) := by positivity [F.hc, F.hQ]
    change F.c * (F.p + F.Q * |0 - F.tau|) ≤ _ at hh
    linarith only [hh, hn, hQr]
  have hpR : F.p ≤ F.c⁻¹ := by
    exact (le_div_iff₀ F.hc).2 (by rw [mul_comm]; exact hcpr.trans F.hQ1) |>.trans_eq (one_div _)
  have h₂ : P.N * F.Q ^ 2 ≤ P.N ^ (1 / 3 + 2 * ν) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ F.hQ.le hq 2) P.hN.le).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul P.hN.le]
    nth_rw 1 [← Real.rpow_one P.N]
    rw [← Real.rpow_add P.hN]
    congr 1
    norm_num
    ring
  have h₃ : P.N * F.Q ^ 3 ≤ P.N ^ (3 * ν) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ F.hQ.le hq 3) P.hN.le).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul P.hN.le]
    nth_rw 1 [← Real.rpow_one P.N]
    rw [← Real.rpow_add P.hN]
    congr 1
    norm_num
    ring
  let θ := pulseTheta P.N F.p F.Q
  have hθp : 0 < θ := by dsimp [θ, pulseTheta]; positivity [P.hN, F.hQ, F.p_pos]
  have heqW : F.Wscale = P.N * F.Q ^ 2 * θ ^ 2 := by
    unfold PulseProfile.Wscale pulseAmp θ pulseTheta
    field_simp [P.hN.ne', F.p_pos.ne', F.hQ.ne']
  have heqD : F.Dscale = P.N * F.Q ^ 3 * θ ^ 2 := by rw [F.Dscale_eq, heqW]; ring
  have hh : F.h = (P.N * F.Q ^ 3 * θ)⁻¹ := by
    unfold PulseProfile.h θ pulseTheta
    field_simp [P.hN.ne', F.p_pos.ne', F.hQ.ne']
  have hb : θ ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ hθp.le hθ 2
  let W := (F.Cq / F.c) ^ 2 + (2 / T) * (2 / F.c ^ 2) * F.c⁻¹ +
      F.qFactor * (F.c ^ 3)⁻¹ * (2 + Real.log F.Cq) ^ 2
  have hLf := log_pos_of_three_le hN3
  have hCq' := zero_lt_one.trans_le F.hCq
  have hWL := F.totalWeight_upper hT hA₀ hN3 hsT hpR
  rw [heqW] at hWL
  have hDL := (F.DStar_mass hTbar).2
  rw [heqD] at hDL
  rw [show (e.omega T Tbar A₀).real univ = P.totalWeight e.left e.right T A₀ from
    P.pulseWeightMeasure_real_univ _ _ F.h0 F.hsim F.hsep hT hTbar hA₀ hN3 hsT]
  refine ⟨hWL.trans ?_, hDL.trans ?_, ?_, ?_⟩
  · convert mul_le_mul_of_nonneg_left (mul_le_mul h₂ hb (sq_nonneg _) (by positivity))
      (show 0 ≤ W * (Real.log P.N / A₀) by
        dsimp [W]
        positivity [F.hc, F.hC, F.qFactor_pos]) using 1
    dsimp [W]
    ring
  · convert mul_le_mul_of_nonneg_left (mul_le_mul h₃ hb (sq_nonneg _) (by positivity))
      (show 0 ≤ (F.c ^ 2)⁻¹ * F.Cq + (F.c ^ 3)⁻¹ by positivity [F.hc]) using 1
    ring
  · rw [hh, show -3 * ν = -(3 * ν) by ring, Real.rpow_neg P.hN.le, ← mul_inv, mul_comm Θ]
    exact inv_anti₀ (by positivity [P.hN, F.hQ]) (mul_le_mul h₃ hθ hθp.le (by positivity))
  · change F.c * P.N ^ (-3 * ν) ≤ θ
    have hd : F.c * (P.N * F.p * F.Q ^ 2) ≤ P.N ^ (3 * ν) := by
      calc
        _ = (P.N * F.Q ^ 2) * (F.c * F.p) := by ring
        _ ≤ (P.N * F.Q ^ 2) * F.Q := mul_le_mul_of_nonneg_left hcpr (by positivity [P.hN])
        _ = P.N * F.Q ^ 3 := by ring
        _ ≤ _ := h₃
    rw [show -3 * ν = -(3 * ν) by ring, Real.rpow_neg P.hN.le]
    change F.c * (P.N ^ (3 * ν))⁻¹ ≤ 1 / (P.N * F.p * F.Q ^ 2)
    rw [← div_eq_mul_inv]
    exact (div_le_div_iff₀ (Real.rpow_pos_of_pos P.hN _) (by positivity [P.hN, F.hQ, F.p_pos])).2
      (by simpa only [one_mul] using hd)

set_option maxHeartbeats 2400000 in
/-- The physical fusion conclusion for sufficiently large particle count.
The isolation input is the heavy-edge implication in part (a). -/
theorem localFuse_of_bulk (B : ExtendedBackground) (β A₀ : ℝ)
    (hA₀ : 0 < A₀) (params : LocalTestParams) :
    ∃ ε D d : ℝ, 0 < ε ∧ 0 < D ∧ 0 < d ∧ ∃ N₀ : ℝ,
      ∀ {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
        {S : CharacteristicSample B.toVlasovBackground N Ω} {ω : Ω} {s : ℝ}
        {P : GroupSystem N} (hP : IsPhysicalSystem B.toVlasovBackground S ω s P)
        {G : SimpleGraph (Fin N)},
        (∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
          FormsBulkTestGroupOn B.toVlasovBackground P s (bulkKStar β) U) →
        N₀ ≤ P.N → 3 ≤ P.N → NoStrictPhysicalLocalTests P params B.T B.Tbar A₀ →
        (∀ e : LocalEdge P, P.N ^ (2 * params.lam) ≤ (e.omega B.T B.Tbar A₀).real univ →
          e.IsolatedAtSpeed B.toVlasovBackground ε) →
        (∀ e : LocalEdge P, e.initialScale ≤ P.N ^ (-(1 / 3 : ℝ) + params.nu) →
          e.IsolatedAtSpeed B.toVlasovBackground ε ∧
          P.N ^ (1 / 3 - 5 * params.nu) ≤ (e.omega B.T B.Tbar A₀).real univ ∧
          (e.omega B.T B.Tbar A₀).real univ ≤ P.N ^ (1 / 3 + 3 * params.nu) ∧
          (e.dStar B.Tbar).real univ ≤ D * P.N ^ (3 * params.nu) ∧
          (∃ F : PulseProfile P e.left e.right, F.Q = e.initialScale ∧
            d * P.N ^ (-3 * params.nu) ≤ F.h ∧
            d * P.N ^ (-3 * params.nu) ≤ pulseTheta P.N F.p F.Q) ∧
          (∀ f, e.Adj f → (f.omega B.T B.Tbar A₀).real univ ≤ P.N ^ (1 / 3 - params.rho / 2))) ∧
        IsMatching LocalEdge.Adj {e : LocalEdge P | e.initialScale ≤ P.N ^ (-(1 / 3 : ℝ) + params.nu)} := by
  obtain ⟨ε, c, C, Cq, Θ, hε, hc, hC, hCq, hΘ, hprofile⟩ := localProfiles_of_bulk B β
  let D := ((c ^ 2)⁻¹ * Cq + (c ^ 3)⁻¹) * Θ ^ 2
  let W := ((Cq / c) ^ 2 + (2 / B.T) * (2 / c ^ 2) * c⁻¹ +
    (Cq * (1 + Real.log Cq) ^ 2) * (c ^ 3)⁻¹ * (2 + Real.log Cq) ^ 2) * Θ ^ 2 / A₀
  have hCq' := zero_lt_one.trans_le hCq
  have hW : 0 < W := by dsimp [W]; positivity [B.hT]
  have hρ : 0 < params.rho / 2 - 2 * params.nu := by
    linarith [params.five_nu_lt_half_rho, params.hnu_pos]
  obtain ⟨N₀, hlarge⟩ := Filter.eventually_atTop.1
    ((eventually_log_lt_power params.hnu_pos hA₀).and
      ((eventually_log_lt_power params.hnu_pos hW).and
        ((tendsto_rpow_atTop hρ).eventually (Filter.eventually_ge_atTop (4 : ℝ)))))
  refine ⟨ε, D, min Θ⁻¹ c, hε, by dsimp [D]; positivity, lt_min (by positivity) hc, N₀, ?_⟩
  intro N Ω _ S ω s P hP G hgroups hN hN3 htest hiso
  obtain ⟨hlog₁, hlog₂, hpow⟩ := hlarge P.N hN
  have hN1 : 1 ≤ P.N := by linarith
  have hν : params.nu < 1 / 3 := by
    have hl := params.hlam_lt
    norm_num at hl
    linarith [params.hnu_lt]
  have hlam_num : 2 * params.lam ≤ 1 / 3 - 5 * params.nu := by
    have hl := params.hlam_lt
    norm_num at hl
    linarith [params.hnu_lt]
  obtain ⟨hLower, hNb, hMatch⟩ := htest.fuse_neighbors hP.2.2.1 B.hT B.hTbar hA₀ hN3 hlog₁.le hpow
  refine ⟨?_, hMatch⟩
  intro e he
  have hlow := hLower e he
  have hie := hiso e ((Real.rpow_le_rpow_of_exponent_le hN1 hlam_num).trans hlow)
  obtain ⟨F, hQ, hFc, hFC, hFq, hθ⟩ := hprofile hP hgroups e hie
  have hBounds := localFuse_profile e F B.hT B.hTbar hA₀ hN3 (hP.2.2.2.1 ▸ hP.2.1) hν hQ he hΘ hθ
  dsimp only at hBounds
  rw [show F.qFactor = Cq * (1 + Real.log Cq) ^ 2 by unfold PulseProfile.qFactor; rw [hFq],
    hFc, hFq] at hBounds
  obtain ⟨hupper, hD, hh, hθlo⟩ := hBounds
  refine ⟨hie, hlow, ?_, hD, ⟨F, hQ, ?_, ?_⟩, hNb e he⟩
  · exact hupper.trans ((mul_le_mul_of_nonneg_right hlog₂.le (Real.rpow_nonneg P.hN.le _)).trans_eq
      (by rw [← Real.rpow_add P.hN]; congr 1; ring))
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (Real.rpow_nonneg P.hN.le _)).trans hh
  · exact (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.rpow_nonneg P.hN.le _)).trans hθlo

end CoulombR3.Section2
