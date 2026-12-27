import CoulombR3.Section2.RepeatPhysical
import CoulombR3.Section2.PulseWidth
open MeasureTheory Set Filter
open scoped Interval ENNReal
namespace CoulombR3.Section2
open CoulombR3.Section1
set_option maxHeartbeats 2400000 in
theorem pulse_minimum_profile (B : ExtendedBackground) (β : ℝ) :
    ∃ ε c C Cq Θ : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧ 1 ≤ Cq ∧ 0 < Θ ∧
      ∀ {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
        {S : CharacteristicSample B.toVlasovBackground N Ω} {ω : Ω} {s : ℝ}
        {P : GroupSystem N} (hP : IsPhysicalSystem B.toVlasovBackground S ω s P)
        {G : SimpleGraph (Fin N)},
        (∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
          FormsBulkTestGroupOn B.toVlasovBackground P s (bulkKStar β) U) →
        ∀ e : LocalEdge P, e.IsolatedAtSpeed B.toVlasovBackground ε →
          ∀ τ ∈ Icc 0 P.t₁, (∀ t ∈ Icc 0 P.t₁, P.r e.left e.right τ ≤ P.r e.left e.right t) →
          ∃ F : PulseProfile P e.left e.right,
            F.tau = τ ∧ F.Q = e.initialScale ∧ F.c = c ∧ F.C = C ∧ F.Cq = Cq ∧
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
  intro N Ω _ S ω s P hP graph hgroups e he τ hτ hmin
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
  rw [← hZs] at hτ hmin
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
  obtain ⟨F, htau, _, hθ, hFc, hFC, hFq⟩ :=
    Z.exists_physicalPulseProfile_uniform B P e.left e.right hZs rfl hP.2.2.1 e.property.2
      (fun _ _ => rfl) (fun _ _ => rfl) hP.2.1 hR hI hIR hτ (fun t ht => hmin t ht)
      (hZs.symm ▸ hu) rfl hrawZ hIs hE hε₀ hε₁ hε₂ hε₃
  have hFc' : F.c = c := hFc
  have hFC' : F.C = C := hFC
  have hFq' : F.Cq = Cq := hFq
  have hθ' : pulseTheta P.N F.p F.Q ≤ H / 2 := hθ
  have hp : F.withInitialSpeed.p = F.p := rfl
  have hZen : (0 : ℝ) ∈ Icc 0 P.t₁ := hZs ▸ hz0
  obtain ⟨hlo, _⟩ := F.hq 0 hZen
  have hLo : F.Q / Cq ≤ e.initialScale := by rw [← hFq']; exact hlo
  refine ⟨F.withInitialSpeed, htau, rfl, ?_, ?_, ?_, ?_⟩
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


theorem PulseProfile.width_of_raw {n : ℕ} {P : GroupSystem n} {i j : Fin n}
    (F : PulseProfile P i j) {R : ℝ} (hR : 1 ≤ R) (hp : F.p ≤ R) :
    F.h ≤ R * F.Cq := by
  have hpq : F.p ≤ R * P.qScale i j F.tau := by
    unfold GroupSystem.qScale
    rw [mul_min_of_nonneg _ _ (zero_le_one.trans hR)]
    apply le_min (by simpa using hp)
    have hh : F.p ≤ P.r i j F.tau + ‖P.vRel i j F.tau‖ + (Real.sqrt (P.N * P.r i j F.tau))⁻¹ :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
    exact hh.trans (le_mul_of_one_le_left (F.p_pos.le.trans hh) hR)
  rw [PulseProfile.h, div_le_iff₀ F.hQ,mul_assoc]
  exact hpq.trans (mul_le_mul_of_nonneg_left (F.hq _ F.htau).2 (zero_le_one.trans hR))

/-- All mass, moment, density and tail conclusions with constants independent of A₀. -/
theorem PulseProfile.pulse_bounds {n : ℕ} {P : GroupSystem n} {i j : Fin n}
    (F : PulseProfile P i j) {T Tbar A₀ R : ℝ} (hT : 0 < T) (ht : 0 < Tbar)
    (ha : 0 < A₀) (hn : 3 ≤ P.N) (hs : P.t₁ ≤ T) (hR : 1 ≤ R) (hp : F.p ≤ R) :
    (min ((8 * F.C ^ 3)⁻¹) ((4 * F.C ^ 2 * F.Cq)⁻¹) * F.Dscale ≤
        (P.pulseDStarMeasure i j Tbar).real univ ∧
      (P.pulseDStarMeasure i j Tbar).real univ ≤
        ((F.c ^ 2)⁻¹ * F.Cq + (F.c ^ 3)⁻¹) * F.Dscale) ∧
    ((A₀ * Real.log P.N)⁻¹ *
      (min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹) * F.Wscale)
        ≤ P.totalWeight i j T A₀) ∧
    (P.totalWeight i j T A₀ ≤
      ((F.Cq / F.c) ^ 2 + (2 / T) * (2 / F.c ^ 2) * R +
        F.qFactor * (F.c ^ 3)⁻¹ * (2 + Real.log F.Cq) ^ 2) *
          (Real.log P.N / A₀) * F.Wscale) ∧
    (P.I_int i j (Icc 0 P.t₁) ≤ (2 / F.c ^ 2) * pulseTheta P.N F.p F.Q * F.Q ∧
      (∫ t in Icc (0 : ℝ) P.t₁, |t - F.tau| / (P.N * P.r i j t ^ 3)) ≤
        (F.c ^ 3)⁻¹ * pulseTheta P.N F.p F.Q) ∧
    (let K := min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹)
    let Cinit := (F.Cq / F.c) ^ 2 / min (Tbar / (R * F.Cq)) (F.c / F.Cq)
    let Cpos := (2 / T) * (R * F.Cq) / F.c ^ 2 + F.qFactor * (F.c ^ 3)⁻¹ * (2 + Real.log F.Cq) ^ 2
    P.pulseWeightMeasure i j T Tbar A₀ ≤
      ENNReal.ofReal ((Cinit + Cpos) / K * Real.log P.N ^ 2 *
        (P.totalWeight i j T A₀ / F.h)) • volume) ∧
    (∀ M : ℝ, 1 ≤ M →
    let K := min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹)
    let Cinit := (F.Cq / F.c) ^ 2 * (1 + F.C * F.Cq) ^ 2
    let Csing := F.qFactor * (F.c ^ 3)⁻¹ * ((8 * F.C ^ 3) * F.qFactor)
    (P.pulseWeightMeasure i j T Tbar A₀).real {t | M * F.h < |t - F.tau|} ≤
      (((Cinit / K + Csing) * (M ^ 2)⁻¹) +
        (2 / T) * (2 / F.c ^ 2) / K * Real.log P.N * (F.p * F.Q)) *
          P.totalWeight i j T A₀) :=
  ⟨F.DStar_mass ht,F.totalWeight_lower hT ha hn hs,F.totalWeight_upper hT ha hn hs hp,
    F.impulse_moment,F.weightMeasure_density_upper hT ht ha hn hs (F.width_of_raw hR hp),
    fun _ hm => F.weightMeasure_tail hT ht ha hn hs hm⟩
end CoulombR3.Section2
