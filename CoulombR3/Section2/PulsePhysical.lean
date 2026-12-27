import CoulombR3.Section2.PulseMass

/-! Relate the physical pair phase to the time-measure profile. -/

open Set MeasureTheory
open scoped Interval

namespace CoulombR3.Section2
open CoulombR3.Section1

private theorem IsolatedPair.phaseScale_energy_upper (P : IsolatedPair) {t R : ℝ}
    (ht : t ∈ Icc 0 P.s) (hR : 1 ≤ R) (hraw : P.rawPhaseScale t ≤ R) :
    P.energyH t ≤ 4 * R ^ 2 * P.phaseScale t ^ 2 + (P.ε₀ * P.Q) ^ 2 := by
  have hr0 := (P.r_pos ht).le
  have hsqrt : 0 ≤ (Real.sqrt (P.N * P.r t))⁻¹ := by positivity
  have hraw0 : 0 ≤ P.rawPhaseScale t := by
    unfold IsolatedPair.rawPhaseScale
    positivity
  have hR' : P.rawPhaseScale t ≤ R * P.phaseScale t := by
    by_cases h : P.rawPhaseScale t ≤ 1
    · rw [IsolatedPair.phaseScale, min_eq_right h]
      exact le_mul_of_one_le_left hraw0 hR
    · rw [IsolatedPair.phaseScale, min_eq_left (le_of_not_ge h), mul_one]
      exact hraw
  dsimp [IsolatedPair.rawPhaseScale] at hR'
  have hr : P.r t ≤ R * P.phaseScale t := by linarith [norm_nonneg (P.v t)]
  have hv : ‖P.v t‖ ≤ R * P.phaseScale t := by linarith
  have hs : (Real.sqrt (P.N * P.r t))⁻¹ ≤ R * P.phaseScale t := by
    linarith [norm_nonneg (P.v t)]
  have hu : ‖P.u t‖ ≤ R * P.phaseScale t + P.ε₀ * P.Q := by
    have heq : P.u t = P.v t - P.g t := by rw [P.hv_eq t ht, add_sub_cancel_right]
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add hv (P.hg_le t ht))
  have hs₂ := pow_le_pow_left₀ hsqrt hs 2
  rw [inv_pow, Real.sq_sqrt (mul_nonneg P.hN.le hr0)] at hs₂
  unfold IsolatedPair.energyH
  simp only [div_eq_mul_inv]
  nlinarith only [hs₂, pow_le_pow_left₀ hr0 hr 2, pow_le_pow_left₀ (norm_nonneg _) hu 2,
    sq_nonneg (R * P.phaseScale t - P.ε₀ * P.Q)]

/-- Convert the two-sided effective energy comparison to the actual
clipped speed scale, using the uniform bound on the raw phase. -/
theorem IsolatedPair.phaseScale_comparison (P : IsolatedPair)
    {R η B : ℝ} (hR : 1 ≤ R) (hη : 0 < η) (hB : 0 ≤ B)
    (hε₁ : P.ε₀ ≤ 1) (hε₂ : P.ε₀ ^ 2 ≤ η / 2)
    (hraw : ∀ t ∈ Icc 0 P.s, P.rawPhaseScale t ≤ R)
    (hlo : ∀ t ∈ Icc 0 P.s, η * P.Q ^ 2 ≤ P.energyH t)
    (hhi : ∀ t ∈ Icc 0 P.s, P.energyH t ≤ B * P.Q ^ 2) :
    let K := max 1 (max (Real.sqrt (12 * B + 6)) (Real.sqrt (8 * R ^ 2 / η)))
    ∀ t ∈ Icc 0 P.s, P.Q / K ≤ P.phaseScale t ∧ P.phaseScale t ≤ K * P.Q := by
  dsimp only
  let K := max 1 (max (Real.sqrt (12 * B + 6)) (Real.sqrt (8 * R ^ 2 / η)))
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left ..)
  have hQ := P.hQ
  have hε₁' : (P.ε₀ * P.Q) ^ 2 ≤ P.Q ^ 2 := by
    refine pow_le_pow_left₀ (mul_nonneg P.hε₀ hQ.le) ?_ 2
    simpa using mul_le_mul_of_nonneg_right hε₁ hQ.le
  have hε₂' : (P.ε₀ * P.Q) ^ 2 ≤ (η / 2) * P.Q ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hε₂ (sq_nonneg _)
  intro t ht
  have hraw0 : 0 ≤ P.rawPhaseScale t := by
    unfold IsolatedPair.rawPhaseScale
    positivity [P.r_pos ht]
  have ht₀ : 0 ≤ P.phaseScale t := le_min zero_le_one hraw0
  constructor
  · have hl : P.Q ^ 2 ≤ (8 * R ^ 2 / η) * P.phaseScale t ^ 2 := by
      have h : P.Q ^ 2 ≤ (8 * R ^ 2 * P.phaseScale t ^ 2) / η :=
        (le_div_iff₀ hη).2 (by
          nlinarith only [hlo t ht, P.phaseScale_energy_upper ht hR (hraw t ht), hε₂'])
      exact h.trans_eq (by ring)
    have hK' : Real.sqrt (8 * R ^ 2 / η) ≤ K :=
      (le_max_right ..).trans (le_max_right ..)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hK' 2
    rw [Real.sq_sqrt (by positivity : 0 ≤ 8 * R ^ 2 / η)] at hsq
    rw [div_le_iff₀ hK, mul_comm]
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [mul_pow]
    exact hl.trans (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
  · have hh : P.phaseScale t ^ 2 ≤ (12 * B + 6) * P.Q ^ 2 := by
      nlinarith only [P.phaseScale_sq_le_energy ht, hhi t ht, hε₁']
    have hK' : Real.sqrt (12 * B + 6) ≤ K :=
      (le_max_left ..).trans (le_max_right ..)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hK' 2
    rw [Real.sq_sqrt (by positivity : 0 ≤ 12 * B + 6)] at hsq
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [mul_pow]
    exact hh.trans (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))

/-- Use the radial law of the corrected dynamics to construct the profile
of the actual group-system measures. -/
noncomputable def IsolatedPair.physicalPulseProfile
    (P : IsolatedPair) (B : ExtendedBackground) {k : ℕ} (S : GroupSystem k) (i j : Fin k)
    (hs : P.s = S.t₁) (hN : P.N = S.N) (h0 : S.t₀ = 0) (hsim : S.sim i j)
    (hy : ∀ t ∈ Icc 0 P.s, P.y t = S.x i t - S.x j t)
    (hv : ∀ t ∈ Icc 0 P.s, P.v t = S.vRel i j t)
    (hsT : P.s ≤ B.T) {R η H τ : ℝ} (hR : 1 ≤ R) (hη : 0 < η) (hH : 0 ≤ H)
    (hQ : P.Q ≤ 1) (hτ : τ ∈ Icc 0 P.s) (hmin : ∀ t ∈ Icc 0 P.s, P.r τ ≤ P.r t)
    (hε₁ : P.ε₀ ≤ 1) (hε₂ : P.ε₀ ^ 2 ≤ η / 2)
    (hε₃ : 5 * P.ε₀ * (1 + 2 * H) + (17 / 4 : ℝ) * P.ε₀ ^ 2 ≤ η / 4)
    (hraw : ∀ t ∈ Icc 0 P.s, P.rawPhaseScale t ≤ R)
    (hlo : ∀ t ∈ Icc 0 P.s, η * P.Q ^ 2 ≤ P.energyH t)
    (hhi : ∀ t ∈ Icc 0 P.s, P.energyH t ≤ H * P.Q ^ 2)
    (hE : ∀ t ∈ Icc 0 P.s, ‖P.E t‖ ≤ B.D0 t * P.r t) : PulseProfile S i j := by
  let M := 1 + 2 * H
  let Dmax := ∫ t in Icc (0 : ℝ) B.T, B.D0 t
  let A := 2 * (7 + 10 * Dmax) * M / η
  let K := max 1 (max (Real.sqrt (12 * H + 6)) (Real.sqrt (8 * R ^ 2 / η)))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hDmax : 0 ≤ Dmax := integral_nonneg B.hD0_nn
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hQp := P.hQ
  have hH' : 2 * H ≤ M ^ 2 := by dsimp [M]; nlinarith [sq_nonneg H]
  have hr' (t : ℝ) (ht : t ∈ Icc 0 P.s) : P.r t = S.r i j t := by
    simp only [IsolatedPair.r, GroupSystem.r, hy t ht]
  have hq' (t : ℝ) (ht : t ∈ Icc 0 P.s) : P.phaseScale t = S.qScale i j t := by
    simp only [IsolatedPair.phaseScale, IsolatedPair.rawPhaseScale, GroupSystem.qScale,
      hr' t ht, hN, hv t ht]
  have hcomp (t : ℝ) (ht : t ∈ Icc 0 P.s) :
      ‖P.u t‖ ≤ M * P.Q ∧ P.r t ≤ M * P.Q := by
    have h := hhi t ht
    have hinv : 0 ≤ 2 / (P.N * P.r t) := by positivity [P.hN, P.r_pos ht]
    unfold IsolatedPair.energyH at h
    have hM2 := mul_le_mul_of_nonneg_right hH' (sq_nonneg P.Q)
    have hp : 0 ≤ M * P.Q := by positivity
    refine ⟨le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hp ?_,
      le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hp ?_⟩ <;>
      rw [mul_pow] <;> nlinarith only [h, hinv, hM2, mul_nonneg hH (sq_nonneg P.Q),
        sq_nonneg (P.r t), sq_nonneg ‖P.u t‖]
  have hrad := P.radial_law_of_energy B hsT hη hM hτ hmin hlo
    (fun t ht => (hcomp t ht).1) (fun t ht => (hcomp t ht).2) hε₃ hE
  have hspeed := P.phaseScale_comparison hR hη hH hε₁ hε₂ hraw hlo hhi
  refine ⟨τ, P.Q, (1 + 2 * A)⁻¹, max 1 (M + P.ε₀), K, hs ▸ hτ, P.hQ, hQ,
    by positivity, zero_lt_one.trans_le (le_max_left ..), le_max_left .., h0, hsim, ?_, ?_, ?_⟩
  · intro t ht
    rw [← hs] at ht
    rw [← hr' t ht]
    exact P.r_pos ht
  · intro t ht
    rw [← hs] at ht
    simpa only [hr' τ hτ, hr' t ht] using hrad t ht
  · intro t ht
    rw [← hs] at ht
    simpa only [hq' t ht] using hspeed t ht

/-- The reference hit and an impulse bound at the maximal speed scale give
the profile and the bound on the turning parameter. -/
theorem IsolatedPair.exists_physicalPulseProfile_uniform
    (P : IsolatedPair) (B : ExtendedBackground) {k : ℕ} (S : GroupSystem k) (i j : Fin k)
    (hs : P.s = S.t₁) (hN : P.N = S.N) (h0 : S.t₀ = 0) (hsim : S.sim i j)
    (hy : ∀ t ∈ Icc 0 P.s, P.y t = S.x i t - S.x j t)
    (hv : ∀ t ∈ Icc 0 P.s, P.v t = S.vRel i j t)
    (hsT : P.s ≤ B.T) {R C τ t₀ : ℝ} (hR : 1 ≤ R) (hC : 24 ≤ C)
    (hCR : 4 * (R + 1) ^ 2 ≤ C)
    (hτ : τ ∈ Icc 0 P.s) (hmin : ∀ t ∈ Icc 0 P.s, P.r τ ≤ P.r t)
    (ht₀ : t₀ ∈ Icc 0 P.s) (hq : P.phaseScale t₀ = P.Q)
    (hraw : ∀ t ∈ Icc 0 P.s, P.rawPhaseScale t ≤ R)
    (hI : ∀ tm ∈ Icc 0 P.s, (∀ t ∈ Icc 0 P.s, P.phaseScale t ≤ P.phaseScale tm) →
      (∫ t in (0 : ℝ)..P.s, (P.N * P.r t ^ 2)⁻¹) ≤ C * P.phaseScale tm)
    (hE : ∀ t ∈ Icc 0 P.s, ‖P.E t‖ ≤ B.D0 t * P.r t)
    (hε₀ : P.ε₀ ≤ 1 / 4) :
    let G := Real.exp (3 + P.D₀)
    let K := 1 + C * ((C + 2) * G + 1) + 2 * C ^ 2 * G
    let F := 2 + 2 * C * K
    let η := (2 * C * G)⁻¹
    let H := (C + F) * G
    P.ε₀ * F * (2 * C * G) ≤ 1 → P.ε₀ ^ 2 ≤ η / 2 →
    5 * P.ε₀ * (1 + 2 * H) + (17 / 4 : ℝ) * P.ε₀ ^ 2 ≤ η / 4 →
    ∃ profile : PulseProfile S i j, profile.tau = τ ∧ profile.Q = P.Q ∧
      pulseTheta S.N profile.p profile.Q ≤ H / 2 ∧
      profile.c = (1 + 2 * (2 * (7 + 10 * (∫ t in Icc (0 : ℝ) B.T, B.D0 t)) *
        (1 + 2 * H) / η))⁻¹ ∧
      profile.C = max 1 ((1 + 2 * H) + P.ε₀) ∧
      profile.Cq = max 1 (max (Real.sqrt (12 * H + 6)) (Real.sqrt (8 * R ^ 2 / η))) := by
  dsimp only
  let G := Real.exp (3 + P.D₀)
  let K := 1 + C * ((C + 2) * G + 1) + 2 * C ^ 2 * G
  let F := 2 + 2 * C * K
  let η := (2 * C * G)⁻¹
  let H := (C + F) * G
  intro hε₁ hε₂ hε₃
  have hC' : 1 ≤ C := by linarith
  have hC0 : 0 < C := by linarith
  have hG : 0 < G := Real.exp_pos _
  have hK : 0 < K := by dsimp [K]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hε : P.ε₀ ≤ 1 := by linarith
  have hQ : P.Q ≤ 1 := hq ▸ (min_le_left _ _)
  have hqcont : ContinuousOn P.phaseScale (Icc 0 P.s) := by
    unfold IsolatedPair.phaseScale IsolatedPair.rawPhaseScale
    exact continuousOn_const.inf ((P.r_cont.add P.hv_cont.norm).add
      ((continuousOn_const.mul P.r_cont).sqrt.inv₀ (fun t ht =>
        (Real.sqrt_pos.2 (mul_pos P.hN (P.r_pos ht))).ne')))
  obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, ht₀⟩ hqcont
  have hU : 0 ≤ P.phaseScale tm := by
    unfold IsolatedPair.phaseScale IsolatedPair.rawPhaseScale
    positivity [P.r_pos htm]
  obtain ⟨hRef₁, hRef₂⟩ := P.reference_energy_bounds ht₀ hR (hraw t₀ ht₀) hq hε₀
  have hLo := hRef₁.trans (mul_le_mul_of_nonneg_right hC (P.energyH_pos ht₀).le)
  have hHi := hRef₂.trans (mul_le_mul_of_nonneg_right hCR (sq_nonneg P.Q))
  have hMax : P.phaseScale tm ^ 2 ≤ C * (P.energyH tm + (P.ε₀ * P.Q) ^ 2) :=
    (P.phaseScale_sq_le_energy htm).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right hC
        (add_nonneg (P.energyH_pos htm).le (sq_nonneg (P.ε₀ * P.Q))),
        sq_nonneg (P.ε₀ * P.Q), (P.energyH_pos htm).le])
  obtain ⟨_, hupper, hlower⟩ := P.energy_comparison_of_reference
    (hsT.trans B.hT_le_one) hU hC' hε ht₀ htm (hI tm htm hmax) hLo hHi hMax
  have hlow : ∀ t ∈ Icc 0 P.s, η * P.Q ^ 2 ≤ P.energyH t := by
    intro t ht
    rw [show η * P.Q ^ 2 = P.Q ^ 2 / (2 * C * G) by unfold η; ring]
    exact hlower hε₁ t ht
  let profile := P.physicalPulseProfile B S i j hs hN h0 hsim hy hv hsT hR hη hH
    hQ hτ hmin hε hε₂ hε₃ hraw hlow hupper hE
  refine ⟨profile, rfl, rfl, ?_, rfl, rfl, rfl⟩
  have hp : profile.p = P.r τ := by
    change S.r i j τ = P.r τ
    simp only [IsolatedPair.r, GroupSystem.r, hy τ hτ]
  change pulseTheta S.N profile.p P.Q ≤ H / 2
  rw [hp, ← hN]
  have h := hupper τ hτ
  have h₁ : 2 / (P.N * P.r τ) ≤ H * P.Q ^ 2 := by
    unfold IsolatedPair.energyH at h
    linarith only [h, sq_nonneg ‖P.u τ‖, sq_nonneg (P.r τ)]
  unfold pulseTheta
  have hNr := mul_pos P.hN (P.r_pos hτ)
  have hθ : (P.N * P.r τ * P.Q ^ 2)⁻¹ = (2 / (P.N * P.r τ)) / (2 * P.Q ^ 2) := by
    have := P.hQ.ne'
    field_simp
  rw [one_div, hθ]
  apply (div_le_iff₀ (by positivity [P.hQ] : 0 < 2 * P.Q ^ 2)).2
  linarith only [h₁]

theorem IsolatedPair.exists_physicalPulseProfile
    (P : IsolatedPair) (B : ExtendedBackground) {k : ℕ} (S : GroupSystem k) (i j : Fin k)
    (hs : P.s = S.t₁) (hN : P.N = S.N) (h0 : S.t₀ = 0) (hsim : S.sim i j)
    (hy : ∀ t ∈ Icc 0 P.s, P.y t = S.x i t - S.x j t)
    (hv : ∀ t ∈ Icc 0 P.s, P.v t = S.vRel i j t)
    (hsT : P.s ≤ B.T) {R C τ t₀ : ℝ} (hR : 1 ≤ R) (hC : 24 ≤ C)
    (hCR : 4 * (R + 1) ^ 2 ≤ C)
    (hτ : τ ∈ Icc 0 P.s) (hmin : ∀ t ∈ Icc 0 P.s, P.r τ ≤ P.r t)
    (ht₀ : t₀ ∈ Icc 0 P.s) (hq : P.phaseScale t₀ = P.Q)
    (hraw : ∀ t ∈ Icc 0 P.s, P.rawPhaseScale t ≤ R)
    (hI : ∀ tm ∈ Icc 0 P.s, (∀ t ∈ Icc 0 P.s, P.phaseScale t ≤ P.phaseScale tm) →
      (∫ t in (0 : ℝ)..P.s, (P.N * P.r t ^ 2)⁻¹) ≤ C * P.phaseScale tm)
    (hE : ∀ t ∈ Icc 0 P.s, ‖P.E t‖ ≤ B.D0 t * P.r t)
    (hε₀ : P.ε₀ ≤ 1 / 4) :
    let G := Real.exp (3 + P.D₀)
    let K := 1 + C * ((C + 2) * G + 1) + 2 * C ^ 2 * G
    let F := 2 + 2 * C * K
    let η := (2 * C * G)⁻¹
    let H := (C + F) * G
    P.ε₀ * F * (2 * C * G) ≤ 1 → P.ε₀ ^ 2 ≤ η / 2 →
    5 * P.ε₀ * (1 + 2 * H) + (17 / 4 : ℝ) * P.ε₀ ^ 2 ≤ η / 4 →
    ∃ profile : PulseProfile S i j, profile.tau = τ ∧ profile.Q = P.Q ∧
      pulseTheta S.N profile.p profile.Q ≤ H / 2 := by
  dsimp only
  intro hε₁ hε₂ hε₃
  obtain ⟨profile, ht, hq', hθ, _, _, _⟩ := P.exists_physicalPulseProfile_uniform B S i j
    hs hN h0 hsim hy hv hsT hR hC hCR hτ hmin ht₀ hq hraw hI hE hε₀ hε₁ hε₂ hε₃
  exact ⟨profile, ht, hq', hθ⟩

/-- The shell estimate of §1 supplies the impulse premise of the
isolated-pair profile uniformly on test groups. -/
theorem IsolatedPair.exists_scaleImpulse_of_testGroup
    (k_star : ℕ) (L₀ G C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hG : 0 ≤ G) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k : ℕ}, k ≤ k_star → ∀ (TG : TestGroup k),
      TG.L₀ = L₀ → TG.G = G → TG.C₀ = C₀ → TG.Emax = Emax →
      ∀ (P : IsolatedPair) (i j : Fin k), TG.sim i j → P.s = TG.t₁ → P.N = TG.N →
        (∀ t ∈ Icc 0 P.s, P.r t = TG.r i j t) →
        (∀ t ∈ Icc 0 P.s, P.phaseScale t = TG.qScale i j t) →
        ∀ tm ∈ Icc 0 P.s, (∀ t ∈ Icc 0 P.s, P.phaseScale t ≤ P.phaseScale tm) →
          (∫ t in (0 : ℝ)..P.s, (P.N * P.r t ^ 2)⁻¹) ≤ C * P.phaseScale tm := by
  obtain ⟨C, hC, hmain⟩ := TestGroup.lemma_1_2_with_scale_impulse k_star L₀ G C₀ Emax
    hL₀ hG hC₀ hEmax
  refine ⟨C, hC, ?_⟩
  intro k hk TG hL hGG hCC hEE P i j hsim hs hN hr hq tm htm hmax
  have hJ : Icc 0 P.s = TG.J := by rw [GroupSystem.J, TG.ht₀, hs]
  have htm' : tm ∈ TG.J := hJ ▸ htm
  have hpos : 0 ≤ P.phaseScale tm := by
    rw [hq tm htm]
    exact (TG.qScale_pos hsim htm').le
  have huse := (hmain k hk TG hL hGG hCC hEE).2.2.2.2.2 i j hsim
    (Icc 0 P.s) measurableSet_Icc (by rw [hJ]) (P.phaseScale tm) hpos
    (fun t ht => hq t ht ▸ hmax t ht)
  have heq : (∫ t in (0 : ℝ)..P.s, (P.N * P.r t ^ 2)⁻¹) =
      TG.I_int i j (Icc 0 P.s) := by
    rw [intervalIntegral.integral_of_le P.hs, ← integral_Icc_eq_integral_Ioc]
    change _ = TG.N⁻¹ * ∫ t in Icc (0 : ℝ) P.s, (TG.r i j t ^ 2)⁻¹
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc (fun t ht => by rw [hr t ht, hN, mul_inv])
  exact heq.trans_le huse

namespace PulseProfile

variable {k : ℕ} {P : GroupSystem k} {i j : Fin k} (F : PulseProfile P i j)

/-- Replacing the reference speed by the actual initial speed gives
another profile of the same physical measures. -/
noncomputable def withInitialSpeed : PulseProfile P i j := by
  have hzero : (0 : ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl, F.htau.1.trans F.htau.2⟩
  have hQ := F.hQ
  have hCq : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  have hC := F.hC
  have hc := F.hc
  have hq0 := P.qScale_pos_of_r_pos (F.hsep 0 hzero)
  obtain ⟨hql, hqu⟩ := F.hq 0 hzero
  refine ⟨F.tau, P.qScale i j 0, F.c / F.Cq, F.C * F.Cq, F.Cq ^ 2, F.htau, hq0,
    min_le_left .., by positivity, by positivity, one_le_pow₀ F.hCq, F.h0, F.hsim, F.hsep, ?_, ?_⟩
  · intro t ht
    have hp := F.p_pos
    have hh : P.qScale i j 0 / F.Cq ≤ F.Q :=
      (div_le_iff₀ hCq).2 (mul_comm F.Q F.Cq ▸ hqu)
    have hh' : F.Q ≤ F.Cq * P.qScale i j 0 :=
      ((div_le_iff₀ hCq).1 hql).trans_eq (mul_comm ..)
    change (F.c / F.Cq) * (F.p + P.qScale i j 0 * |t - F.tau|) ≤ _ ∧
      _ ≤ (F.C * F.Cq) * (F.p + P.qScale i j 0 * |t - F.tau|)
    obtain ⟨hl, hu⟩ := F.hr t ht
    have h₁ : F.p / F.Cq ≤ F.p :=
      (div_le_iff₀ hCq).2 (le_mul_of_one_le_right hp.le F.hCq)
    have h₂ : F.p ≤ F.Cq * F.p := le_mul_of_one_le_left hp.le F.hCq
    exact ⟨(show _ ≤ F.c * (F.p + F.Q * |t - F.tau|) from by
      calc
        _ = F.c * (F.p / F.Cq + (P.qScale i j 0 / F.Cq) * |t - F.tau|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (add_le_add h₁ (mul_le_mul_of_nonneg_right hh (abs_nonneg _))) hc.le).trans hl,
      hu.trans (by
        calc
          _ ≤ F.C * (F.Cq * F.p + (F.Cq * P.qScale i j 0) * |t - F.tau|) :=
            mul_le_mul_of_nonneg_left
              (add_le_add h₂ (mul_le_mul_of_nonneg_right hh' (abs_nonneg _))) hC.le
          _ = _ := by ring)⟩
  · intro t ht
    obtain ⟨hl, hu⟩ := F.hq t ht
    refine ⟨?_, ?_⟩
    · refine (show P.qScale i j 0 / F.Cq ^ 2 ≤ F.Q / F.Cq from ?_).trans hl
      apply (div_le_iff₀ (sq_pos_of_pos hCq)).2
      convert hqu using 1
      field_simp
    · refine hu.trans ?_
      have h := mul_le_mul_of_nonneg_left hql (sq_nonneg F.Cq)
      convert h using 1
      field_simp

/-- The hard-edge scale arithmetic now uses the upper bound on the actual
pulse weight. -/
theorem hardpredict_scales {T A₀ R C : ℝ} (hT : 0 < T) (hA₀ : 0 < A₀)
    (hN3 : 3 ≤ P.N) (hsT : P.t₁ ≤ T) (hR : F.p ≤ R) (hC : 0 < C)
    (hbound : (F.Cq / F.c) ^ 2 + (2 / T) * (2 / F.c ^ 2) * R +
      F.qFactor * (F.c ^ 3)⁻¹ * (2 + Real.log F.Cq) ^ 2 ≤ C)
    (hw : P.N ^ (7 / 10 : ℝ) < P.totalWeight i j T A₀)
    (hθ : pulseTheta P.N F.p F.Q ≤ C) :
    F.p * F.Q ≤ Real.sqrt (C * Real.log P.N / A₀) * P.N ^ (-(17 / 20 : ℝ)) ∧
    1 / C ≤ P.N * F.p * F.Q ^ 2 ∧
    F.Q⁻¹ ≤ C * Real.sqrt (C * Real.log P.N / A₀) * P.N ^ (3 / 20 : ℝ) ∧
    F.p ≤ C * (C * Real.log P.N / A₀) * P.N ^ (-(7 / 10 : ℝ)) := by
  have hL := log_pos_of_three_le hN3
  refine hardpredict_scale_bounds P.hN F.p_pos F.hQ hA₀ hL hC hw ?_ hθ
  have h := F.totalWeight_upper hT hA₀ hN3 hsT hR
  exact (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbound
    (div_nonneg hL.le hA₀.le)) F.Wscale_pos.le)).trans_eq (by unfold Wscale; ring)

end PulseProfile
end CoulombR3.Section2
