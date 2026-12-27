import CoulombR3.Section2.LocalOccurrence

/-! Proposition `p:local` on a physical prefix. -/

open Set MeasureTheory Filter
open scoped BigOperators

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- All five test consequences, with one profile attached to each isolated edge. -/
structure PhysicalLocalConclusion {N : ℕ} (P : GroupSystem N) (B : ExtendedBackground)
    (params : LocalTestParams) (A₀ ε D d : ℝ) where
  profile : ∀ e : LocalEdge P, Option (PulseProfile P e.left e.right)
  isolated_iff : ∀ e, (∃ F, profile e = some F) ↔ e.IsolatedAtSpeed B.toVlasovBackground ε
  initial_speed : ∀ e F, profile e = some F → F.Q = e.initialScale
  heavy : ∀ e : LocalEdge P, P.N ^ (2 * params.lam) ≤ (e.omega B.T B.Tbar A₀).real univ →
    e.IsolatedAtSpeed B.toVlasovBackground ε
  classification : ∀ e : LocalEdge P,
    e.IsolatedAtSpeed B.toVlasovBackground ε ∨ (e.dStar B.Tbar).real univ ≤ P.N ^ (-params.a / 2) ∨
      ((e.omega B.T B.Tbar A₀).real univ ≤ P.N ^ (4 * params.sigma) ∧
        e.outsideMass B.T B.Tbar A₀ ≤ P.N ^ (-(1 / 1000 : ℝ)))
  heavy_correction : ∀ e : LocalEdge P, P.N ^ (7 / 10 : ℝ) < (e.omega B.T B.Tbar A₀).real univ →
    ∀ t ∈ Icc 0 P.t₁, ‖localPairCorrection B.toVlasovBackground P e.left e.right t‖ ≤
      P.N ^ (-(3 / 10 : ℝ))
  angular_neighbors : ∀ e F, profile e = some F → P.N ^ (-params.chi) ≤ pulseTheta P.N F.p F.Q →
    ∀ f, e.Adj f → (f.omega B.T B.Tbar A₀).real univ ≤ P.N ^ params.lamStar
  angular_matching : IsMatching LocalEdge.Adj
    {e | ∃ F, profile e = some F ∧ P.N ^ (-params.chi) ≤ pulseTheta P.N F.p F.Q}
  angular_window : ∀ e F, profile e = some F → P.N ^ (-params.chi) ≤ pulseTheta P.N F.p F.Q →
    P.N ^ (-(1 / 3 : ℝ) + params.nu) ≤ e.initialScale →
    F.h ≤ P.N ^ (-3 * params.nu + params.chi) ∧
      (∑ f ∈ e.neighbors, f.localD ({t | |t - F.tau| ≤ P.N ^ (-params.nu) / 4} ∩
        Icc (-B.Tbar) B.T)) ≤ P.N ^ (-10 * params.chi)
  interval_occurrence : ∀ (e : LocalEdge P) (a b : ℝ),
    P.N ^ (-(1 / 3 : ℝ) + params.nu) ≤ e.initialScale →
    P.N ^ (1 - 4 * params.chi) * e.initialScale ^ 2 ≤ (e.omega B.T B.Tbar A₀).real (Icc a b) →
    e.IsolatedAtSpeed B.toVlasovBackground ε ∧
    ∃ F, profile e = some F ∧ F.h ≤ P.N ^ (-3 * params.nu + 3 * params.chi) ∧
      (Icc a b ∩ {t | |t - F.tau| ≤ P.N ^ (-params.nu) / 10}).Nonempty
  fusion : ∀ e : LocalEdge P, e.initialScale ≤ P.N ^ (-(1 / 3 : ℝ) + params.nu) →
    e.IsolatedAtSpeed B.toVlasovBackground ε ∧
    P.N ^ (1 / 3 - 5 * params.nu) ≤ (e.omega B.T B.Tbar A₀).real univ ∧
    (e.omega B.T B.Tbar A₀).real univ ≤ P.N ^ (1 / 3 + 3 * params.nu) ∧
    (e.dStar B.Tbar).real univ ≤ D * P.N ^ (3 * params.nu) ∧
    (∃ F, profile e = some F ∧ d * P.N ^ (-3 * params.nu) ≤ F.h ∧
      d * P.N ^ (-3 * params.nu) ≤ pulseTheta P.N F.p F.Q) ∧
    (∀ f, e.Adj f → (f.omega B.T B.Tbar A₀).real univ ≤ P.N ^ (1 / 3 - params.rho / 2))
  fusion_matching : IsMatching LocalEdge.Adj
    {e : LocalEdge P | e.initialScale ≤ P.N ^ (-(1 / 3 : ℝ) + params.nu)}

set_option maxHeartbeats 5000000 in
/-- Proposition `p:local`, for a listed parameter, under the hypotheses
of the bulk proposition and the local tree and test restrictions. -/
theorem local_common (B : ExtendedBackground)
    {β γ Cstar A₀ Cprobe : ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1 / 20)
    (hCstar : 0 < Cstar) (hA₀ : 0 < A₀) (hCprobe : 0 < Cprobe) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ params : LocalTestParams, ∃ D d : ℝ, 0 < D ∧ 0 < d ∧ ∃ N₀ : ℕ,
      ∀ {N : ℕ}, N₀ ≤ N → ∀ {Ω : Type*} [MeasurableSpace Ω]
        {S : CharacteristicSample B.toVlasovBackground N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N},
        IsPhysicalSystem B.toVlasovBackground S ω s P →
        (∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0) →
        (∀ i j : Fin N, i ≠ j → (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖) →
        probeGood S (bulkKStar β) Cprobe (dyadicScaleCount N γ) (dyadicScaleList N γ) ω →
        bulkTreeCondition P B.T A₀ (bulkK0 β) →
        bulkArmCondition P B.T A₀ (Nat.floor (probeLog N)) Cstar →
        (∀ e f : LocalEdge P, e.Adj f →
          (e.omega B.T B.Tbar A₀).real univ * (f.omega B.T B.Tbar A₀).real univ ≤
            P.N ^ (1 + params.deltaStar)) →
        NoStrictPhysicalLocalTests P params B.T B.Tbar A₀ →
        Nonempty (PhysicalLocalConclusion P B params A₀ ε D d) := by
  classical
  obtain ⟨ε, c, C, Cq, Θ, hε, hc, hC, hCq, hΘ, hprofile⟩ := localProfiles_of_bulk B β
  refine ⟨ε,hε,?_⟩
  intro params
  obtain ⟨R, I, hR, _, _, hbounds⟩ := localPair_profile_bounds B.toVlasovBackground β
  obtain ⟨C₁, _, hC₁, _, Nb, hbulk⟩ :=
    proposition_bulk_proof B.toVlasovBackground β γ hβ hβγ hγ Cstar hCstar A₀ hA₀ Cprobe hCprobe
  have hγ' : γ < 1/6 := by linarith
  obtain ⟨Nl, hlocal⟩ := localClassification_of_bulk_eventually B.toVlasovBackground
    (β := β) params hγ' hA₀ B.hTbar hC₁.le hε
  obtain ⟨Nh, hheavy⟩ := localHeavyCorrection_of_bulk_eventually B.toVlasovBackground
    (β := β) params hγ' hA₀ B.hTbar hC₁.le
  obtain ⟨Nwin, hwindow⟩ := localAngularWindow_eventually B.hT B.hTbar hA₀ hc hC hCq params
  obtain ⟨Nocc, hocc⟩ := localAngular_occurrence_of_profile B.hT B.hTbar hA₀
    (zero_lt_one.trans_le hR) hc hC hCq hΘ params
  let D := ((c ^ 2)⁻¹ * Cq + (c ^ 3)⁻¹) * Θ ^ 2
  let W := ((Cq / c) ^ 2 + (2 / B.T) * (2 / c ^ 2) * c⁻¹ +
    (Cq * (1 + Real.log Cq) ^ 2) * (c ^ 3)⁻¹ * (2 + Real.log Cq) ^ 2) * Θ ^ 2 / A₀
  have hCq' := zero_lt_one.trans_le hCq
  have hW : 0 < W := by dsimp [W]; positivity [B.hT]
  have hρ : 0 < params.rho / 2 - 2 * params.nu := by
    linarith [params.five_nu_lt_half_rho, params.hnu_pos]
  obtain ⟨Nf, hfuseEvent⟩ := Filter.eventually_atTop.1
    ((eventually_log_lt_power params.hnu_pos hA₀).and
      ((eventually_log_lt_power params.hnu_pos hW).and
        ((tendsto_rpow_atTop hρ).eventually (Filter.eventually_ge_atTop (4 : ℝ)))))
  let qf := Cq * (1 + Real.log Cq) ^ 2
  let K := min ((4 * C ^ 2 * Cq ^ 2)⁻¹) (((8 * C ^ 3) * qf)⁻¹)
  have hK : 0 < K := by
    have hqf : 0 < qf := by dsimp [qf]; positivity [Real.log_nonneg hCq]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨Nm, hmatchEvent⟩ := Filter.eventually_atTop.1
    (eventually_log_lt_power params.chi_pos (show 0 < A₀ / K by positivity))

  let Nr := max Nf (max Nm (max Nwin Nocc))
  let N₀ := max (max Nb Nl) (max Nh (max 3 ⌈Nr⌉₊))
  refine ⟨D, min Θ⁻¹ c, by dsimp [D]; positivity, lt_min (by positivity) hc, N₀, ?_⟩
  intro N hN Ω _ S ω s P hP hstate hsep hprobe htree harm hlocaltree htest
  have hNb : Nb ≤ N := by dsimp [N₀] at hN; omega
  have hNl : Nl ≤ N := by dsimp [N₀] at hN; omega
  have hNh : Nh ≤ N := by dsimp [N₀] at hN; omega
  have hN3 : 3 ≤ N := by dsimp [N₀] at hN; omega
  have hNr : Nr ≤ P.N := by
    rw [hP.2.2.2.2.1]
    exact (Nat.le_ceil Nr).trans (by exact_mod_cast (show ⌈Nr⌉₊ ≤ N by dsimp [N₀] at hN; omega))
  have hNf : Nf ≤ P.N := (le_max_left ..).trans hNr
  have hNm : Nm ≤ P.N := (le_max_left _ _).trans ((le_max_right _ _).trans hNr)
  have hNwin : Nwin ≤ P.N := (le_max_left ..).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hNr))
  have hNocc : Nocc ≤ P.N := (le_max_right ..).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hNr))
  obtain ⟨hcomp, hgroups, hrem, _⟩ :=
    hbulk N hNb S ω s P hP hstate hsep hprobe htree harm
  have hrem' i A hA t (ht : t ∈ Icc (0 : ℝ) s) := hrem i A hA t ht.1 ht.2
  obtain ⟨hiso, hclass⟩ := hlocal hNl hP ⟨hcomp, hgroups, hrem'⟩ htest hlocaltree
  have hhard := hheavy hNh hP ⟨hcomp, hgroups, hrem'⟩ hlocaltree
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
      F.Q = e.initialScale ∧ F.c = c ∧ F.C = C ∧ F.Cq = Cq ∧ pulseTheta P.N F.p F.Q ≤ Θ := by
    unfold profile at hF
    split at hF
    · rename_i he
      have hEq := Option.some.inj hF
      rw [← hEq]
      exact (hprofile hP hgroups e he).choose_spec
    · simp at hF
  let cw := (A₀ * Real.log P.N)⁻¹ * K
  have hL : 0 < Real.log P.N := Real.log_pos hN1
  have hl : P.N ^ (-params.chi) ≤ cw := by
    have hh := hmatchEvent P.N hNm
    rw [div_mul_eq_mul_div, div_lt_iff₀ hK] at hh
    rw [Real.rpow_neg P.hN.le]
    have hAP : 0 < A₀ * Real.log P.N := mul_pos hA₀ hL
    have hχ : 0 < P.N ^ params.chi := Real.rpow_pos_of_pos P.hN _
    change (P.N ^ params.chi)⁻¹ ≤ (A₀ * Real.log P.N)⁻¹ * K
    rw [← div_eq_inv_mul, inv_eq_one_div, div_le_div_iff₀ hχ hAP]
    simpa only [one_mul, mul_comm] using hh.le
  have hmass (e : LocalEdge P) (F : PulseProfile P e.left e.right) (hF : profile e = some F) :
      cw * F.Wscale ≤ (e.omega B.T B.Tbar A₀).real univ := by
    obtain ⟨_, _, hFC, hFq, _⟩ := hprof e F hF
    have hqeq : F.qFactor = qf := by unfold PulseProfile.qFactor qf; rw [hFq]
    have hW := F.totalWeight_lower B.hT hA₀ hN3P hsT
    rw [hFC, hFq, hqeq, ← mul_assoc] at hW
    rw [show (e.omega B.T B.Tbar A₀).real univ = P.totalWeight e.left e.right B.T A₀ from
      P.pulseWeightMeasure_real_univ _ _ F.h0 F.hsim F.hsep B.hT B.hTbar hA₀ hN3P hsT]
    exact hW
  obtain ⟨hnb, hmatch, _⟩ := htest.angular_matching hN1 hl profile hq0
    (fun e F hF => (hprof e F hF).1) hmass

  have hiff (e : LocalEdge P) :
      (∃ F, profile e = some F) ↔ e.IsolatedAtSpeed B.toVlasovBackground ε := by
    unfold profile
    by_cases he : e.IsolatedAtSpeed B.toVlasovBackground ε <;> simp [he]
  obtain ⟨hlog₁, hlog₂, hpow_f⟩ := hfuseEvent P.N hNf
  obtain ⟨hLower, hNb', hMatch⟩ := htest.fuse_neighbors hP.2.2.1 B.hT B.hTbar hA₀ hN3P
    hlog₁.le hpow_f
  refine ⟨⟨profile, hiff, (fun e F hF => (hprof e F hF).1), hiso, hclass, hhard, hnb,
    hmatch, ?_, ?_, ?_, hMatch⟩⟩
  · intro e F hF hθ hfast
    obtain ⟨hQ, hFc, hFC, hFq, _⟩ := hprof e F hF
    exact ⟨(localAngular_scales P.hN F.p_pos F.hQ (hQ.symm ▸ hfast) hθ).1,
      hwindow e F hNwin hN3P hsT hFc hFC hFq hQ htest hfast hθ⟩
  · intro e a b hfast hmass
    let : IsFiniteMeasure (e.omega B.T B.Tbar A₀) :=
      ⟨lt_top_iff_ne_top.2 (e.omega_finite hP.2.2.1 B.hT hN3P)⟩
    have hpow : P.N ^ (2 * params.lam) ≤ P.N ^ (1 / 3 + 2 * params.nu - 4 * params.chi) := by
      apply Real.rpow_le_rpow_of_exponent_le hN1.le
      have hl := params.hlam_lt
      norm_num at hl
      unfold LocalTestParams.chi
      linarith [params.hnu_pos]
    have hmass' : P.N ^ (1 / 3 + 2 * params.nu - 4 * params.chi) ≤
        P.N ^ (1 - 4 * params.chi) * e.initialScale ^ 2 := by
      refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.rpow_nonneg P.hN.le _) hfast 2) (Real.rpow_nonneg P.hN.le _))
      rw [← Real.rpow_natCast, ← Real.rpow_mul P.hN.le, ← Real.rpow_add P.hN]
      congr 1
      norm_num
      ring
    have hie := hiso e (hpow.trans (hmass'.trans (hmass.trans (measureReal_mono (subset_univ _)))))
    obtain ⟨F, hF⟩ := (hiff e).2 hie
    obtain ⟨hQ, hFc, hFC, hFq, hθ⟩ := hprof e F hF
    have hpR : F.p ≤ R := by
      have hh := (hbounds hP hgroups e.left e.right e.property.2.2).1 F.tau F.htau
      unfold PulseProfile.p
      linarith only [hh, norm_nonneg (P.vRel e.left e.right F.tau),
        inv_nonneg.mpr (Real.sqrt_nonneg (P.N * P.r e.left e.right F.tau))]
    exact ⟨hie, F, hF, hocc e F hNocc hN3P hsT hFc hFC hFq hQ hpR hθ hfast hmass⟩
  · intro e he
    have hν : params.nu < 1 / 3 := by
      have hl := params.hlam_lt
      norm_num at hl
      linarith [params.hnu_lt]
    have hlam_num : 2 * params.lam ≤ 1 / 3 - 5 * params.nu := by
      have hl := params.hlam_lt
      norm_num at hl
      linarith [params.hnu_lt]
    have hlow := hLower e he
    have hie := hiso e ((Real.rpow_le_rpow_of_exponent_le hN1.le hlam_num).trans hlow)
    obtain ⟨F, hF⟩ := (hiff e).2 hie
    obtain ⟨hQ, hFc, _, hFq, hθ⟩ := hprof e F hF
    have hBounds := localFuse_profile e F B.hT B.hTbar hA₀ hN3P hsT hν hQ he hΘ hθ
    dsimp only at hBounds
    rw [show F.qFactor = Cq * (1 + Real.log Cq) ^ 2 by unfold PulseProfile.qFactor; rw [hFq],
      hFc, hFq] at hBounds
    obtain ⟨hupper, hD, hh, hθlo⟩ := hBounds
    refine ⟨hie, hlow, ?_, hD, ⟨F, hF, ?_, ?_⟩, hNb' e he⟩
    · exact hupper.trans ((mul_le_mul_of_nonneg_right hlog₂.le (Real.rpow_nonneg P.hN.le _)).trans_eq
        (by rw [← Real.rpow_add P.hN]; congr 1; ring))
    · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (Real.rpow_nonneg P.hN.le _)).trans hh
    · exact (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.rpow_nonneg P.hN.le _)).trans hθlo

theorem proposition_2_4_local_physical (B : ExtendedBackground)
    (params : LocalTestParams) {β γ Cstar A₀ Cprobe : ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1 / 20)
    (hCstar : 0 < Cstar) (hA₀ : 0 < A₀) (hCprobe : 0 < Cprobe) :
    ∃ ε D d : ℝ, 0 < ε ∧ 0 < D ∧ 0 < d ∧ ∃ N₀ : ℕ,
      ∀ {N : ℕ}, N₀ ≤ N → ∀ {Ω : Type*} [MeasurableSpace Ω]
        {S : CharacteristicSample B.toVlasovBackground N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N},
        IsPhysicalSystem B.toVlasovBackground S ω s P →
        (∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0) →
        (∀ i j : Fin N, i ≠ j → (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖) →
        probeGood S (bulkKStar β) Cprobe (dyadicScaleCount N γ) (dyadicScaleList N γ) ω →
        bulkTreeCondition P B.T A₀ (bulkK0 β) →
        bulkArmCondition P B.T A₀ (Nat.floor (probeLog N)) Cstar →
        (∀ e f : LocalEdge P, e.Adj f →
          (e.omega B.T B.Tbar A₀).real univ * (f.omega B.T B.Tbar A₀).real univ ≤
            P.N ^ (1 + params.deltaStar)) →
        NoStrictPhysicalLocalTests P params B.T B.Tbar A₀ →
        Nonempty (PhysicalLocalConclusion P B params A₀ ε D d) := by
  obtain ⟨ε,hε,H⟩ := local_common B hβ hβγ hγ hCstar hA₀ hCprobe
  obtain ⟨D,d,hd⟩ := H params
  exact ⟨ε,D,d,hε,hd⟩

end CoulombR3.Section2
