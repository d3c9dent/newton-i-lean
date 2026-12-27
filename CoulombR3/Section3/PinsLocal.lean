import CoulombR3.Section3.PinsProfile
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 5600000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}



lemma angle_mass (p : LocalTestParams) {N Q r w : ℝ} (hn : 1 < N) (hq : 0 < Q)
    (hr : 0 < r) (q : N^(-(1/3:ℝ)) ≤ Q)
    (wlo : N^(-p.chi)*pulseAmp N r Q ≤ w)
    (θ : N^(-p.chi) ≤ pulseTheta N r Q) : N^(-1/10:ℝ) ≤ w := by
  have np := zero_lt_one.trans hn
  have id : N*Q^2*pulseTheta N r Q^2 = pulseAmp N r Q := by
    unfold pulseTheta pulseAmp; field_simp
  rw [← id] at wlo
  have chi : p.chi < 1/10 := by
    unfold LocalTestParams.chi
    have l := p.hlam_lt
    norm_num at l
    linarith [p.hnu_lt]
  refine le_trans ?_ wlo
  calc
    _ ≤ N^(-p.chi)*(N*(N^(-(1/3:ℝ)))^2*(N^(-p.chi))^2) := by
      rw [← Real.rpow_mul_natCast np.le,← Real.rpow_mul_natCast np.le,
        show ∀ a : ℝ, N*N^a = N^(1+a) by intro a; rw [Real.rpow_add np,Real.rpow_one],
        ← Real.rpow_add np,← Real.rpow_add np]
      apply Real.rpow_le_rpow_of_exponent_le hn.le
      push_cast; linarith
    _ ≤ _ := by gcongr

/-- The five physical tests of §2.4 with the very same minimizing profile for
all values of the separation parameter. -/
theorem calibrated {B : ExtendedBackground} {β γ Cstar A₀ Cprobe : ℝ}
    (u : Calibration) (avail : u.available B β) (params : LocalTestParams)
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1 / 20)
    (hCstar : 0 < Cstar) (hA₀ : 0 < A₀) (hCprobe : 0 < Cprobe) :
    ∃ D d : ℝ, 0 < D ∧ 0 < d ∧ ∀ᶠ N : ℕ in atTop, ∀ P : GroupSystem N,
      Prefix B params β γ Cstar A₀ Cprobe P →
      ∃ X : PhysicalLocalConclusion P B params A₀ u.ε D d,
        X.profile = u.peak B ∧
        ∀ e : LocalEdge P, P.N^(-params.chi) ≤ u.angle B e →
          P.N^(-1/10:ℝ) ≤ (e.omega B.T B.Tbar A₀).real univ := by
  let c := u.c
  let C := u.C
  let Cq := u.Cq
  let Θ := u.Θ
  let R := u.R
  let ε := u.ε
  have hc : 0 < c := u.hc
  have hC : 0 < C := u.hC
  have hCq : 1 ≤ Cq := u.hq
  have hΘ : 0 < Θ := u.ht
  have hR : 1 ≤ R := u.hr
  have hε : 0 < ε := u.he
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
  refine ⟨D, min Θ⁻¹ c, by dsimp [D]; positivity, lt_min (by positivity) hc, ?_⟩
  filter_upwards [eventually_ge_atTop N₀] with N hN
  rintro P ⟨Ω,_,S,ω,s,hP,hstate,hsep,hprobe,htree,harm,hlocaltree,htest⟩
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
  let profile := fun e : LocalEdge P => u.peak B e
  have hprof (e : LocalEdge P) (F : PulseProfile P e.left e.right) (hF : profile e = some F) :
      F.Q = e.initialScale ∧ F.c = c ∧ F.C = C ∧ F.Cq = Cq ∧ pulseTheta P.N F.p F.Q ≤ Θ := by
    obtain ⟨q,a,b,c,t,_⟩ := u.peak_fits hF
    exact ⟨q,a,b,c,t⟩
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
    unfold profile Calibration.peak
    split
    · rename_i h
      exact iff_of_true ⟨_,rfl⟩ h.1
    rename_i h
    exact iff_of_false (by simp) (fun j => h ⟨j,avail hP hgroups e j⟩)
  have angles (e : LocalEdge P) (h : P.N^(-params.chi) ≤ u.angle B e) :
      P.N^(-1/10:ℝ) ≤ (e.omega B.T B.Tbar A₀).real univ := by
    cases he : u.peak B e with
    | none =>
      simp [Calibration.angle,Calibration.radiusAt,he,pulseTheta] at h
      exact False.elim ((not_le.mpr (Real.rpow_pos_of_pos P.hN (-params.chi))) h)
    | some F =>
      have eq := (hprof e F he).1
      simp only [Calibration.angle,Calibration.radiusAt,he,Option.elim_some,← eq] at h
      exact angle_mass params hN1 F.hQ F.p_pos (eq.symm ▸ hq0 e)
        ((mul_le_mul_of_nonneg_right hl F.Wscale_pos.le).trans (hmass e F he)) h
  obtain ⟨hlog₁, hlog₂, hpow_f⟩ := hfuseEvent P.N hNf
  obtain ⟨hLower, hNb', hMatch⟩ := htest.fuse_neighbors hP.2.2.1 B.hT B.hTbar hA₀ hN3P
    hlog₁.le hpow_f
  refine ⟨⟨profile, hiff, (fun e F hF => (hprof e F hF).1), hiso, hclass, hhard, hnb,
    hmatch, ?_, ?_, ?_, hMatch⟩,rfl,angles⟩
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
    have hpR : F.p ≤ R := (u.peak_fits hF).2.2.2.2.2.1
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



end
end CoulombR3.Section3.Pins
