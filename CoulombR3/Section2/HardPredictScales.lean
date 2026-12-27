import CoulombR3.Section2.HardPredict

/-! Large-N bounds used in the hard-edge force comparison. -/

open Filter Set MeasureTheory
open scoped Topology Interval

namespace CoulombR3.Section2
open CoulombR3.Section1

private theorem eventually_const_mul_rpow_le {a b : ℝ} (hab : a < b) (D : ℝ) :
    ∀ᶠ N : ℝ in atTop, D * N ^ a ≤ N ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop D,
    eventually_gt_atTop (0 : ℝ)] with N hD hN
  calc
    _ ≤ N ^ (b - a) * N ^ a := mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hN.le _)
    _ = _ := by rw [← Real.rpow_add hN]; congr 1; ring

/-- The log powers in the actual weight bound fit strictly inside the
power margins available in the core and tail argument. -/
theorem hardpredict_eventually_power_inputs {C A₀ : ℝ} (hC : 0 < C) (hA₀ : 0 < A₀) :
    ∀ᶠ N : ℝ in atTop, ∀ p Q : ℝ,
      p ≤ C * (C * Real.log N / A₀) * N ^ (-(7 / 10 : ℝ)) →
      Q⁻¹ ≤ C * Real.sqrt (C * Real.log N / A₀) * N ^ (3 / 20 : ℝ) →
      p ≤ N ^ (-(2 / 3 : ℝ)) ∧ Q⁻¹ ≤ N ^ (1 / 6 : ℝ) := by
  have hlog := (isLittleO_log_rpow_atTop (show 0 < (1 / 60 : ℝ) by norm_num)).bound
    (show 0 < (1 : ℝ) by norm_num)
  filter_upwards [hlog, eventually_ge_atTop (3 : ℝ),
    eventually_const_mul_rpow_le
      (show -(41 / 60 : ℝ) < -(2 / 3 : ℝ) by norm_num) (C ^ 2 / A₀),
    eventually_const_mul_rpow_le
      (show (19 / 120 : ℝ) < (1 / 6 : ℝ) by norm_num) (C * Real.sqrt (C / A₀))]
    with N hlog hN hNp hNQ
  have hN' : 0 < N := by linarith
  have hL := log_pos_of_three_le hN
  have hlog' : Real.log N ≤ N ^ (1 / 60 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_pos hL, abs_of_nonneg (Real.rpow_nonneg hN'.le _), one_mul] using hlog
  have hroot : Real.sqrt (Real.log N) ≤ N ^ (1 / 120 : ℝ) := by
    refine (Real.sqrt_le_sqrt hlog').trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN'.le]
    congr 1
    norm_num
  intro p Q hp hQ
  constructor
  · refine (hp.trans ?_).trans hNp
    calc
      _ = (C ^ 2 / A₀) * (Real.log N * N ^ (-(7 / 10 : ℝ))) := by ring
      _ ≤ (C ^ 2 / A₀) * (N ^ (1 / 60 : ℝ) * N ^ (-(7 / 10 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog' (Real.rpow_nonneg hN'.le _)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hN']; congr 2; norm_num
  · refine (hQ.trans ?_).trans hNQ
    rw [show C * Real.log N / A₀ = (C / A₀) * Real.log N by ring, Real.sqrt_mul (by positivity)]
    calc
      _ = (C * Real.sqrt (C / A₀)) * (Real.sqrt (Real.log N) * N ^ (3 / 20 : ℝ)) := by ring
      _ ≤ (C * Real.sqrt (C / A₀)) * (N ^ (1 / 120 : ℝ) * N ^ (3 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hN'.le _)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hN']; congr 2; norm_num

set_option maxHeartbeats 1600000 in
/-- Arithmetic for the pin, core and two tails. The wider intermediate
power margins make the final exponent independent of the fixed constants. -/
theorem hardpredict_eventually_core_tail {Cpin cpin c D Mmax Ctail : ℝ}
    (hCpin : 0 ≤ Cpin) (hcpin : 0 < cpin) (hc : 0 < c)
    (hD : 0 ≤ D) (hMmax : 0 ≤ Mmax) (hCtail : 0 ≤ Ctail) :
    ∀ᶠ N : ℝ in atTop, ∀ {p Q M : ℝ},
      0 < p → 0 < Q → Q ≤ 1 → 0 ≤ M → M ≤ Mmax →
      p ≤ N ^ (-(2 / 3 : ℝ)) → Q⁻¹ ≤ N ^ (1 / 6 : ℝ) →
      let H := N ^ (-(1 / 4 : ℝ))
      let E := 2 * N ^ (-(3 / 10 : ℝ)) + D * (p + Q * H) * H
      Cpin * p ≤ cpin * H * Q ∧ (1 + M * Real.exp M) * E < c * Q / 2 ∧
      M * Real.exp M * E + Ctail / (N * Q ^ 2 * H) ≤ N ^ (-(1 / 8 : ℝ)) := by
  let M₀ := Mmax * Real.exp Mmax
  let D₀ := 2 + 2 * D
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have hpinC := (tendsto_rpow_atTop (show 0 < (1 / 4 : ℝ) by norm_num)).eventually_ge_atTop (Cpin / cpin)
  have hcoreC := (tendsto_rpow_atTop (show 0 < (2 / 15 : ℝ) by norm_num)).eventually_gt_atTop
    ((1 + M₀) * D₀ / (c / 2))
  have htotal := eventually_const_mul_rpow_le
    (show -(3 / 10 : ℝ) < -(1 / 8 : ℝ) by norm_num) (M₀ * D₀ + Ctail)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hpinC, hcoreC, htotal] with N hN hpC hcC htC
  have hN' : 0 < N := zero_lt_one.trans_le hN
  intro p Q M hp hQ hQ1 hM hM₁ hpN hQN
  dsimp only
  let H := N ^ (-(1 / 4 : ℝ))
  let E := 2 * N ^ (-(3 / 10 : ℝ)) + D * (p + Q * H) * H
  have hH := Real.rpow_pos_of_pos hN' (-(1 / 4 : ℝ))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hME : M * Real.exp M ≤ M₀ :=
    mul_le_mul hM₁ (Real.exp_le_exp.2 hM₁) (Real.exp_pos _).le hMmax
  have hpQ : p / Q ≤ N ^ (-(1 / 2 : ℝ)) := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul hpN hQN (inv_nonneg.mpr hQ.le) (Real.rpow_nonneg hN'.le _)).trans_eq
      (by rw [← Real.rpow_add hN']; congr 1; norm_num)
  have hPin : Cpin * (p / Q) ≤ cpin * H := by
    refine (mul_le_mul_of_nonneg_left hpQ hCpin).trans ?_
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hcpin).1 hpC) (Real.rpow_nonneg hN'.le (-(1 / 2 : ℝ)))
    refine h.trans_eq ?_
    dsimp [H]
    rw [mul_comm (N ^ (1 / 4 : ℝ)) cpin, mul_assoc, ← Real.rpow_add hN']
    congr 2
    norm_num
  have hE' : E ≤ D₀ * N ^ (-(3 / 10 : ℝ)) := by
    have h₁ : p * H ≤ N ^ (-(3 / 10 : ℝ)) := by
      refine (mul_le_mul_of_nonneg_right hpN hH.le).trans ?_
      rw [← Real.rpow_add hN']
      exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    have h₂ : Q * H * H ≤ N ^ (-(3 / 10 : ℝ)) := by
      refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hH.le hQ1) hH.le).trans ?_
      rw [← Real.rpow_add hN']
      exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    dsimp [E, D₀]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hD, mul_le_mul_of_nonneg_left h₂ hD]
  refine ⟨?_, ?_, ?_⟩
  · exact (div_le_iff₀ hQ).1 (show Cpin * p / Q ≤ cpin * H by
      rw [mul_div_assoc]
      exact hPin)
  · have hcore : (1 + M * Real.exp M) * E / Q < c / 2 := by
      rw [div_eq_mul_inv]
      have h : ((1 + M₀) * D₀) * N ^ (-(2 / 15 : ℝ)) < c / 2 := by
        have hh : (1 + M₀) * D₀ < N ^ (2 / 15 : ℝ) * (c / 2) :=
          (div_lt_iff₀ (half_pos hc)).1 hcC
        have hp' := Real.rpow_pos_of_pos hN' (2 / 15 : ℝ)
        rw [Real.rpow_neg hN'.le, ← div_eq_mul_inv]
        exact (div_lt_iff₀ hp').2 (by linarith only [hh])
      exact (calc
        _ ≤ ((1 + M₀) * (D₀ * N ^ (-(3 / 10 : ℝ)))) * N ^ (1 / 6 : ℝ) :=
          mul_le_mul (mul_le_mul (add_le_add_right hME _) hE' hE
            (by positivity)) hQN (inv_nonneg.mpr hQ.le) (by positivity)
        _ = ((1 + M₀) * D₀) * N ^ (-(2 / 15 : ℝ)) := by
          rw [show ((1 + M₀) * (D₀ * N ^ (-(3 / 10 : ℝ)))) * N ^ (1 / 6 : ℝ) =
            ((1 + M₀) * D₀) * (N ^ (-(3 / 10 : ℝ)) * N ^ (1 / 6 : ℝ)) by ring,
            ← Real.rpow_add hN']; congr 2; norm_num
        _ < _ := h)
    exact ((div_lt_iff₀ hQ).1 hcore).trans_eq (by ring)
  · have hTail : (N * Q ^ 2 * H)⁻¹ ≤ N ^ (-(3 / 10 : ℝ)) := by
      have hQ₂ := pow_le_pow_left₀ (inv_nonneg.mpr hQ.le) hQN 2
      have hrpow : ((N ^ (1 / 6 : ℝ)) ^ (2 : ℕ)) = N ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN'.le]; congr 1; norm_num
      rw [hrpow, inv_pow] at hQ₂
      calc
        _ = (N⁻¹ * H⁻¹) * (Q ^ 2)⁻¹ := by simp only [mul_inv]; ring
        _ ≤ (N⁻¹ * H⁻¹) * N ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hQ₂ (by positivity)
        _ = N ^ (-(5 / 12 : ℝ)) := by
          dsimp only [H]
          rw [← Real.rpow_neg_one, Real.rpow_neg hN'.le (1 / 4 : ℝ), inv_inv,
            ← Real.rpow_add hN', ← Real.rpow_add hN']; congr 1; norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    have hTail' : Ctail / (N * Q ^ 2 * H) ≤ Ctail * N ^ (-(3 / 10 : ℝ)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hTail hCtail
    exact (add_le_add (mul_le_mul hME hE' hE hM₀) hTail').trans
      ((le_of_eq (by ring)).trans htC)

set_option maxHeartbeats 2400000 in
/-- Hard-edge prediction with the actual weight threshold. The constants
in the hypotheses are fixed before selecting the threshold in N. -/
theorem hardpredict_from_weight
    {T A₀ R Cw Θ c C Cq D₀ C₇ R₀ : ℝ}
    (hT : 0 < T) (hA₀ : 0 < A₀) (hCw : 0 < Cw) (hΘ : 0 ≤ Θ)
    (hc : 0 < c) (hC : 0 < C) (hCq : 1 ≤ Cq) (hD₀ : 0 ≤ D₀)
    (hC₇ : 0 ≤ C₇) (hR₀ : 1 ≤ R₀) :
    ∃ N₀ : ℝ, ∀ {k : ℕ} {S : GroupSystem k} {i j : Fin k}
      (F : PulseProfile S i j) (P : IsolatedPair),
      N₀ ≤ S.N → 3 ≤ S.N → P.s ≤ T → P.s ≤ 1 →
      P.s = S.t₁ → P.N = S.N → P.D₀ = D₀ → F.c = c → F.C = C → F.Cq = Cq →
      F.p ≤ R →
      (Cq / c) ^ 2 + (2 / T) * (2 / c ^ 2) * R +
        (Cq * (1 + Real.log Cq) ^ 2) * (c ^ 3)⁻¹ * (2 + Real.log Cq) ^ 2 ≤ Cw →
      pulseTheta S.N F.p F.Q ≤ Θ →
      S.N ^ (7 / 10 : ℝ) < S.totalWeight i j T A₀ →
      (∀ t ∈ Icc 0 P.s, P.r t = S.r i j t) →
      (∀ t ∈ Icc 0 P.s, ‖P.g t‖ ≤ S.N ^ (-(3 / 10 : ℝ))) →
      ∀ a ∈ Icc 0 P.s, P.v a = S.vRel i j a → P.rawPhaseScale a ≤ R₀ →
      S.r i j a ≤ C₇ * F.p →
      let C₁ := 1 + 6 * (R₀ * Cq) ^ 2
      let c₁ := (16 * Cq ^ 2)⁻¹
      let H := S.N ^ (-(1 / 4 : ℝ))
      ∃ Z : KeplerSolution, Z.T = T ∧ Z.N = S.N ∧ Z.z a = P.y a ∧ Z.v a = P.v a ∧
        (∫ t in (0 : ℝ)..T, (Z.N * ‖Z.z t‖ ^ 2)⁻¹) ≤ C₁ * F.Q ∧
        (∫ t in (0 : ℝ)..P.s, P.N⁻¹ * ‖coulombK (P.y t) - coulombK (Z.z t)‖) ≤
          S.N ^ (-(1 / 8 : ℝ)) ∧
        (a + H ≤ T →
          (c₁ / (4 * C₁)) * F.Q ≤ ‖Z.v (a + H)‖ ∧
          (∫ t in (a + H)..T, (Z.N * ‖Z.z t‖ ^ 2)⁻¹) ≤ (2 * C₁ / c₁) ^ 2 * H) ∧
        (H ≤ a →
          (c₁ / (4 * C₁)) * F.Q ≤ ‖Z.v (a - H)‖ ∧
          (∫ t in (0 : ℝ)..(a - H), (Z.N * ‖Z.z t‖ ^ 2)⁻¹) ≤ (2 * C₁ / c₁) ^ 2 * H) := by
  let B := 1 + C₇ / c
  let ccore := c / B
  let Ccore := C * B
  let c₁ := (16 * Cq ^ 2)⁻¹
  let C₁ := 1 + 6 * (R₀ * Cq) ^ 2
  let cpin := min (1 / (2 * Cq)) (c₁ / (4 * C₁))
  let Mmax := 24 * (ccore ^ 3)⁻¹ * Θ
  let Ctail := 2 * ((ccore ^ 2)⁻¹ + (2 * C₁ / c₁) ^ 2)
  have hCq' : 0 < Cq := zero_lt_one.trans_le hCq
  have hB : 0 < B := by dsimp [B]; positivity
  have hcc : 0 < ccore := by dsimp [ccore]; positivity
  have hCc : 0 ≤ Ccore := by dsimp [Ccore]; positivity
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hcC : c₁ ≤ 4 * C₁ ^ 2 := by
    have hL : (1 : ℝ) ≤ 16 * Cq ^ 2 := by nlinarith [one_le_pow₀ (n := 2) hCq]
    have hc' : c₁ ≤ 1 := (inv_le_one₀ (by positivity : 0 < 16 * Cq ^ 2)).2 hL
    have hC' : 1 ≤ C₁ := by dsimp [C₁]; nlinarith [sq_nonneg (R₀ * Cq)]
    nlinarith only [hc', one_le_pow₀ (n := 2) hC']
  have hcp : 0 < cpin := lt_min (by positivity) (by positivity)
  have hMmax : 0 ≤ Mmax := by dsimp [Mmax]; positivity
  have hTail : 0 ≤ Ctail := by dsimp [Ctail]; positivity
  have hpower := hardpredict_eventually_power_inputs (hCw.trans_le (le_max_left Cw Θ)) hA₀
  have hcore := hardpredict_eventually_core_tail hC₇ hcp hcc
    (mul_nonneg hD₀ hCc) hMmax hTail
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hpower.and hcore)
  refine ⟨N₀, ?_⟩
  intro k S i j F P hNlarge hN3 hsT hs₁ hs hN hPD hFc hFC hFq hpR hwC htheta hw hrEq hg a ha hva hraw hpin
  dsimp only
  let H := S.N ^ (-(1 / 4 : ℝ))
  let G := S.N ^ (-(3 / 10 : ℝ))
  let M := 24 * (ccore ^ 3)⁻¹ * pulseTheta S.N F.p F.Q
  let E := 2 * G + (D₀ * Ccore) * (F.p + F.Q * H) * H
  have hN0 := S.hN
  have hN1 : 1 ≤ S.N := by linarith
  have hh : 0 < H := Real.rpow_pos_of_pos hN0 _
  have hG : 0 ≤ G := Real.rpow_nonneg hN0.le _
  have hH1 : H ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hN1 (show -(1 / 4 : ℝ) ≤ 0 by norm_num)
  have hQ := F.hQ
  have hp := F.p_pos
  have hM : 0 ≤ M := by dsimp [M, pulseTheta]; positivity
  have hMle : M ≤ Mmax :=
    mul_le_mul_of_nonneg_left htheta (by positivity)
  have hsT' : S.t₁ ≤ T := hs ▸ hsT
  have hc' : (F.Cq / F.c) ^ 2 + (2 / T) * (2 / F.c ^ 2) * R +
      F.qFactor * (F.c ^ 3)⁻¹ * (2 + Real.log F.Cq) ^ 2 ≤ max Cw Θ := by
    unfold PulseProfile.qFactor
    rw [hFc, hFq]
    exact hwC.trans (le_max_left ..)
  have htheta' := htheta.trans (le_max_right Cw Θ)
  obtain ⟨_, _, hqP, hpP⟩ := F.hardpredict_scales hT hA₀ hN3 hsT' hpR
    (hCw.trans_le (le_max_left ..)) hc' hw htheta'
  obtain ⟨hpP', hqP'⟩ := (hN₀ S.N hNlarge).1 F.p F.Q hpP hqP
  obtain ⟨hpin', hsmall, hforce⟩ := (hN₀ S.N hNlarge).2 hp hQ F.hQ1 hM hMle hpP' hqP'
  have hpinSide : C₇ * F.p ≤ (c₁ / (4 * C₁)) * H * F.Q :=
    hpin'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right ..) hh.le) hQ.le)
  have hpinEnergy : P.r a ≤ F.Q / (2 * F.Cq) := by
    rw [hrEq a ha, hFq]
    refine (hpin.trans hpin').trans ?_
    have hcp' : cpin * H ≤ 1 / (2 * Cq) :=
      (mul_le_mul_of_nonneg_left hH1 hcp.le).trans_eq (mul_one _)
        |>.trans (min_le_left ..)
    exact (mul_le_mul_of_nonneg_right hcp' hQ.le).trans_eq (by ring)
  obtain ⟨Z, hZT, hZNP, hz, hv, hEn, hvel, hImpulse⟩ :=
    F.exists_kepler_at_pin P hsT ha hs hN (hrEq a ha) hva hR₀ hraw hpinEnergy
  have hsideV (t : ℝ) (ht : t ∈ Icc 0 Z.T) : ‖Z.v t‖ ≤ C₁ * F.Q := by
    simpa only [hFq] using hvel t (hZT ▸ ht)
  have hEn' : c₁ * F.Q ^ 2 ≤ Z.energy a := by simpa only [hFq] using hEn
  have hzPin : ‖Z.z a‖ ≤ C₇ * F.p := by rw [hz, ← IsolatedPair.r, hrEq a ha]; exact hpin
  have haZ : a ∈ Icc 0 Z.T := hZT.symm ▸ ⟨ha.1, ha.2.trans hsT⟩
  have hZNS : Z.N = S.N := hZNP.trans hN
  have hprefix :=
    F.hardpredict_force_on_prefix P Z hs hN hZNP hrEq (hZT.symm ▸ hsT) hs₁ ha hh hG hg
      hc₁ hC₁ hcC hEn' hsideV hpin hpinSide hz.symm hv.symm
  rw [hFc, hFC, hPD, hN] at hprefix
  have hforce' := (hprefix hsmall).trans hforce
  have htailShape : (S.N * F.Q ^ 2 * H)⁻¹ ≤ H := by
    have hq₂ := pow_le_pow_left₀ (inv_nonneg.mpr hQ.le) hqP' 2
    have hexp : (S.N ^ (1 / 6 : ℝ)) ^ (2 : ℕ) = S.N ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; norm_num
    rw [inv_pow, hexp] at hq₂
    calc
      _ = (S.N⁻¹ * H⁻¹) * (F.Q ^ 2)⁻¹ := by simp only [mul_inv]; ring
      _ ≤ (S.N⁻¹ * H⁻¹) * S.N ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hq₂ (by positivity)
      _ = S.N ^ (-(5 / 12 : ℝ)) := by
        dsimp only [H]
        rw [← Real.rpow_neg_one, Real.rpow_neg hN0.le (1 / 4 : ℝ), inv_inv,
          ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  refine ⟨Z, hZT, hZNS, hz, hv, by simpa only [hFq] using hImpulse, ?_, ?_, ?_⟩
  · simpa only [hN] using hforce'
  · intro ht
    obtain ⟨hvel, htail⟩ := Z.lemma_2_3_hardpredict_side_right haZ hh hQ hp hc₁ hC₁ hC₇ hcC
      hEn' hsideV hzPin hpinSide (hZT.symm ▸ ht)
    rw [hZT] at htail
    rw [hZNS]
    rw [hZNS] at htail
    exact ⟨(hvel _ ⟨le_rfl, hZT.symm ▸ ht⟩).2,
      htail.trans (show (2 * C₁ / c₁) ^ 2 / (S.N * F.Q ^ 2 * H) ≤ (2 * C₁ / c₁) ^ 2 * H from by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left htailShape (sq_nonneg _))⟩
  · intro ht
    obtain ⟨hvel, htail⟩ := Z.lemma_2_3_hardpredict_side_left haZ hh hQ hp hc₁ hC₁ hC₇ hcC
      hEn' hsideV hzPin hpinSide ht
    rw [hZNS] at htail
    rw [hZNS]
    exact ⟨(hvel _ ⟨sub_nonneg.mpr ht, le_rfl⟩).2,
      htail.trans (show (2 * C₁ / c₁) ^ 2 / (S.N * F.Q ^ 2 * H) ≤ (2 * C₁ / c₁) ^ 2 * H from by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left htailShape (sq_nonneg _))⟩

end CoulombR3.Section2
