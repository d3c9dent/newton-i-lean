import CoulombR3.Section1.Probe
import CoulombR3.Section1.ProbeConcentration
import CoulombR3.Section1.NetAllClasses
import CoulombR3.Section1.TestGroupRestrict
import CoulombR3.Section1.TimeGrid
import CoulombR3.Section1.ProbeGeometry
import CoulombR3.Section1.ProbeAcceleration

/-!
# Section 1.3, Steps 3: uniformity over probes (interface and finite-event argument)

This file provides the *Step 3* infrastructure for the proof of Proposition `p:test`
in `CoulombR3/Section1/Probe.lean`.

Main contents:

* `ProbeNets`: a family of nets (one for each listed scale, time-grid prefix and
  size `k ≤ k_star`) built from the uniform net estimate `net_cover_all_classes_le`.
  It records the cardinality bound `≤ exp (Ccard * (log N)^2)` and the covering
  property (position accuracy `R/10`, velocity accuracy `Cnet * R * (log N)^2`).
* `probe_exists_probeNets`: constructs a `ProbeNets` from `net_cover_all_classes_le`,
  after absorbing the extra factor `c0⁻¹` in the net exponent.
* `probe_step3_event`: the finite-event intersection theorem.  Given a concentration
  theorem for every fixed representative probe (Step 2), it intersects the
  concentration events over all representative members, all grid intervals of length
  at most `2h`, and both scales `R` and `4R`, and proves that the resulting event is
  measurable and has probability at least `1 - exp (-N^γ)`.
* Auxiliary analytic estimates (`probe_exists_nat_log_pow_le_rpow`,
  `probe_exists_N0_Step3BigN`, ...) showing that all constants depending on
  `log N` can be absorbed into `exp (C (log N)^2)` and that
  `exp (C (log N)^2) * exp (-c N^{2γ} h / L) ≤ exp (-N^γ)` for all large `N`.

The final transfer from the representatives to an arbitrary probe (Step 4 of the proof
in the paper) is *not* contained in this file yet.  The file contains no `sorry`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical

namespace CoulombR3
namespace Section1

universe u

lemma probe_exists_nat_log_pow_le_rpow {a : ℝ} (ha : 0 < a) (K : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      A * (Real.log (N : ℝ)) ^ K ≤ (N : ℝ) ^ a := by
  classical
  have htend : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have htend_half : Tendsto (fun N : ℕ => (N : ℝ) ^ (a / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · subst hK0
    have hev : ∀ᶠ N : ℕ in atTop, A ≤ (N : ℝ) ^ a :=
      htend.eventually (eventually_ge_atTop A)
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
    refine ⟨N0, fun N hN => ?_⟩
    simpa using hN0 N hN
  · let ε : ℝ := a / (2 * (K : ℝ))
    have hε : 0 < ε := by
      dsimp [ε]
      positivity
    have hKreal : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
    have hεK : ε * (K : ℝ) = a / 2 := by
      dsimp [ε]
      field_simp
    have hev : ∀ᶠ N : ℕ in atTop, A / ε ^ K ≤ (N : ℝ) ^ (a / 2) :=
      htend_half.eventually (eventually_ge_atTop (A / ε ^ K))
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hev
    refine ⟨max 2 N1, fun N hN => ?_⟩
    have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
    have hN1' : N1 ≤ N := (le_max_right _ _).trans hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hlogNn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1r
    have hL := Real.log_le_rpow_div (x := (N : ℝ)) hNpos.le hε
    have hpow_le : (Real.log (N : ℝ)) ^ K ≤ ((N : ℝ) ^ ε / ε) ^ K :=
      pow_le_pow_left₀ hlogNn hL K
    have hpow_eq : ((N : ℝ) ^ ε / ε) ^ K = (N : ℝ) ^ (a / 2) / ε ^ K := by
      rw [div_pow]
      congr 1
      rw [show ((N : ℝ) ^ ε) ^ K = ((N : ℝ) ^ ε) ^ (K : ℝ) from
        (Real.rpow_natCast ((N : ℝ) ^ ε) K).symm]
      rw [← Real.rpow_mul hNpos.le ε (K : ℝ), hεK]
    have hbound : A * (Real.log (N : ℝ)) ^ K ≤ A * ((N : ℝ) ^ (a / 2) / ε ^ K) :=
      mul_le_mul_of_nonneg_left (hpow_le.trans_eq hpow_eq) hA
    have hstep : A * ((N : ℝ) ^ (a / 2) / ε ^ K) ≤ (N : ℝ) ^ (a / 2) * (N : ℝ) ^ (a / 2) := by
      have := hN1 N hN1'
      have h1 : 0 ≤ (N : ℝ) ^ (a / 2) := Real.rpow_nonneg hNpos.le _
      have h2 : A * ((N : ℝ) ^ (a / 2) / ε ^ K) = (A / ε ^ K) * (N : ℝ) ^ (a / 2) := by
        field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_right this h1
    have hsq : (N : ℝ) ^ (a / 2) * (N : ℝ) ^ (a / 2) = (N : ℝ) ^ a := by
      rw [← Real.rpow_add hNpos (a / 2) (a / 2)]
      congr 1
      ring
    exact hbound.trans (hstep.trans_eq hsq)

lemma probe_measureReal_iInter_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] (E : ι → Set Ω)
    (hE : ∀ i, MeasurableSet (E i)) (q : ι → ℝ)
    (hq : ∀ i, μ.real (E i) ≥ 1 - q i) :
    μ.real (⋂ i, E i) ≥ 1 - ∑ i, q i := by
  have hcompl : (⋂ i, E i)ᶜ = ⋃ i, (E i)ᶜ := by simp
  have hmeasI : MeasurableSet (⋂ i, E i) := MeasurableSet.iInter hE
  have hle : μ.real (⋃ i, (E i)ᶜ) ≤ ∑ i, μ.real ((E i)ᶜ) :=
    measureReal_iUnion_fintype_le _
  have hsub : ∑ i, μ.real ((E i)ᶜ) ≤ ∑ i, q i := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hc : μ.real ((E i)ᶜ) = 1 - μ.real (E i) := by
      rw [measureReal_compl (μ := μ) (s := E i) (hE i), probReal_univ]
    rw [hc]
    linarith [hq i]
  have hcI := measureReal_compl (μ := μ) (s := ⋂ i, E i) hmeasI
  rw [probReal_univ] at hcI
  have hchain : 1 - μ.real (⋂ i, E i) ≤ ∑ i, q i := by
    rw [← hcI, hcompl]
    exact hle.trans hsub
  linarith

lemma probe_card_sigma_le_mul {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] (B : ℕ) (hB : ∀ i, Fintype.card (β i) ≤ B) :
    Fintype.card (Sigma β) ≤ Fintype.card ι * B := by
  rw [Fintype.card_sigma]
  calc ∑ i, Fintype.card (β i) ≤ ∑ _i : ι, B := Finset.sum_le_sum (fun i _ => hB i)
    _ = Fintype.card ι * B := by simp [Finset.sum_const]

lemma probe_probeH_ge_inv_log {N : ℕ} (hL : 1 ≤ probeLog N) :
    (probeLog N)⁻¹ ≤ probeH N := by
  unfold probeH
  have hLpos : 0 < probeLog N := lt_of_lt_of_le zero_lt_one hL
  calc (probeLog N)⁻¹ = (probeLog N) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one]
    _ ≤ (probeLog N) ^ (-(4 / 5 : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le
        · exact hL
        · norm_num

lemma probe_rpow_neg_two_eq {L : ℝ} (hL : 0 < L) : L ^ (-2 : ℝ) = L⁻¹ * L⁻¹ := by
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hL.le]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq, mul_inv]

lemma probe_exists_N0_exp_mul_le {γ Cbase Cconc cconc : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 20)
    (hCbase : 0 ≤ Cbase) (hCconc : 0 < Cconc) (hcconc : 0 < cconc) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ R : ℝ,
      (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) ≤ R → R ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) →
      Cconc * Real.exp (Cbase * (Real.log (N : ℝ)) ^ 2) *
        Real.exp (-cconc * (N : ℝ) * R ^ 2 * probeH N / probeLog N) ≤
        Real.exp (-((N : ℝ) ^ γ)) := by
  classical
  obtain ⟨N1, hN1⟩ := probe_exists_nat_log_pow_le_rpow (a := γ) hγ0 2 (2 / cconc) (by positivity)
  obtain ⟨N2, hN2⟩ := probe_exists_nat_log_pow_le_rpow (a := 2 * γ) (by linarith) 4
    ((2 / cconc) * (Cbase + |Real.log Cconc| + 1)) (by positivity)
  have hlog_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N3, hN3⟩ := Filter.eventually_atTop.mp (hlog_tend.eventually (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max (max N1 N2) (max N3 1), fun N hN R hRlo hRhi => ?_⟩
  have hN1' : N1 ≤ N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN
  have hN2' : N2 ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN
  have hN3' : N3 ≤ N := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hN
  have hNge1 : 1 ≤ N := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hN
  have hLge1 : 1 ≤ Real.log (N : ℝ) := hN3 N hN3'
  have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hLge1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hRpos : 0 < R := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hRlo
  let L : ℝ := Real.log (N : ℝ)
  have hR2_ge : (N : ℝ) ^ (-(1 : ℝ) + 2 * γ) ≤ R ^ 2 := by
    calc (N : ℝ) ^ (-(1 : ℝ) + 2 * γ) = ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) ^ 2 := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) 2]
          rw [← Real.rpow_mul hNpos.le]
          congr 1
          ring
      _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg hNpos.le _) hRlo 2
  have hNR2_ge : (N : ℝ) ^ (2 * γ) ≤ (N : ℝ) * R ^ 2 := by
    calc (N : ℝ) ^ (2 * γ) = (N : ℝ) ^ ((1 : ℝ) + (-(1 : ℝ) + 2 * γ)) := by
          congr 1; ring
      _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 2 * γ) := by
          rw [Real.rpow_add hNpos]
      _ = (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 2 * γ) := by rw [Real.rpow_one]
      _ ≤ (N : ℝ) * R ^ 2 := mul_le_mul_of_nonneg_left hR2_ge hNpos.le
  have hX_ge : (N : ℝ) ^ (2 * γ) * (Real.log (N : ℝ)) ^ (-2 : ℝ) ≤
      (N : ℝ) * R ^ 2 * probeH N / probeLog N := by
    have hh := probe_probeH_ge_inv_log (N := N) hLge1
    have hL2 : L ^ (-2 : ℝ) = L⁻¹ * L⁻¹ := probe_rpow_neg_two_eq hLpos
    have htmp : (probeLog N)⁻¹ * (probeLog N)⁻¹ ≤ probeH N / probeLog N := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr hLpos.le)
    calc (N : ℝ) ^ (2 * γ) * (Real.log (N : ℝ)) ^ (-2 : ℝ)
        = (N : ℝ) ^ (2 * γ) * (L⁻¹ * L⁻¹) := by rw [show Real.log (N : ℝ) = L from rfl, hL2]
      _ ≤ ((N : ℝ) * R ^ 2) * (L⁻¹ * L⁻¹) :=
          mul_le_mul_of_nonneg_right hNR2_ge (mul_nonneg (inv_nonneg.mpr hLpos.le) (inv_nonneg.mpr hLpos.le))
      _ ≤ ((N : ℝ) * R ^ 2) * (probeH N / probeLog N) :=
          mul_le_mul_of_nonneg_left htmp (by positivity)
      _ = (N : ℝ) * R ^ 2 * probeH N / probeLog N := by ring
  have hA1 : (2 / cconc) * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ γ := hN1 N hN1'
  have hA2 : (2 / cconc) * (Cbase + |Real.log Cconc| + 1) * (Real.log (N : ℝ)) ^ 4 ≤
      (N : ℝ) ^ (2 * γ) := hN2 N hN2'
  let Y : ℝ := cconc * ((N : ℝ) ^ (2 * γ) * (Real.log (N : ℝ)) ^ (-2 : ℝ))
  have hY_ge_N : 2 * (N : ℝ) ^ γ ≤ Y := by
    have hL2pos : 0 < L ^ 2 := by positivity
    have hNγpos : 0 < (N : ℝ) ^ γ := Real.rpow_pos_of_pos hNpos _
    have h1 : 2 * L ^ 2 ≤ cconc * (N : ℝ) ^ γ := by
      have := mul_le_mul_of_nonneg_left hA1 hcconc.le
      field_simp at this
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1 (div_nonneg hNγpos.le hL2pos.le)
    -- hmul : (2*L^2) * (N^γ / L^2) ≤ (cconc*N^γ) * (N^γ / L^2)
    have hleft : (2 * L ^ 2) * ((N : ℝ) ^ γ / L ^ 2) = 2 * (N : ℝ) ^ γ := by
      field_simp [ne_of_gt hLpos]
      exact div_self (ne_of_gt hLpos)
    have hright : (cconc * (N : ℝ) ^ γ) * ((N : ℝ) ^ γ / L ^ 2) =
        cconc * ((N : ℝ) ^ (2 * γ) * L ^ (-2 : ℝ)) := by
      dsimp [L]
      rw [probe_rpow_neg_two_eq hLpos]
      have hsq : (N : ℝ) ^ γ * (N : ℝ) ^ γ = (N : ℝ) ^ (2 * γ) := by
        rw [← Real.rpow_add hNpos]
        congr 1
        ring
      rw [show (N : ℝ) ^ (2 * γ) = (N : ℝ) ^ γ * (N : ℝ) ^ γ from hsq.symm]
      field_simp [ne_of_gt hLpos]
    calc 2 * (N : ℝ) ^ γ = (2 * L ^ 2) * ((N : ℝ) ^ γ / L ^ 2) := hleft.symm
      _ ≤ (cconc * (N : ℝ) ^ γ) * ((N : ℝ) ^ γ / L ^ 2) := hmul
      _ = Y := hright
  have hY_ge_E : 2 * (Cbase * L ^ 2 + (|Real.log Cconc| + 1)) ≤ Y := by
    have hL2pos : 0 < L ^ 2 := by positivity
    have h1 : (2 / cconc) * (Cbase + |Real.log Cconc| + 1) * L ^ 4 ≤ (N : ℝ) ^ (2 * γ) := by
      simpa [L] using hA2
    have hmul := mul_le_mul_of_nonneg_right h1 (div_nonneg hcconc.le (sq_nonneg L))
    -- hmul : (...) * (cconc / L^2) ≤ N^{2γ} * (cconc / L²)
    have hleft : ((2 / cconc) * (Cbase + |Real.log Cconc| + 1) * L ^ 4) * (cconc / L ^ 2) =
        2 * (Cbase + |Real.log Cconc| + 1) * L ^ 2 := by
      field_simp [ne_of_gt hcconc, ne_of_gt hLpos]
    have hright : (N : ℝ) ^ (2 * γ) * (cconc / L ^ 2) = Y := by
      dsimp [Y]
      dsimp [L]
      rw [show (Real.log (N : ℝ)) ^ (-2 : ℝ) =
        (Real.log (N : ℝ))⁻¹ * (Real.log (N : ℝ))⁻¹ from probe_rpow_neg_two_eq hLpos]
      field_simp [ne_of_gt hLpos]
    have hYY : 2 * (Cbase + |Real.log Cconc| + 1) * L ^ 2 ≤ Y := by
      calc 2 * (Cbase + |Real.log Cconc| + 1) * L ^ 2
          = ((2 / cconc) * (Cbase + |Real.log Cconc| + 1) * L ^ 4) * (cconc / L ^ 2) := hleft.symm
        _ ≤ (N : ℝ) ^ (2 * γ) * (cconc / L ^ 2) := hmul
        _ = Y := hright
    have hL2ge1 : 1 ≤ L ^ 2 := by nlinarith
    have hD : 0 ≤ |Real.log Cconc| + 1 := by positivity
    nlinarith [mul_nonneg hD (sub_nonneg.mpr hL2ge1)]
  have hY_ge : (N : ℝ) ^ γ + (Cbase * L ^ 2 + (|Real.log Cconc| + 1)) ≤ Y := by linarith
  have hY_le_main : Y ≤ cconc * ((N : ℝ) * R ^ 2 * probeH N / probeLog N) := by
    dsimp [Y]
    exact mul_le_mul_of_nonneg_left hX_ge hcconc.le
  have hexp_bound : Real.log Cconc + Cbase * L ^ 2 - cconc * ((N : ℝ) * R ^ 2 * probeH N / probeLog N) ≤
      -((N : ℝ) ^ γ) := by
    have hlogC_le : Real.log Cconc ≤ |Real.log Cconc| := le_abs_self _
    linarith
  have hmain_exp : Cconc * Real.exp (Cbase * L ^ 2) *
        Real.exp (-cconc * ((N : ℝ) * R ^ 2 * probeH N / probeLog N)) =
      Real.exp (Real.log Cconc + Cbase * L ^ 2 -
        cconc * ((N : ℝ) * R ^ 2 * probeH N / probeLog N)) := by
    conv_lhs =>
      rw [← Real.exp_log hCconc]
      rw [← Real.exp_add]
      rw [← Real.exp_add]
    congr 1
    ring
  have htarget : Cconc * Real.exp (Cbase * (Real.log (N : ℝ)) ^ 2) *
        Real.exp (-cconc * (N : ℝ) * R ^ 2 * probeH N / probeLog N) =
      Cconc * Real.exp (Cbase * L ^ 2) *
        Real.exp (-cconc * ((N : ℝ) * R ^ 2 * probeH N / probeLog N)) := by
    dsimp [L]
    ring_nf
  rw [htarget, hmain_exp]
  exact (Real.exp_le_exp.mpr hexp_bound).trans (Real.exp_le_exp.mpr (by linarith))



lemma probe_exists_N0_poly_mul_exp_le (A : ℝ) (hA : 0 ≤ A) (K : ℕ) (C : ℝ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      A * (N : ℝ) ^ K * Real.exp (C * (Real.log (N : ℝ)) ^ 2) ≤
        Real.exp ((C + 1) * (Real.log (N : ℝ)) ^ 2) := by
  classical
  have hlog_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let M : ℝ := max (max 1 ((K : ℝ) + 1)) (Real.log (A + 1))
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (hlog_tend.eventually (eventually_ge_atTop M))
  refine ⟨max N1 1, fun N hN => ?_⟩
  have hN1' : N1 ≤ N := (le_max_left _ _).trans hN
  have hNge1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let L : ℝ := Real.log (N : ℝ)
  have hLgeM : M ≤ L := hN1 N hN1'
  have hLge1 : 1 ≤ L := le_trans (le_max_left _ _ |>.trans (le_max_left _ _)) hLgeM
  have hLgeK1 : (K : ℝ) + 1 ≤ L := le_trans (le_max_right _ _ |>.trans (le_max_left _ _)) hLgeM
  have hLgeLogA : Real.log (A + 1) ≤ L := le_trans (le_max_right _ _) hLgeM
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hLge1
  have hA_le : A ≤ Real.exp L := by
    have hA1pos : 0 < A + 1 := by linarith
    have hA1 : A + 1 = Real.exp (Real.log (A + 1)) := (Real.exp_log hA1pos).symm
    have hle : Real.exp (Real.log (A + 1)) ≤ Real.exp L := Real.exp_le_exp.mpr hLgeLogA
    linarith
  have hNpow : (N : ℝ) ^ K = Real.exp ((K : ℝ) * L) := by
    have hNexp : (N : ℝ) = Real.exp L := by
      rw [Real.exp_log hNpos]
    rw [hNexp, ← Real.exp_natCast_mul K L]
  have hAN : A * (N : ℝ) ^ K ≤ Real.exp (L ^ 2) := by
    rw [hNpow]
    calc A * Real.exp ((K : ℝ) * L) ≤ Real.exp L * Real.exp ((K : ℝ) * L) :=
          mul_le_mul_of_nonneg_right hA_le (Real.exp_pos _).le
      _ = Real.exp (L + (K : ℝ) * L) := by rw [← Real.exp_add]
      _ ≤ Real.exp (L ^ 2) := by
          apply Real.exp_le_exp.mpr
          nlinarith [hLgeK1, hLge1, hLpos]
  have hmul := mul_le_mul_of_nonneg_right hAN (Real.exp_pos (C * L ^ 2)).le
  have hLdef : L = Real.log (N : ℝ) := rfl
  calc A * (N : ℝ) ^ K * Real.exp (C * (Real.log (N : ℝ)) ^ 2)
      = A * (N : ℝ) ^ K * Real.exp (C * L ^ 2) := by rw [hLdef]
    _ ≤ Real.exp (L ^ 2) * Real.exp (C * L ^ 2) := hmul
    _ = Real.exp ((C + 1) * L ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ = Real.exp ((C + 1) * (Real.log (N : ℝ)) ^ 2) := by rw [hLdef]

lemma probe_rpow_neg_two_inv {L : ℝ} (hL : 0 < L) :
    L ^ (-2 : ℝ) = (L ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hL.le,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma probe_rpow_neg_four_inv {L : ℝ} (hL : 0 < L) :
    L ^ (-4 : ℝ) = (L ^ 4)⁻¹ := by
  rw [show (-4 : ℝ) = -(4 : ℝ) by norm_num, Real.rpow_neg hL.le,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma probe_R_mul_sq_le_sqrt_div_two {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hRL : R ≤ (1 / 4) * L ^ (-4 : ℝ)) :
    R * L ^ 2 ≤ Real.sqrt R / 2 := by
  have hL4_eq : L ^ (-4 : ℝ) = (L ^ 4)⁻¹ := probe_rpow_neg_four_inv hL
  have hRL4 : R * L ^ 4 ≤ 1 / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hRL (by positivity : 0 ≤ L ^ 4)
    have hprod : L ^ (-4 : ℝ) * L ^ 4 = 1 := by
      rw [hL4_eq]
      exact inv_mul_cancel₀ (by positivity)
    have hmul' : R * L ^ 4 ≤ (1 / 4) * (L ^ (-4 : ℝ) * L ^ 4) := by
      have := hmul
      rw [mul_assoc] at this
      linarith
    rw [hprod, mul_one] at hmul'
    exact hmul'
  have h2 : 2 * (R * L ^ 2) ≤ Real.sqrt R := by
    rw [Real.le_sqrt (by positivity) hR.le]
    nlinarith [mul_le_mul_of_nonneg_left hRL4 hR.le]
  nlinarith

def ProbeScaleOK (N : ℕ) (R : ℝ) : Prop :=
  0 < R ∧ R ≤ 1 / 4 ∧ (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R ∧
    R * (probeLog N) ^ 2 ≤ Real.sqrt R / 2 ∧
    (N : ℝ)⁻¹ ≤ R * (probeLog N) ^ 2 ∧
    R * (probeLog N) ^ 2 ≤ (N : ℝ) ^ (-(1 / 3 : ℝ))

lemma probe_exists_N0_step3ScaleOK {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 20)
    (c0 : ℝ) (hc0pos : 0 < c0) (hc0le1 : c0 ≤ 1) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      1 ≤ probeLog N ∧
        (N : ℝ)⁻¹ ≤ c0 * (probeLog N) ^ (-2 : ℝ) ∧
        c0 * (probeLog N) ^ (-2 : ℝ) ≤ 1 ∧
        ∀ R : ℝ, (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) ≤ R →
          R ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) → ProbeScaleOK N R := by
  classical
  obtain ⟨N1, hN1⟩ := probe_exists_nat_log_pow_le_rpow (a := 1 / 2 - 2 * γ) (by linarith) 4 4
    (by norm_num)
  obtain ⟨N2, hN2⟩ := probe_exists_nat_log_pow_le_rpow (a := 1 / 6 - 2 * γ) (by linarith) 2 1
    (by norm_num)
  obtain ⟨N3, hN3⟩ := probe_exists_nat_log_pow_le_rpow (a := 1) (by norm_num) 2 (1 / c0)
    (by positivity)
  have hlog_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N4, hN4⟩ := Filter.eventually_atTop.mp (hlog_tend.eventually (eventually_ge_atTop (1 : ℝ)))
  have hrpow_tend : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N5, hN5⟩ := Filter.eventually_atTop.mp (hrpow_tend.eventually (eventually_ge_atTop (4 : ℝ)))
  refine ⟨max (max (max (max N1 N2) N3) N4) (max N5 1), fun N hN => ?_⟩
  have hN1' : N1 ≤ N := by omega
  have hN2' : N2 ≤ N := by omega
  have hN3' : N3 ≤ N := by omega
  have hN4' : N4 ≤ N := by omega
  have hN5' : N5 ≤ N := by omega
  have hNge1 : 1 ≤ N := by omega
  have hNge1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLge1 : 1 ≤ probeLog N := by simpa [probeLog] using hN4 N hN4'
  have hLpos : 0 < probeLog N := lt_of_lt_of_le zero_lt_one hLge1
  have hL2ge1 : 1 ≤ (probeLog N) ^ 2 := by nlinarith
  have hL2pos : 0 < (probeLog N) ^ 2 := by positivity
  refine ⟨hLge1, ?_, ?_, ?_⟩
  · -- δ lower bound
    have h1 : (1 / c0) * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) := by
      simpa [probeLog] using hN3 N hN3'
    have hL2le : (Real.log (N : ℝ)) ^ 2 ≤ c0 * (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hc0pos.le
      have hcne : c0 ≠ 0 := ne_of_gt hc0pos
      field_simp [hcne] at hmul
      exact hmul
    rw [show c0 * (probeLog N) ^ (-2 : ℝ) = c0 / (probeLog N) ^ 2 by
      rw [probe_rpow_neg_two_inv hLpos, div_eq_mul_inv]]
    rw [le_div_iff₀ hL2pos]
    calc (N : ℝ)⁻¹ * (probeLog N) ^ 2
        ≤ (N : ℝ)⁻¹ * (c0 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (by simpa [probeLog] using hL2le) (inv_nonneg.mpr hNpos.le)
      _ = c0 := by field_simp [ne_of_gt hNpos]
  · -- δ upper bound
    rw [show c0 * (probeLog N) ^ (-2 : ℝ) = c0 * ((probeLog N) ^ 2)⁻¹ by
      rw [probe_rpow_neg_two_inv hLpos]]
    have hinv : ((probeLog N) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL2ge1
    calc c0 * ((probeLog N) ^ 2)⁻¹ ≤ 1 * 1 := by
          exact mul_le_mul hc0le1 hinv (inv_nonneg.mpr hL2pos.le) zero_le_one
      _ = 1 := by norm_num
  · intro R hRlo hRhi
    have hRpos : 0 < R := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hRlo
    -- R ≤ 1/4
    have hNinv14 : (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (1 / 4 : ℝ) := by
      have hpow : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := hN5 N hN5'
      have h1 : ((N : ℝ) ^ (1 / 4 : ℝ))⁻¹ ≤ (4 : ℝ)⁻¹ :=
        (inv_le_inv₀ (Real.rpow_pos_of_pos hNpos _) (by norm_num)).mpr hpow
      have heq : (N : ℝ) ^ (-(1 / 4 : ℝ)) = ((N : ℝ) ^ (1 / 4 : ℝ))⁻¹ :=
        Real.rpow_neg hNpos.le _
      rw [heq]
      simpa using h1
    have hRle14 : R ≤ 1 / 4 := by
      calc R ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) := hRhi
        _ ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le hNge1r
            linarith
        _ ≤ 1 / 4 := hNinv14
    -- lower scale
    have hRlow : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R := by
      calc (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) := by
            apply Real.rpow_le_rpow_of_exponent_le hNge1r
            linarith
        _ ≤ R := hRlo
    -- R L^2 ≤ sqrt R / 2
    have hRleL : R ≤ (1 / 4) * (Real.log (N : ℝ)) ^ (-4 : ℝ) := by
      have hbig : 4 * (Real.log (N : ℝ)) ^ 4 ≤ (N : ℝ) ^ (1 / 2 - 2 * γ) := by
        simpa [probeLog] using hN1 N hN1'
      have hinv : ((N : ℝ) ^ (1 / 2 - 2 * γ))⁻¹ ≤
          (4 * (Real.log (N : ℝ)) ^ 4)⁻¹ :=
        (inv_le_inv₀ (Real.rpow_pos_of_pos hNpos _)
          (by
            have hLp : 0 < Real.log (N : ℝ) := by simpa [probeLog] using hLpos
            exact mul_pos (by norm_num) (pow_pos hLp 4))).mpr hbig
      have heq1 : (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) =
          ((N : ℝ) ^ (1 / 2 - 2 * γ))⁻¹ := by
        rw [show -(1 / 2 : ℝ) + 2 * γ = -(1 / 2 - 2 * γ) by ring, Real.rpow_neg hNpos.le]
      have hRHS : (4 * (Real.log (N : ℝ)) ^ 4)⁻¹ =
          (1 / 4) * (Real.log (N : ℝ)) ^ (-4 : ℝ) := by
        rw [probe_rpow_neg_four_inv (by simpa [probeLog] using hLpos)]
        field_simp [show (Real.log (N : ℝ)) ≠ 0 from by simpa [probeLog] using ne_of_gt hLpos]
      calc R ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) := hRhi
        _ = ((N : ℝ) ^ (1 / 2 - 2 * γ))⁻¹ := heq1
        _ ≤ (4 * (Real.log (N : ℝ)) ^ 4)⁻¹ := hinv
        _ = (1 / 4) * (Real.log (N : ℝ)) ^ (-4 : ℝ) := hRHS
    have hRL2 : R * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt R / 2 :=
      probe_R_mul_sq_le_sqrt_div_two hRpos
        (by simpa [probeLog] using hLpos) hRleL
    -- R L^2 ≤ N^(-1/3)
    have hRL2le : R * (probeLog N) ^ 2 ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have hL := hN2 N hN2'
      calc R * (probeLog N) ^ 2
          ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) * (probeLog N) ^ 2 :=
            mul_le_mul_of_nonneg_right hRhi (sq_nonneg _)
        _ ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) * (N : ℝ) ^ (1 / 6 - 2 * γ) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hNpos.le _)
            simpa [probeLog] using hL
        _ = (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
            rw [← Real.rpow_add hNpos]
            congr 1
            ring
    have hRL2ge : (N : ℝ)⁻¹ ≤ R * (probeLog N) ^ 2 := by
      have h1 : (N : ℝ) ^ (-(1 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) := by
        apply Real.rpow_le_rpow_of_exponent_le hNge1r
        linarith
      have h2 : (N : ℝ) ^ (-(1 : ℝ)) ≤ R := h1.trans hRlo
      calc (N : ℝ)⁻¹ = (N : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]
        _ ≤ R := h2
        _ = R * 1 := by ring
        _ ≤ R * (probeLog N) ^ 2 :=
            mul_le_mul_of_nonneg_left hL2ge1 hRpos.le
    exact ⟨hRpos, hRle14, hRlow, hRL2, hRL2ge, hRL2le⟩



/-- The concentration theorem of Step 2, packaged as a predicate. -/
def ProbeConcentrationData (B : VlasovBackground) (k_star : ℕ)
    (Cconc cconc : ℝ) (N0 : ℕ) : Prop :=
  ∀ (N : ℕ), N0 ≤ N →
  ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω) (R s : ℝ),
    0 < R → R ≤ 1 → (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
    R * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt R →
    0 ≤ s → s ≤ B.T →
    ∀ {k : ℕ} (TG : TestGroup k) (i : Fin k),
      IsProbeMember B N k_star R s TG i →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ 2 * probeH N →
      ∃ E : Set Ω, MeasurableSet E ∧
        S.P.real E ≥ 1 - Cconc * Real.exp (-cconc * (N : ℝ) * R ^ 2 * probeH N / probeLog N) ∧
        ∀ ω ∈ E, probeIntervalBounds B (TG.x i) (TG.v i)
          (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R Cconc (Icc a b)

lemma probe_probeConcentration_data (B : VlasovBackground) (k_star : ℕ) :
    ∃ C c : ℝ, ∃ N0 : ℕ, 0 < C ∧ 0 < c ∧
      ProbeConcentrationData.{u} B k_star C c N0 := by
  obtain ⟨C, hC, c, hc, N0, h⟩ := probeConcentration B k_star
  exact ⟨C, c, N0, hC, hc, h⟩

/-- The two numeric conditions used in the Step 3 union bound. -/
def ProbeStep3BigN (k_star : ℕ) (γ Ccard Cconc cconc : ℝ) (N : ℕ) : Prop :=
  (∀ R : ℝ, (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) ≤ R → R ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) →
      Cconc * Real.exp ((Ccard + 1) * (probeLog N) ^ 2) *
        Real.exp (-cconc * (N : ℝ) * R ^ 2 * probeH N / probeLog N) ≤
        Real.exp (-((N : ℝ) ^ γ))) ∧
    (8 * ((k_star : ℝ) + 1) ^ 2) * (N : ℝ) ^ 64 * Real.exp (Ccard * (probeLog N) ^ 2) ≤
      Real.exp ((Ccard + 1) * (probeLog N) ^ 2)

lemma probe_exists_N0_Step3BigN (k_star : ℕ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 20)
    (Ccard Cconc cconc : ℝ) (hCcard : 0 ≤ Ccard) (hCconc : 0 < Cconc) (hcconc : 0 < cconc) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ProbeStep3BigN k_star γ Ccard Cconc cconc N := by
  obtain ⟨N1, h1⟩ := probe_exists_N0_exp_mul_le (γ := γ) hγ0 hγ1
    (Cbase := Ccard + 1) (by linarith) hCconc hcconc
  obtain ⟨N2, h2⟩ := probe_exists_N0_poly_mul_exp_le (A := 8 * ((k_star : ℝ) + 1) ^ 2)
    (by positivity) 64 Ccard
  refine ⟨max N1 N2, fun N hN => ⟨?_, ?_⟩⟩
  · intro R hRlo hRhi
    exact h1 N ((le_max_left _ _).trans hN) R hRlo hRhi
  · exact h2 N ((le_max_right _ _).trans hN)

/-- A uniform family of nets for the positive time-grid prefixes. -/
structure ProbeNets (B : VlasovBackground) (N k_star m : ℕ) (R : Fin m → ℝ)
    (Cnet Ccard : ℝ) where
  M : Fin m → ℕ → ℕ → ℕ
  reps : ∀ (r : Fin m) (j k : ℕ), Fin (M r j k) → TestGroup k
  card_le : ∀ (r : Fin m) (j k : ℕ),
    (M r j k : ℝ) ≤ Real.exp (Ccard * (Real.log (N : ℝ)) ^ 2)
  isNet : ∀ (r : Fin m) (j k : ℕ) (q : Fin (M r j k)),
    IsNetGroup B.E B.L0 B.C0 B.Emax (R r * (Real.log (N : ℝ)) ^ 2) (N : ℝ)
      (timeGridPoint N j) (reps r j k q).cls (reps r j k q)
  cover : ∀ (r : Fin m) (j k : ℕ), 1 ≤ j → timeGridPoint N j ≤ B.T → k ≤ k_star →
    ∀ (cls : Fin k → ℕ) (TG : TestGroup k),
      IsNetGroup B.E B.L0 B.C0 B.Emax (R r * (Real.log (N : ℝ)) ^ 2) (N : ℝ)
        (timeGridPoint N j) cls TG →
      ∃ q : Fin (M r j k),
        (∀ i l, (reps r j k q).cls i = (reps r j k q).cls l ↔ TG.cls i = TG.cls l) ∧
        (∀ i, ∀ t ∈ Icc 0 (timeGridPoint N j),
          ‖TG.x i t - (reps r j k q).x i t‖ ≤ R r / 10) ∧
        (∀ i, ∀ t ∈ Icc 0 (timeGridPoint N j),
          ‖TG.v i t - (reps r j k q).v i t‖ ≤ Cnet * R r * (Real.log (N : ℝ)) ^ 2)



lemma IsNetGroup.le_bound {k : ℕ} {E : ℝ → R3 → R3} {L₀ C₀ Emax b b' N s : ℝ}
    {cls : Fin k → ℕ} {TG : TestGroup k}
    (h : IsNetGroup E L₀ C₀ Emax b N s cls TG) (hbb : b ≤ b') :
    IsNetGroup E L₀ C₀ Emax b' N s cls TG := by
  obtain ⟨hN, ht, hL0, hC0, hEmax, hG, hcls, hF, hg⟩ := h
  refine ⟨hN, ht, hL0, hC0, hEmax, hG, hcls, hF, fun i t ht => ?_⟩
  exact (hg i t ht).trans hbb

/-- A task record for the Step 3 union bound: a representative member, a grid interval,
and a scale factor (1 or 4). -/
structure ProbeTask (m J K M : ℕ) where
  r : Fin m
  j : Fin (J + 1)
  k : Fin (K + 1)
  q : Fin M
  i : Fin (K + 1)
  a : Fin (J + 1)
  b : Fin (J + 1)
  z : Fin 2

def probe_taskToProd {m J K M : ℕ} (t : ProbeTask m J K M) :
    Fin m × Fin (J + 1) × Fin (K + 1) × Fin M × Fin (K + 1) ×
      Fin (J + 1) × Fin (J + 1) × Fin 2 :=
  (t.r, t.j, t.k, t.q, t.i, t.a, t.b, t.z)

noncomputable instance probeTaskFintype (m J K M : ℕ) :
    Fintype (ProbeTask m J K M) :=
  Fintype.ofInjective probe_taskToProd (by
    intro t₁ t₂ h
    cases t₁; cases t₂
    simp_all [probe_taskToProd])

lemma probe_card_ProbeTask_le (m J K M : ℕ) :
    Fintype.card (ProbeTask m J K M) ≤
      m * (J + 1) * (K + 1) * M * (K + 1) * (J + 1) * (J + 1) * 2 := by
  refine (Fintype.card_le_of_injective probe_taskToProd (fun t₁ t₂ h => ?_)).trans ?_
  · cases t₁; cases t₂; simp_all [probe_taskToProd]
  · simp only [Fintype.card_prod, Fintype.card_fin]
    ring_nf
    exact le_rfl

/-- The event that all representative members satisfy the interval bounds on all grid
intervals (of length at most `2h`) at both scales `R` and `4 R`. -/
noncomputable def ProbeNetsGood (B : VlasovBackground) {N k_star m : ℕ} {R : Fin m → ℝ}
    {Cnet Ccard : ℝ} (PN : ProbeNets B N k_star m R Cnet Ccard)
    {Ω : Type*} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω) (Cconc : ℝ) : Ω → Prop :=
  fun ω => ∀ (r : Fin m) (j : ℕ), 1 ≤ j → timeGridPoint N j ≤ B.T →
    ∀ (k : ℕ), k ≤ k_star → ∀ (q : Fin (PN.M r j k)) (i : Fin k) (a b : ℕ),
      a ≤ b → b ≤ j → ((b - a : ℕ) : ℝ) * timeGridStep N ≤ 2 * probeH N →
        (probeIntervalBounds B ((PN.reps r j k q).x i) ((PN.reps r j k q).v i)
            (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (R r) Cconc
              (Icc (timeGridPoint N a) (timeGridPoint N b)) ∧
          probeIntervalBounds B ((PN.reps r j k q).x i) ((PN.reps r j k q).v i)
            (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (4 * R r) Cconc
              (Icc (timeGridPoint N a) (timeGridPoint N b)))



lemma probe_lt_floor_add_one (x : ℝ) : x < ((Nat.floor x + 1 : ℕ) : ℝ) := by
  have h := Nat.lt_floor_add_one x
  push_cast
  exact h

theorem probe_step3_event
    (B : VlasovBackground) (k_star : ℕ) (γ : ℝ) (hγ0 : 0 < γ)
    (Cnet Ccard Cconc cconc : ℝ) (N0conc : ℕ)
    (N m : ℕ) (R : Fin m → ℝ)
    (hN3 : 3 ≤ N) (hm : m ≤ N) (hL : 1 ≤ probeLog N)
    (hCcard : 0 ≤ Ccard) (hCconc : 0 < Cconc) (hcconc : 0 < cconc)
    (hRlo : ∀ r : Fin m, (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) ≤ R r)
    (hRhi : ∀ r : Fin m, R r ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ))
    (hscale : ∀ r : Fin m, ProbeScaleOK N (R r))
    (hconc : ProbeConcentrationData.{u} B k_star Cconc cconc N0conc)
    (hNconc : N0conc ≤ N)
    (hBig : ProbeStep3BigN k_star γ Ccard Cconc cconc N)
    (PN : ProbeNets B N k_star m R Cnet Ccard)
    {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω) :
    ∃ E : Set Ω, MeasurableSet E ∧ S.P.real E ≥ 1 - Real.exp (-((N : ℝ) ^ γ)) ∧
      ∀ ω ∈ E, ProbeNetsGood B PN S Cconc ω := by
  classical
  haveI hPinst : IsProbabilityMeasure S.P := S.hP
  let hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hstep_pos : 0 < timeGridStep N := timeGridStep_pos hN1
  have hh_pos : 0 < probeH N := probeH_pos (by omega : 1 < N)
  have hh_nn : 0 ≤ probeH N := hh_pos.le
  have hLpos : 0 < probeLog N := lt_of_lt_of_le zero_lt_one hL
  let Jmax : ℕ := Nat.floor (B.T / timeGridStep N)
  let Mbig : ℕ := Nat.floor (Real.exp (Ccard * (probeLog N) ^ 2)) + 1
  let Idx := ProbeTask m Jmax k_star Mbig
  let scaleOf : Fin 2 → ℝ := fun z => if z.val = 0 then 1 else 4
  let Rz : Idx → ℝ := fun t => R t.r * scaleOf t.z
  let validTask : Idx → Prop := fun t =>
    (1 ≤ t.j.val ∧ timeGridPoint N t.j.val ≤ B.T) ∧
    (t.q.val < PN.M t.r t.j.val t.k.val ∧ t.i.val < t.k.val) ∧
    (t.a.val ≤ t.b.val ∧ t.b.val ≤ t.j.val ∧
      ((t.b.val - t.a.val : ℕ) : ℝ) * timeGridStep N ≤ 2 * probeH N)
  have hRz_ok : ∀ (t : Idx), validTask t →
      0 < Rz t ∧ Rz t ≤ 1 ∧ (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Rz t ∧
        Rz t * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt (Rz t) := by
    intro t ht
    rcases ht with ⟨⟨hj1, hjT⟩, ⟨hq, hi⟩, ⟨hab, hbj, hlen⟩⟩
    have hs := hscale t.r
    have hRpos : 0 < R t.r := hs.1
    have hRle14 : R t.r ≤ 1 / 4 := hs.2.1
    have hRlow : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R t.r := hs.2.2.1
    have hRsqrt : R t.r * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt (R t.r) / 2 := hs.2.2.2.1
    have hz : t.z.val = 0 ∨ t.z.val = 1 := by omega
    rcases hz with hz0 | hz1
    · have hsc : scaleOf t.z = 1 := by
        dsimp [scaleOf]
        rw [if_pos hz0]
      simp only [Rz, hsc, mul_one]
      refine ⟨hRpos, by linarith, hRlow, ?_⟩
      linarith [hRsqrt, Real.sqrt_nonneg (R t.r)]
    · have hsc : scaleOf t.z = 4 := by
        dsimp [scaleOf]
        rw [if_neg (by omega : t.z.val ≠ 0)]
      simp only [Rz, hsc]
      refine ⟨by linarith [hRpos], by nlinarith [hRle14], by nlinarith [hRlow, hRpos], ?_⟩
      have hsqrt4 : Real.sqrt (R t.r * 4) = 2 * Real.sqrt (R t.r) := by
        rw [show R t.r * 4 = 4 * R t.r by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) (R t.r)]
        norm_num
      rw [hsqrt4]
      nlinarith [hRsqrt, Real.sqrt_nonneg (R t.r)]
  have hIsMem : ∀ (t : Idx), (ht : validTask t) →
      IsProbeMember B N k_star (Rz t) (timeGridPoint N t.j.val)
        (PN.reps t.r t.j.val t.k.val ⟨t.q.val, ht.2.1.1⟩)
        ⟨t.i.val, ht.2.1.2⟩ := by
    intro t ht
    have hk_le : t.k.val ≤ k_star := by omega
    refine ⟨hk_le, ?_⟩
    let qFin : Fin (PN.M t.r t.j.val t.k.val) := ⟨t.q.val, ht.2.1.1⟩
    have hnet := PN.isNet t.r t.j.val t.k.val qFin
    have hb_le : R t.r * (Real.log (N : ℝ)) ^ 2 ≤ Rz t * (Real.log (N : ℝ)) ^ 2 := by
      have hRpos : 0 < R t.r := (hscale t.r).1
      have hz : t.z.val = 0 ∨ t.z.val = 1 := by omega
      rcases hz with hz0 | hz1
      · have hsc : scaleOf t.z = 1 := by
          dsimp [scaleOf]
          rw [if_pos hz0]
        simp [Rz, hsc]
      · have hsc : scaleOf t.z = 4 := by
          dsimp [scaleOf]
          rw [if_neg (by omega : t.z.val ≠ 0)]
        simp [Rz, hsc]
        nlinarith [hRpos, sq_nonneg (Real.log (N : ℝ))]
    exact IsNetGroup.le_bound hnet hb_le
  have hgrid_mono : ∀ {u v : ℕ}, u ≤ v → timeGridPoint N u ≤ timeGridPoint N v := by
    intro u v huv
    unfold timeGridPoint
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast huv) hstep_pos.le
  have hgrid_zero : ∀ u : ℕ, 0 ≤ timeGridPoint N u := by
    intro u
    unfold timeGridPoint
    exact mul_nonneg (Nat.cast_nonneg _) hstep_pos.le
  let cEx : ∀ (t : Idx), (ht : validTask t) →
      ∃ E : Set Ω, MeasurableSet E ∧
        S.P.real E ≥ 1 - Cconc * Real.exp
          (-cconc * (N : ℝ) * (Rz t) ^ 2 * probeH N / probeLog N) ∧
        ∀ ω ∈ E, probeIntervalBounds B
          ((PN.reps t.r t.j.val t.k.val ⟨t.q.val, ht.2.1.1⟩).x ⟨t.i.val, ht.2.1.2⟩)
          ((PN.reps t.r t.j.val t.k.val ⟨t.q.val, ht.2.1.1⟩).v ⟨t.i.val, ht.2.1.2⟩)
          (fun l u => S.Y l u ω) (fun l u => S.U l u ω) (Rz t) Cconc
          (Icc (timeGridPoint N t.a.val) (timeGridPoint N t.b.val)) := by
    intro t ht
    have ht0 := ht
    rcases ht with ⟨⟨hj1, hjT⟩, ⟨hq, hi⟩, ⟨hab, hbj, hlen⟩⟩
    have hRz := hRz_ok t ht0
    have hmem := hIsMem t ht0
    have hstep_sub : timeGridPoint N t.b.val - timeGridPoint N t.a.val =
        ((t.b.val - t.a.val : ℕ) : ℝ) * timeGridStep N := by
      unfold timeGridPoint
      rw [Nat.cast_sub hab]
      ring
    have hlen' : timeGridPoint N t.b.val - timeGridPoint N t.a.val ≤ 2 * probeH N := by
      rw [hstep_sub]; exact hlen
    exact hconc N hNconc S (Rz t) (timeGridPoint N t.j.val)
      hRz.1 hRz.2.1 hRz.2.2.1 hRz.2.2.2
      (hgrid_zero t.j.val) hjT (k := t.k.val)
      (TG := PN.reps t.r t.j.val t.k.val ⟨t.q.val, ht0.2.1.1⟩)
      (i := ⟨t.i.val, ht0.2.1.2⟩) hmem
      (timeGridPoint N t.a.val) (timeGridPoint N t.b.val)
      (hgrid_zero t.a.val) (hgrid_mono hab)
      (hgrid_mono hbj) hlen'
  let concEvent : Idx → Set Ω := fun t =>
    if ht : validTask t then Classical.choose (cEx t ht) else Set.univ
  have hconcEvent_meas : ∀ t, MeasurableSet (concEvent t) := by
    intro t
    by_cases ht : validTask t
    · simp only [concEvent, dif_pos ht]
      exact (Classical.choose_spec (cEx t ht)).1
    · simp only [concEvent, dif_neg ht]
      exact MeasurableSet.univ
  let E : Set Ω := ⋂ t, concEvent t
  refine ⟨E, MeasurableSet.iInter hconcEvent_meas, ?_, ?_⟩
  · let q : Idx → ℝ := fun t =>
      if ht : validTask t then
        Cconc * Real.exp (-cconc * (N : ℝ) * (Rz t) ^ 2 * probeH N / probeLog N)
      else 0
    have hq : ∀ t, S.P.real (concEvent t) ≥ 1 - q t := by
      intro t
      by_cases ht : validTask t
      · have hqpos : q t = Cconc * Real.exp
            (-cconc * (N : ℝ) * (Rz t) ^ 2 * probeH N / probeLog N) := by
          dsimp [q]
          rw [if_pos ht]
        simp only [concEvent, dif_pos ht, hqpos]
        exact (Classical.choose_spec (cEx t ht)).2.1
      · have hq0 : q t = 0 := by
          dsimp [q]
          rw [if_neg ht]
        have hce : concEvent t = Set.univ := by
          dsimp [concEvent]
          rw [dif_neg ht]
        rw [hq0, hce]
        have huniv : S.P.real Set.univ = 1 := probReal_univ
        rw [huniv]
        norm_num
    have hInter : S.P.real E ≥ 1 - ∑ t, q t := by
      have := probe_measureReal_iInter_ge_one_sub (μ := S.P) (E := concEvent)
        hconcEvent_meas q hq
      simpa [E] using this
    let qbase : ℝ := Cconc * Real.exp
      (-cconc * (N : ℝ) ^ (2 * γ) * probeH N / probeLog N)
    have hqbase_pos : 0 < qbase := by
      dsimp [qbase]
      positivity
    have hqt_le : ∀ t, q t ≤ qbase := by
      intro t
      by_cases ht : validTask t
      · have hqpos : q t = Cconc * Real.exp
            (-cconc * (N : ℝ) * (Rz t) ^ 2 * probeH N / probeLog N) := by
          dsimp [q]
          rw [if_pos ht]
        rw [hqpos]
        have hRz := hRz_ok t ht
        have hRz_ge : (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) ≤ Rz t := by
          -- scale factor is at least 1
          have hz : t.z.val = 0 ∨ t.z.val = 1 := by omega
          rcases hz with hz0 | hz1
          · have hsc : scaleOf t.z = 1 := by
              dsimp [scaleOf]
              rw [if_pos hz0]
            simpa [Rz, hsc] using hRlo t.r
          · have hsc : scaleOf t.z = 4 := by
              dsimp [scaleOf]
              rw [if_neg (by omega : t.z.val ≠ 0)]
            have hRpos : 0 < R t.r := (hscale t.r).1
            have h1 : R t.r ≤ Rz t := by
              simp [Rz, hsc]; nlinarith [hRpos]
            exact (hRlo t.r).trans h1
        have hRz2 : (N : ℝ) ^ (-(1 : ℝ) + 2 * γ) ≤ (Rz t) ^ 2 := by
          calc (N : ℝ) ^ (-(1 : ℝ) + 2 * γ) =
              ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) ^ 2 := by
                rw [← Real.rpow_natCast ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) 2,
                  ← Real.rpow_mul hNpos.le]
                congr 1
                ring
            _ ≤ (Rz t) ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg hNpos.le _) hRz_ge 2
        have hNR2 : (N : ℝ) ^ (2 * γ) ≤ (N : ℝ) * (Rz t) ^ 2 := by
          calc (N : ℝ) ^ (2 * γ) = (N : ℝ) ^ ((1 : ℝ) + (-(1 : ℝ) + 2 * γ)) := by
                congr 1; ring
            _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 2 * γ) := by
                rw [Real.rpow_add hNpos]
            _ = (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 2 * γ) := by rw [Real.rpow_one]
            _ ≤ (N : ℝ) * (Rz t) ^ 2 :=
                mul_le_mul_of_nonneg_left hRz2 hNpos.le
        have hX : (N : ℝ) ^ (2 * γ) * probeH N / probeLog N ≤
            (N : ℝ) * (Rz t) ^ 2 * probeH N / probeLog N := by
          have hLpos' : 0 < probeLog N := hLpos
          have hdiv : probeH N / probeLog N ≥ 0 := div_nonneg hh_nn hLpos'.le
          calc (N : ℝ) ^ (2 * γ) * probeH N / probeLog N
              = (N : ℝ) ^ (2 * γ) * (probeH N / probeLog N) := by ring
            _ ≤ ((N : ℝ) * (Rz t) ^ 2) * (probeH N / probeLog N) :=
                mul_le_mul_of_nonneg_right hNR2 hdiv
            _ = (N : ℝ) * (Rz t) ^ 2 * probeH N / probeLog N := by ring
        have hexp : Real.exp (-cconc * (N : ℝ) * (Rz t) ^ 2 * probeH N / probeLog N) ≤
            Real.exp (-cconc * ((N : ℝ) ^ (2 * γ) * probeH N / probeLog N)) := by
          apply Real.exp_le_exp.mpr
          have hc := mul_le_mul_of_nonneg_left hX hcconc.le
          have hneg := neg_le_neg hc
          convert hneg using 2 <;> ring
        dsimp [qbase]
        calc Cconc * Real.exp (-cconc * (N : ℝ) * (Rz t) ^ 2 * probeH N / probeLog N)
            ≤ Cconc * Real.exp (-cconc * ((N : ℝ) ^ (2 * γ) * probeH N / probeLog N)) :=
              mul_le_mul_of_nonneg_left hexp hCconc.le
          _ = Cconc * Real.exp (-cconc * (N : ℝ) ^ (2 * γ) * probeH N / probeLog N) := by ring
      · have hq0 : q t = 0 := by
          dsimp [q]
          rw [if_neg ht]
        rw [hq0]
        exact le_of_lt hqbase_pos
    have hsum_le_card : ∑ t, q t ≤ (Fintype.card Idx : ℝ) * qbase := by
      calc ∑ t, q t ≤ ∑ _t : Idx, qbase := Finset.sum_le_sum (fun t _ => hqt_le t)
        _ = (Fintype.card Idx : ℝ) * qbase := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hJmax_le : Jmax ≤ N ^ 20 := by
      have hTdiv : B.T / timeGridStep N ≤ (N : ℝ) ^ 20 := by
        have h1 : B.T / timeGridStep N ≤ 1 / timeGridStep N :=
          div_le_div_of_nonneg_right B.hT_le_one hstep_pos.le
        have h2 : (1 : ℝ) / timeGridStep N = (N : ℝ) ^ 20 := by
          unfold timeGridStep
          have hNpow_ne : ((N : ℝ) ^ 20) ≠ 0 := by positivity
          field_simp
        simpa [h2] using h1
      have hN20cast : (N : ℝ) ^ 20 = ((N ^ 20 : ℕ) : ℝ) := by push_cast; ring
      have hfloor := Nat.floor_le_floor hTdiv
      rw [hN20cast, Nat.floor_natCast] at hfloor
      simpa [Jmax] using hfloor
    have hJbound : ((Jmax + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 21 := by
      have hJnat : Jmax + 1 ≤ N ^ 21 := by
        have h1 : Jmax + 1 ≤ N ^ 20 + 1 := by omega
        have h2 : N ^ 20 + 1 ≤ N ^ 21 := by
          rw [pow_succ]
          have hN2 : 2 ≤ N := by omega
          have hpow : 1 ≤ N ^ 20 := one_le_pow₀ hN1
          nlinarith
        exact h1.trans h2
      exact_mod_cast hJnat
    have hMbig_le : (Mbig : ℝ) ≤ 2 * Real.exp (Ccard * (probeLog N) ^ 2) := by
      have hfloor_lt : Real.exp (Ccard * (probeLog N) ^ 2) < (Mbig : ℝ) := by
        dsimp [Mbig]
        exact probe_lt_floor_add_one _
      have hle : (Mbig : ℝ) ≤ Real.exp (Ccard * (probeLog N) ^ 2) + 1 := by
        dsimp [Mbig]
        have hfloor := Nat.floor_le (by positivity : (0 : ℝ) ≤ Real.exp (Ccard * (probeLog N) ^ 2))
        push_cast
        linarith
      have hexp_ge1 : 1 ≤ Real.exp (Ccard * (probeLog N) ^ 2) := by
        rw [Real.one_le_exp_iff]
        exact mul_nonneg hCcard (sq_nonneg _)
      linarith
    have hcard : (Fintype.card Idx : ℝ) ≤
        4 * ((k_star : ℝ) + 1) ^ 2 * (N : ℝ) ^ 64 *
          Real.exp (Ccard * (probeLog N) ^ 2) := by
      have h1 := probe_card_ProbeTask_le m Jmax k_star Mbig
      have h1r : (Fintype.card Idx : ℝ) ≤
          (m : ℝ) * ((Jmax + 1 : ℕ) : ℝ) * ((k_star : ℝ) + 1) * (Mbig : ℝ) *
            ((k_star : ℝ) + 1) * ((Jmax + 1 : ℕ) : ℝ) * ((Jmax + 1 : ℕ) : ℝ) * 2 := by
        exact_mod_cast h1
      have hmr : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
      have hks : (0 : ℝ) ≤ (k_star : ℝ) + 1 := by positivity
      have hJnn : (0 : ℝ) ≤ ((Jmax + 1 : ℕ) : ℝ) := by positivity
      have hprod : (m : ℝ) * ((Jmax + 1 : ℕ) : ℝ) * ((k_star : ℝ) + 1) * (Mbig : ℝ) *
            ((k_star : ℝ) + 1) * ((Jmax + 1 : ℕ) : ℝ) * ((Jmax + 1 : ℕ) : ℝ) * 2 ≤
          (N : ℝ) * (N : ℝ) ^ 21 * ((k_star : ℝ) + 1) *
            (2 * Real.exp (Ccard * (probeLog N) ^ 2)) *
            ((k_star : ℝ) + 1) * (N : ℝ) ^ 21 * (N : ℝ) ^ 21 * 2 := by
        gcongr
      calc (Fintype.card Idx : ℝ)
          ≤ _ := h1r
        _ ≤ _ := hprod
        _ = 4 * ((k_star : ℝ) + 1) ^ 2 * (N : ℝ) ^ 64 *
              Real.exp (Ccard * (probeLog N) ^ 2) := by
            ring_nf
    have hsum_le_qbase : ∑ t, q t ≤
        Real.exp ((Ccard + 1) * (probeLog N) ^ 2) * qbase := by
      calc ∑ t, q t ≤ (Fintype.card Idx : ℝ) * qbase := hsum_le_card
        _ ≤ (Real.exp ((Ccard + 1) * (probeLog N) ^ 2)) * qbase := by
            apply mul_le_mul_of_nonneg_right ?_ hqbase_pos.le
            have hcard' : (Fintype.card Idx : ℝ) ≤
                (1 / 2) * (8 * ((k_star : ℝ) + 1) ^ 2 * (N : ℝ) ^ 64 *
                  Real.exp (Ccard * (probeLog N) ^ 2)) := by
              calc (Fintype.card Idx : ℝ)
                  ≤ 4 * ((k_star : ℝ) + 1) ^ 2 * (N : ℝ) ^ 64 *
                      Real.exp (Ccard * (probeLog N) ^ 2) := hcard
                _ = (1 / 2) * (8 * ((k_star : ℝ) + 1) ^ 2 * (N : ℝ) ^ 64 *
                      Real.exp (Ccard * (probeLog N) ^ 2)) := by ring
            have hA_nonneg : 0 ≤ 8 * ((k_star : ℝ) + 1) ^ 2 * (N : ℝ) ^ 64 *
                Real.exp (Ccard * (probeLog N) ^ 2) := by positivity
            have h1 : (1 / 2) * (8 * ((k_star : ℝ) + 1) ^ 2 * (N : ℝ) ^ 64 *
                  Real.exp (Ccard * (probeLog N) ^ 2)) ≤
                8 * ((k_star : ℝ) + 1) ^ 2 * (N : ℝ) ^ 64 *
                  Real.exp (Ccard * (probeLog N) ^ 2) := by linarith
            exact hcard'.trans (h1.trans hBig.2)
    have hR0_le : (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1)
      linarith
    have hUnion := hBig.1 ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) le_rfl hR0_le
    have hR0sq : ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) ^ 2 = (N : ℝ) ^ (-(1 : ℝ) + 2 * γ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) 2,
        ← Real.rpow_mul hNpos.le]
      congr 1
      ring
    have hNR0 : (N : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) ^ 2 = (N : ℝ) ^ (2 * γ) := by
      rw [hR0sq]
      calc (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 2 * γ)
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 2 * γ) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((1 : ℝ) + (-(1 : ℝ) + 2 * γ)) := by rw [← Real.rpow_add hNpos]
        _ = (N : ℝ) ^ (2 * γ) := by congr 1; ring
    have hUnion' : Real.exp ((Ccard + 1) * (probeLog N) ^ 2) * qbase ≤
        Real.exp (-((N : ℝ) ^ γ)) := by
      have hU := hUnion
      have hqbase_eq : qbase = Cconc * Real.exp
          (-cconc * (N : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) ^ 2 * probeH N / probeLog N) := by
        dsimp [qbase]
        rw [← hNR0]
        congr 1
        ring
      rw [hqbase_eq]
      calc Real.exp ((Ccard + 1) * (probeLog N) ^ 2) *
            (Cconc * Real.exp (-cconc * (N : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) ^ 2 *
              probeH N / probeLog N))
          = Cconc * Real.exp ((Ccard + 1) * (probeLog N) ^ 2) *
              Real.exp (-cconc * (N : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) ^ 2 *
                probeH N / probeLog N) := by ring
        _ ≤ Real.exp (-((N : ℝ) ^ γ)) := hU
    have hsum_le : ∑ t, q t ≤ Real.exp (-((N : ℝ) ^ γ)) :=
      hsum_le_qbase.trans hUnion'
    linarith
  · intro ω hω
    intro r j hj1 hjT k hk q i a b hab hbj hlen
    -- build the two tasks (z = 0,1)
    have hJmax_j : j ≤ Jmax := by
      have hdiv : (j : ℝ) ≤ B.T / timeGridStep N :=
        (le_div_iff₀ hstep_pos).mpr (by simpa [timeGridPoint] using hjT)
      exact Nat.le_floor hdiv
    have habj : a ≤ j := hab.trans hbj
    have haJ : a < Jmax + 1 := Nat.lt_succ_of_le (habj.trans hJmax_j)
    have hbJ : b < Jmax + 1 := Nat.lt_succ_of_le (hbj.trans hJmax_j)
    have hjJ : j < Jmax + 1 := Nat.lt_succ_of_le hJmax_j
    have hkK : k < k_star + 1 := Nat.lt_succ_of_le hk
    have hqM : q.val < Mbig := by
      have h1 : (q.val : ℝ) < (PN.M r j k : ℝ) := by exact_mod_cast q.isLt
      have h2 : (PN.M r j k : ℝ) ≤ Real.exp (Ccard * (probeLog N) ^ 2) := PN.card_le r j k
      have h3 : Real.exp (Ccard * (probeLog N) ^ 2) < (Mbig : ℝ) := by
        dsimp [Mbig]
        exact probe_lt_floor_add_one _
      have h4 : (q.val : ℝ) < (Mbig : ℝ) := lt_of_lt_of_le h1 (h2.trans_lt h3).le
      exact_mod_cast h4
    have hiK : i.val < k_star + 1 := by omega
    let qM : Fin Mbig := ⟨q.val, hqM⟩
    let iK : Fin (k_star + 1) := ⟨i.val, hiK⟩
    let jJ : Fin (Jmax + 1) := ⟨j, hjJ⟩
    let aJ : Fin (Jmax + 1) := ⟨a, haJ⟩
    let bJ : Fin (Jmax + 1) := ⟨b, hbJ⟩
    have hspec : ∀ z : Fin 2, probeIntervalBounds B
        ((PN.reps r j k ⟨q.val, q.isLt⟩).x i) ((PN.reps r j k ⟨q.val, q.isLt⟩).v i)
        (fun l t => S.Y l t ω) (fun l t => S.U l t ω)
        (R r * scaleOf z) Cconc (Icc (timeGridPoint N a) (timeGridPoint N b)) := by
      intro z
      let t : Idx := ⟨r, jJ, ⟨k, hkK⟩, qM, iK, aJ, bJ, z⟩
      have ht : validTask t := by
        refine ⟨⟨hj1, hjT⟩, ⟨?_, ?_⟩, ⟨hab, hbj, hlen⟩⟩
        · exact q.isLt
        · exact i.isLt
      have hmem : ω ∈ concEvent t := (Set.mem_iInter.mp hω) t
      simp only [concEvent, dif_pos ht] at hmem
      have hspec := (Classical.choose_spec (cEx t ht)).2.2
      have hres := hspec ω hmem
      -- the representative and member have the expected form
      simpa [t, qM, iK, jJ, aJ, bJ] using hres
    have h0 := hspec 0
    have h1 := hspec 1
    constructor
    · simpa [scaleOf] using h0
    · simpa [scaleOf, mul_comm, mul_left_comm, mul_assoc] using h1


lemma probe_exists_probeNets (B : VlasovBackground) (k_star : ℕ) :
    ∃ Cnet Cexp : ℝ, 0 < Cnet ∧ 0 < Cexp ∧
      ∀ (N m : ℕ) (R : Fin m → ℝ) (c0 : ℝ),
        0 < c0 → c0 ≤ 1 → Cnet * c0 ≤ 1 / 10 →
        (3 ≤ N) → (1 ≤ probeLog N) →
        (∀ r : Fin m, ProbeScaleOK N (R r)) →
        ((N : ℝ)⁻¹ ≤ c0 * (probeLog N) ^ (-2 : ℝ)) →
        (c0 * (probeLog N) ^ (-2 : ℝ) ≤ 1) →
        Nonempty (ProbeNets B N k_star m R Cnet (Cexp * (1 + c0⁻¹))) := by
  classical
  obtain ⟨Cnet, Cexp, hCnet, hCexp, hnet⟩ :=
    net_cover_all_classes_le B.E B.L0 B.C0 B.Emax B.hL0 (by linarith [B.hC0]) B.hEmax
      B.hE_bound_global B.hE_lip_global
  refine ⟨Cnet, Cexp, hCnet, hCexp, ?_⟩
  intro N m R c0 hc0 hc0le1 hc0C hN3 hL hscale hδlo hδhi
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < probeLog N := lt_of_lt_of_le zero_lt_one hL
  have hstep_pos : 0 < timeGridStep N := timeGridStep_pos hN1
  have hδinv : (c0 * (probeLog N) ^ (-2 : ℝ))⁻¹ = c0⁻¹ * (probeLog N) ^ 2 := by
    rw [mul_inv]
    have h2 : ((probeLog N) ^ (-2 : ℝ))⁻¹ = (probeLog N) ^ 2 := by
      rw [probe_rpow_neg_two_inv hLpos]
      simp
    rw [h2]
  have hcard_exp : ∀ (L : ℝ), 1 ≤ L →
      Cexp * (Real.log (N : ℝ) + (c0 * (probeLog N) ^ (-2 : ℝ))⁻¹) ≤
        (Cexp * (1 + c0⁻¹)) * (Real.log (N : ℝ)) ^ 2 := by
    intro L' hL'
    have hlogeq : Real.log (N : ℝ) = probeLog N := rfl
    rw [hδinv]
    have hL2ge : probeLog N ≤ (probeLog N) ^ 2 := by nlinarith
    have hmul : c0⁻¹ * (probeLog N) ^ 2 ≤ (1 + c0⁻¹) * (probeLog N) ^ 2 := by
      have hc0inv : 0 ≤ c0⁻¹ := inv_nonneg.mpr hc0.le
      nlinarith [sq_nonneg (probeLog N)]
    have hsum : probeLog N + c0⁻¹ * (probeLog N) ^ 2 ≤
        (1 + c0⁻¹) * (probeLog N) ^ 2 := by nlinarith
    calc Cexp * (probeLog N + c0⁻¹ * (probeLog N) ^ 2)
        ≤ Cexp * ((1 + c0⁻¹) * (probeLog N) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum hCexp.le
      _ = (Cexp * (1 + c0⁻¹)) * (probeLog N) ^ 2 := by ring
  let P : Type := Fin m × ℕ × ℕ
  let valid : P → Prop := fun p =>
    1 ≤ p.2.1 ∧ timeGridPoint N p.2.1 ≤ B.T ∧ p.2.2 ≤ k_star
  have hEx : ∀ p : P, valid p →
      ∃ (M : ℕ) (reps : Fin M → TestGroup p.2.2),
        (M : ℝ) ≤ Real.exp ((Cexp * (1 + c0⁻¹)) * (probeLog N) ^ 2) ∧
        (∀ q, IsNetGroup B.E B.L0 B.C0 B.Emax
          (R p.1 * (Real.log (N : ℝ)) ^ 2) (N : ℝ) (timeGridPoint N p.2.1)
          (reps q).cls (reps q)) ∧
        ∀ (cls : Fin p.2.2 → ℕ) (TG : TestGroup p.2.2),
          IsNetGroup B.E B.L0 B.C0 B.Emax (R p.1 * (Real.log (N : ℝ)) ^ 2)
            (N : ℝ) (timeGridPoint N p.2.1) cls TG →
          ∃ q : Fin M,
            (∀ i l, (reps q).cls i = (reps q).cls l ↔ TG.cls i = TG.cls l) ∧
            (∀ i, ∀ t ∈ Icc 0 (timeGridPoint N p.2.1),
              ‖TG.x i t - (reps q).x i t‖ ≤ R p.1 / 10) ∧
            (∀ i, ∀ t ∈ Icc 0 (timeGridPoint N p.2.1),
              ‖TG.v i t - (reps q).v i t‖ ≤ Cnet * R p.1 * (Real.log (N : ℝ)) ^ 2) := by
    intro p hp
    rcases p with ⟨r, j, k⟩
    rcases hp with ⟨hj1, hjT, hk⟩
    have hjpos : (0 : ℝ) < (j : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hj1)
    have hs0 : 0 < timeGridPoint N j := by
      unfold timeGridPoint
      exact mul_pos hjpos hstep_pos
    have hs1 : timeGridPoint N j ≤ 1 := le_trans hjT B.hT_le_one
    have hR := hscale r
    have hb1 : (N : ℝ)⁻¹ ≤ R r * (Real.log (N : ℝ)) ^ 2 := by
      simpa [probeLog] using hR.2.2.2.2.1
    have hb2 : R r * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
      simpa [probeLog] using hR.2.2.2.2.2
    obtain ⟨M, reps, hcard, hrepNet, hrepCover⟩ :=
      hnet k hk (N : ℝ) (timeGridPoint N j) (R r * (Real.log (N : ℝ)) ^ 2)
        (by exact_mod_cast hN3) hs0 hs1
        (by simpa [probeLog] using hb1) (by simpa [probeLog] using hb2)
        (c0 * (probeLog N) ^ (-2 : ℝ))
        (by simpa [probeLog] using hδlo) (by simpa [probeLog] using hδhi)
    refine ⟨M, reps, ?_, ?_, ?_⟩
    · refine hcard.trans (Real.exp_le_exp.mpr ?_)
      have := hcard_exp (Real.log (N : ℝ)) (by simpa [probeLog] using hL)
      simpa [probeLog] using this
    · intro q
      simpa [probeLog] using hrepNet q
    · intro cls TG hTG
      obtain ⟨q, hcls, hx, hv⟩ := hrepCover cls TG (by simpa [probeLog] using hTG)
      refine ⟨q, hcls, ?_, ?_⟩
      · intro i t ht
        have hx' := hx i t ht
        -- Cnet * delta * b = Cnet * c0 * R
        have hb_eq : (R r * (Real.log (N : ℝ)) ^ 2) = R r * (probeLog N) ^ 2 := rfl
        have hδb : (c0 * (probeLog N) ^ (-2 : ℝ)) * (R r * (probeLog N) ^ 2) = c0 * R r := by
          have hL2 : (probeLog N) ^ (-2 : ℝ) * (probeLog N) ^ 2 = 1 := by
            rw [probe_rpow_neg_two_inv hLpos]
            exact inv_mul_cancel₀ (by positivity)
          calc (c0 * (probeLog N) ^ (-2 : ℝ)) * (R r * (probeLog N) ^ 2)
              = c0 * R r * ((probeLog N) ^ (-2 : ℝ) * (probeLog N) ^ 2) := by ring
            _ = c0 * R r := by rw [hL2, mul_one]
        have hx'' : ‖TG.x i t - (reps q).x i t‖ ≤
            (Cnet * (c0 * (probeLog N) ^ (-2 : ℝ))) * (R r * (probeLog N) ^ 2) := by
          simpa only [show Real.log (N : ℝ) = probeLog N from rfl] using hx'
        rw [mul_assoc] at hx''
        rw [hδb] at hx''
        have hRpos : 0 ≤ R r := (hscale r).1.le
        calc ‖TG.x i t - (reps q).x i t‖ ≤ Cnet * (c0 * R r) := hx''
          _ = (Cnet * c0) * R r := by ring
          _ ≤ (1 / 10) * R r := by
              exact mul_le_mul_of_nonneg_right hc0C hRpos
          _ = R r / 10 := by ring
      · intro i t ht
        have hv' := hv i t ht
        simpa [probeLog, mul_assoc] using hv'
  let Mfunc : P → ℕ := fun p =>
    if h : valid p then Classical.choose (hEx p h) else 0
  let repsfunc : ∀ p : P, Fin (Mfunc p) → TestGroup p.2.2 := fun p q =>
    if h : valid p then
      let hM : Mfunc p = Classical.choose (hEx p h) := by
        dsimp [Mfunc]
        rw [dif_pos h]
      (Classical.choose (Classical.choose_spec (hEx p h))) (Fin.cast hM q)
    else
      let hM0 : Mfunc p = 0 := by
        dsimp [Mfunc]
        rw [dif_neg h]
      Fin.elim0 (Fin.cast hM0 q)
  refine Nonempty.intro {
    M := fun r j k => Mfunc (r, (j, k))
    reps := fun r j k => repsfunc (r, (j, k))
    card_le := by
      intro r j k
      by_cases h : valid (r, (j, k))
      · have hM : Mfunc (r, (j, k)) = Classical.choose (hEx (r, (j, k)) h) := by
          dsimp [Mfunc]
          rw [dif_pos h]
        rw [hM]
        exact (Classical.choose_spec (Classical.choose_spec (hEx (r, (j, k)) h))).1
      · have hM : Mfunc (r, (j, k)) = 0 := by
          dsimp [Mfunc]
          rw [dif_neg h]
        rw [hM]
        positivity
    isNet := by
      intro r j k q
      by_cases h : valid (r, (j, k))
      · have hM : Mfunc (r, (j, k)) = Classical.choose (hEx (r, (j, k)) h) := by
          dsimp [Mfunc]
          rw [dif_pos h]
        have hreps : repsfunc (r, (j, k)) q =
            (Classical.choose (Classical.choose_spec (hEx (r, (j, k)) h)))
              (Fin.cast hM q) := by
          dsimp [repsfunc]
          rw [dif_pos h]
        rw [hreps]
        exact (Classical.choose_spec (Classical.choose_spec (hEx (r, (j, k)) h))).2.1
          (Fin.cast hM q)
      · have hM0 : Mfunc (r, (j, k)) = 0 := by
          dsimp [Mfunc]
          rw [dif_neg h]
        exact Fin.elim0 (Fin.cast hM0 q)
    cover := by
      intro r j k hj1 hjT hk cls TG hTG
      let p : P := (r, (j, k))
      have hp : valid p := ⟨hj1, hjT, hk⟩
      have hM : Mfunc p = Classical.choose (hEx p hp) := by
        dsimp [Mfunc]
        rw [dif_pos hp]
      have hspec := (Classical.choose_spec (Classical.choose_spec (hEx p hp))).2.2 cls TG hTG
      obtain ⟨q, hcls, hx, hv⟩ := hspec
      have hreps : repsfunc p (Fin.cast hM.symm q) =
          (Classical.choose (Classical.choose_spec (hEx p hp))) q := by
        dsimp [repsfunc]
        rw [dif_pos hp]
      refine ⟨Fin.cast hM.symm q, ?_, ?_, ?_⟩
      · rw [hreps]; exact hcls
      · rw [hreps]; exact hx
      · rw [hreps]; exact hv
  }



/-- Step 3 event, strengthened by intersecting with the compact-support event of
`CharacteristicSample.ae_all_mem_support`. -/
theorem probe_step3_event_support
    (B : VlasovBackground) (k_star : ℕ) (γ : ℝ) (hγ0 : 0 < γ)
    (Cnet Ccard Cconc cconc : ℝ) (N0conc : ℕ)
    (N m : ℕ) (R : Fin m → ℝ)
    (hN3 : 3 ≤ N) (hm : m ≤ N) (hL : 1 ≤ probeLog N)
    (hCcard : 0 ≤ Ccard) (hCconc : 0 < Cconc) (hcconc : 0 < cconc)
    (hRlo : ∀ r : Fin m, (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) ≤ R r)
    (hRhi : ∀ r : Fin m, R r ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ))
    (hscale : ∀ r : Fin m, ProbeScaleOK N (R r))
    (hconc : ProbeConcentrationData.{u} B k_star Cconc cconc N0conc)
    (hNconc : N0conc ≤ N)
    (hBig : ProbeStep3BigN k_star γ Ccard Cconc cconc N)
    (PN : ProbeNets B N k_star m R Cnet Ccard)
    {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω) :
    ∃ E : Set Ω, MeasurableSet E ∧ S.P.real E ≥ 1 - Real.exp (-((N : ℝ) ^ γ)) ∧
      ∀ ω ∈ E, (ProbeNetsGood B PN S Cconc ω ∧
        ∀ j : Fin N, ‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0) := by
  classical
  haveI hPinst : IsProbabilityMeasure S.P := S.hP
  obtain ⟨E0, hmeas0, hprob0, hgood0⟩ :=
    probe_step3_event (B := B) (k_star := k_star) (γ := γ) hγ0
      (Cnet := Cnet) (Ccard := Ccard) (Cconc := Cconc) (cconc := cconc)
      (N0conc := N0conc) N m R hN3 hm hL hCcard hCconc hcconc
      hRlo hRhi hscale hconc hNconc hBig PN S
  let support : Set Ω :=
    {ω | ∀ j : Fin N, ‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0}
  have hmeasSupport : MeasurableSet support := by
    have hsupp_eq : support = ⋂ j : Fin N,
        {ω : Ω | ‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0} := by
      ext ω
      simp [support]
    rw [hsupp_eq]
    refine MeasurableSet.iInter (fun j : Fin N => ?_)
    have hf : Measurable (fun ω : Ω => ‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖) :=
      (((measurable_fst.comp (S.hZ_meas j)).norm).add
        ((measurable_snd.comp (S.hZ_meas j)).norm))
    exact measurableSet_le hf measurable_const
  have hae : ∀ᵐ ω ∂S.P, ω ∈ support := S.ae_all_mem_support
  have hzero : S.P supportᶜ = 0 := by
    rw [ae_iff] at hae
    exact hae
  have hnull : S.P.real supportᶜ = 0 := by
    simp [Measure.real, hzero]
  have hdiff : S.P.real (E0 \ support) = 0 := by
    refine measureReal_mono_null (fun ω hω => hω.2) hnull ?_
    exact (measure_lt_top S.P supportᶜ).ne
  have hsplit := measureReal_inter_add_sdiff (μ := S.P) (s := E0) (t := support)
    hmeasSupport (by finiteness)
  have hprob_eq : S.P.real (E0 ∩ support) = S.P.real E0 := by linarith
  refine ⟨E0 ∩ support, hmeas0.inter hmeasSupport, ?_, ?_⟩
  · rw [hprob_eq]
    exact hprob0
  · intro ω hω
    exact ⟨hgood0 ω hω.1, hω.2⟩

lemma probe_Cnet_mul_min_le (C : ℝ) (hC : 0 < C) :
    C * min (1 / (10 * C)) 1 ≤ 1 / 10 := by
  by_cases h : 1 / (10 * C) ≤ 1
  · rw [min_eq_left h]
    field_simp [ne_of_gt hC]
    norm_num
  · push_neg at h
    rw [min_eq_right (le_of_lt h)]
    have h2 : C < 1 / 10 := by
      have h3 := h
      field_simp [ne_of_gt hC] at h3
      linarith
    linarith

/-- **Step 3, packaged.**  For every background `B`, maximal size `k_star` and
`0 < γ < 1/20`, there are constants `Cnet, Ccard, Cconc, cconc > 0` and `N0` such that
for every `N ≥ N0`, every sample of `N` independent initial points, every `m ≤ N` and
every deterministic list of scales in the range `N^{-1/2+γ} ≤ R_i ≤ N^{-1/2+2γ}`,
there exist a net family `PN : ProbeNets B N k_star m R Cnet Ccard` and a measurable
event `E` of probability at least `1 - exp(-N^γ)` on which all representative members
satisfy the interval bounds at scales `R_i` and `4 R_i` on every grid interval of
length at most `2h`.

The constant `Cconc` is the concentration constant from Step 2; the final transfer
(Step 4) is not included here. -/
theorem probe_step3 (B : VlasovBackground) (k_star : ℕ) (γ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 20) :
    ∃ Cnet Ccard Cconc cconc : ℝ,
      0 < Cnet ∧ 0 < Ccard ∧ 0 < Cconc ∧ 0 < cconc ∧ ∃ N0 : ℕ,
        ∀ (N : ℕ), N0 ≤ N →
        ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω)
          (m : ℕ), m ≤ N → ∀ (R : Fin m → ℝ),
          (∀ r : Fin m, (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) ≤ R r ∧
            R r ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ)) →
          ∃ (PN : ProbeNets B N k_star m R Cnet Ccard) (E : Set Ω),
            MeasurableSet E ∧
              S.P.real E ≥ 1 - Real.exp (-((N : ℝ) ^ γ)) ∧
              ∀ ω ∈ E, (ProbeNetsGood B PN S Cconc ω ∧
                ∀ j : Fin N, ‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0) := by
  obtain ⟨Cnet, Cexp, hCnet, hCexp, hNets⟩ := probe_exists_probeNets B k_star
  let c0 : ℝ := min (1 / (10 * Cnet)) 1
  have hc0pos : 0 < c0 := by
    dsimp [c0]
    exact lt_min (by positivity) zero_lt_one
  have hc0le1 : c0 ≤ 1 := min_le_right _ _
  have hCnetc0 : Cnet * c0 ≤ 1 / 10 := probe_Cnet_mul_min_le Cnet hCnet
  let Ccard : ℝ := Cexp * (1 + c0⁻¹)
  have hCcard_pos : 0 < Ccard := by
    dsimp [Ccard]
    positivity
  obtain ⟨Cconc, cconc, N0conc, hCconc, hcconc, hconc⟩ :=
    probe_probeConcentration_data B k_star
  obtain ⟨Nbig, hBigN⟩ := probe_exists_N0_Step3BigN k_star γ hγ0 hγ1
    Ccard Cconc cconc hCcard_pos.le hCconc hcconc
  obtain ⟨Nscale, hScaleN⟩ := probe_exists_N0_step3ScaleOK (γ := γ) hγ0 hγ1
    c0 hc0pos hc0le1
  refine ⟨Cnet, Ccard, Cconc, cconc, hCnet, hCcard_pos, hCconc, hcconc,
    max (max N0conc Nscale) (max Nbig 3), ?_⟩
  intro N hN Ω _ S m hm R hR
  have hNc : N0conc ≤ N := by omega
  have hNs : Nscale ≤ N := by omega
  have hNb : Nbig ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  have hScale := hScaleN N hNs
  have hL : 1 ≤ probeLog N := hScale.1
  have hRlo : ∀ r : Fin m, (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) ≤ R r := fun r => (hR r).1
  have hRhi : ∀ r : Fin m, R r ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) := fun r => (hR r).2
  have hscale : ∀ r : Fin m, ProbeScaleOK N (R r) :=
    fun r => hScale.2.2.2 (R r) (hR r).1 (hR r).2
  have hPN : Nonempty (ProbeNets B N k_star m R Cnet Ccard) :=
    hNets N m R c0 hc0pos hc0le1 hCnetc0 hN3 hL hscale hScale.2.1 hScale.2.2.1
  obtain ⟨PN⟩ := hPN
  have hBig := hBigN N hNb
  obtain ⟨E, hmeas, hprob, hgood⟩ :=
    probe_step3_event_support (B := B) (k_star := k_star) (γ := γ) hγ0
      (Cnet := Cnet) (Ccard := Ccard) (Cconc := Cconc) (cconc := cconc)
      (N0conc := N0conc) N m R hN3 hm hL hCcard_pos.le hCconc hcconc
      hRlo hRhi hscale hconc hNc hBig PN S
  exact ⟨PN, E, hmeas, hprob, hgood⟩


lemma probe_min_one_two_mul_le (M : ℝ) (hM : 0 ≤ M) :
    min 1 (2 * M) ≤ 2 * min 1 M := by
  by_cases h : M ≤ 1 / 2
  · have h1 : 2 * M ≤ 1 := by linarith
    rw [min_eq_right h1, min_eq_right (by linarith : M ≤ 1)]
  · by_cases h2 : M ≤ 1
    · have h1 : 1 ≤ 2 * M := by linarith
      rw [min_eq_left h1, min_eq_right h2]
      linarith
    · push_neg at h2
      rw [min_eq_left (by linarith : (1 : ℝ) ≤ 2 * M),
        min_eq_left (le_of_lt h2)]
      norm_num

lemma probeB_scale_four_le {R : ℝ} (hR : 0 ≤ R) (X' U : ℝ → R3) (t : ℝ) :
    probeB (4 * R) X' U t ≤ 2 * probeB R X' U t := by
  unfold probeB
  have hsqrt : Real.sqrt (4 * R) = 2 * Real.sqrt R := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) R]
    norm_num
  rw [hsqrt]
  set x : ℝ := Real.sqrt R
  set s : ℝ := ‖X' t - U t‖
  have hx : 0 ≤ x := Real.sqrt_nonneg R
  have hs : 0 ≤ s := norm_nonneg _
  have hM : max (2 * x) s ≤ 2 * max x s := by
    refine max_le ?_ ?_
    · have := le_max_left x s
      nlinarith
    · have := le_max_right x s
      nlinarith
  have hMnn : 0 ≤ max x s := le_trans hx (le_max_left x s)
  calc min 1 (max (2 * x) s) ≤ min 1 (2 * max x s) := min_le_min le_rfl hM
    _ ≤ 2 * min 1 (max x s) := probe_min_one_two_mul_le (max x s) hMnn

lemma probeD_scale_four_ge {R : ℝ} (hR : 0 < R) (X' U : ℝ → R3) (t : ℝ) :
    2 * probeD R X' U t ≤ probeD (4 * R) X' U t := by
  have hbR : 0 < probeB R X' U t := probeB_pos hR X' U t
  have hb4 : 0 < probeB (4 * R) X' U t := probeB_pos (by positivity) X' U t
  have hB := probeB_scale_four_le (le_of_lt hR) X' U t
  unfold probeD
  rw [le_div_iff₀ hb4]
  calc (2 * (R / probeB R X' U t)) * probeB (4 * R) X' U t
      = 2 * R * (probeB (4 * R) X' U t / probeB R X' U t) := by
        field_simp [ne_of_gt hbR]
    _ ≤ 2 * R * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ hbR]
        exact hB
    _ = 4 * R := by ring

lemma probeHits_subset_scale_four {R : ℝ} (hR : 0 < R) (X X' : ℝ → R3) {N : ℕ}
    (Y U : Fin N → ℝ → R3) (J' : Set ℝ) :
    probeHits X X' Y U R J' ⊆ probeHits X X' Y U (4 * R) J' := by
  intro j hj
  unfold probeHits at hj ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  obtain ⟨t, htJ, hit⟩ := hj
  refine ⟨t, htJ, ?_⟩
  have hd : probeD R X' (U j) t ≤ probeD (4 * R) X' (U j) t := by
    have h := probeD_scale_four_ge hR X' (U j) t
    have hpos : 0 ≤ probeD R X' (U j) t := (probeD_pos hR X' (U j) t).le
    linarith
  calc probeR X (Y j) t ≤ 10 * probeD R X' (U j) t := hit
    _ ≤ 10 * probeD (4 * R) X' (U j) t := by linarith



lemma probe_min_one_max_sqrt_lipschitz (R s1 s2 : ℝ) :
    |min 1 (max (Real.sqrt R) s1) - min 1 (max (Real.sqrt R) s2)| ≤ |s1 - s2| := by
  have hmax : |max (Real.sqrt R) s1 - max (Real.sqrt R) s2| ≤ |s1 - s2| := by
    have h := abs_max_sub_max_le_abs s1 s2 (Real.sqrt R)
    simpa [max_comm] using h
  have hmin : |min 1 (max (Real.sqrt R) s1) - min 1 (max (Real.sqrt R) s2)| ≤
      |max (Real.sqrt R) s1 - max (Real.sqrt R) s2| := by
    have h := abs_min_sub_min_le_max (1 : ℝ) (max (Real.sqrt R) s1) (1 : ℝ)
      (max (Real.sqrt R) s2)
    simpa using h
  exact hmin.trans hmax

lemma probeB_lipschitz_vectors {R : ℝ} (v1 v2 U1 U2 : R3) :
    |probeB R (fun _ => v1) (fun _ => U1) 0 - probeB R (fun _ => v2) (fun _ => U2) 0|
      ≤ ‖v1 - v2‖ + ‖U1 - U2‖ := by
  have hspeed : |‖v1 - U1‖ - ‖v2 - U2‖| ≤ ‖v1 - v2‖ + ‖U1 - U2‖ := by
    have h := abs_norm_sub_norm_le (v1 - U1) (v2 - U2)
    have hdiff : (v1 - U1) - (v2 - U2) = (v1 - v2) + (U2 - U1) := by abel
    calc |‖v1 - U1‖ - ‖v2 - U2‖| ≤ ‖(v1 - U1) - (v2 - U2)‖ := h
      _ = ‖(v1 - v2) + (U2 - U1)‖ := by rw [hdiff]
      _ ≤ ‖v1 - v2‖ + ‖U2 - U1‖ := norm_add_le _ _
      _ = ‖v1 - v2‖ + ‖U1 - U2‖ := by rw [norm_sub_rev U2 U1]
  have h := probe_min_one_max_sqrt_lipschitz R ‖v1 - U1‖ ‖v2 - U2‖
  simpa [probeB] using h.trans hspeed


lemma probeD_same_scale_bounds {R σ : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hσ : 0 ≤ σ) (hσ4 : σ ≤ Real.sqrt R / 4)
    {v1 v2 U : ℝ → R3} (t : ℝ) (hvv : ‖v1 t - v2 t‖ ≤ σ) :
    (4 / 5) * probeD R v1 U t ≤ probeD R v2 U t ∧
      probeD R v2 U t ≤ (5 / 4) * probeD R v1 U t := by
  have hb1pos : 0 < probeB R v1 U t := probeB_pos hR v1 U t
  have hb2pos : 0 < probeB R v2 U t := probeB_pos hR v2 U t
  have hbase1 : Real.sqrt R ≤ probeB R v1 U t := probeB_ge_sqrt hR1 v1 U t
  have hbase2 : Real.sqrt R ≤ probeB R v2 U t := probeB_ge_sqrt hR1 v2 U t
  have hbil := probeB_lipschitz_vectors (R := R) (v1 t) (v2 t) (U t) (U t)
  have hbil' : |probeB R (fun _ => v1 t) (fun _ => U t) 0 -
      probeB R (fun _ => v2 t) (fun _ => U t) 0| ≤ σ := by
    have h1 : |probeB R (fun _ => v1 t) (fun _ => U t) 0 -
        probeB R (fun _ => v2 t) (fun _ => U t) 0| ≤ ‖v1 t - v2 t‖ := by
      simpa using hbil
    exact h1.trans hvv
  have hlip : |probeB R v1 U t - probeB R v2 U t| ≤ σ := by
    have h1 : probeB R (fun _ => v1 t) (fun _ => U t) 0 = probeB R v1 U t := rfl
    have h2 : probeB R (fun _ => v2 t) (fun _ => U t) 0 = probeB R v2 U t := rfl
    rwa [h1, h2] at hbil'
  have hb1_le : probeB R v1 U t ≤ (5 / 4) * probeB R v2 U t := by
    have h1 : probeB R v1 U t - probeB R v2 U t ≤ σ := (abs_le.mp hlip).2
    have h2 : σ ≤ probeB R v2 U t / 4 := by linarith
    linarith
  have hb2_le : probeB R v2 U t ≤ (5 / 4) * probeB R v1 U t := by
    have h1 : probeB R v2 U t - probeB R v1 U t ≤ σ := by
      have h := (abs_le.mp hlip).1
      linarith
    have h2 : σ ≤ probeB R v1 U t / 4 := by linarith
    linarith
  constructor
  · unfold probeD
    rw [le_div_iff₀ hb2pos]
    have hdiv : probeB R v2 U t / probeB R v1 U t ≤ 5 / 4 := by
      rw [div_le_iff₀ hb1pos]
      nlinarith [hb2_le]
    calc (4 / 5) * (R / probeB R v1 U t) * probeB R v2 U t
        = (4 / 5) * R * (probeB R v2 U t / probeB R v1 U t) := by
          field_simp [ne_of_gt hb1pos]
      _ ≤ (4 / 5) * R * (5 / 4) := by gcongr
      _ = R := by ring
  · have hdiv : probeB R v1 U t / probeB R v2 U t ≤ 5 / 4 := by
      rw [div_le_iff₀ hb2pos]
      nlinarith [hb1_le]
    calc probeD R v2 U t
        = R / probeB R v2 U t := rfl
      _ = (probeB R v1 U t / probeB R v2 U t) * (R / probeB R v1 U t) := by
          field_simp [ne_of_gt hb1pos, ne_of_gt hb2pos]
      _ ≤ (5 / 4) * (R / probeB R v1 U t) := by
          exact mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (5 / 4) * probeD R v1 U t := rfl
lemma probeD_scale_four_tail_cutoff {R η : ℝ} (hR : 0 < R) (hR4 : 4 * R ≤ 1)
    (hη : 0 ≤ η) (hηR : η ≤ R / 4)
    {X' Xs' U : ℝ → R3} {t s' : ℝ}
    (hvel : ‖Xs' s' - X' t‖ ≤ Real.sqrt R) (hU : ‖U t - U s'‖ ≤ η) :
    (3 / 2) * probeD R X' U t ≤ probeD (4 * R) Xs' U s' := by
  let v : R3 := Xs' s'
  let x : R3 := X' t
  let u : R3 := U t
  let u' : R3 := U s'
  have hD1 : 2 * probeD R (fun _ => x) (fun _ => u) 0 ≤
      probeD (4 * R) (fun _ => v) (fun _ => u) 0 :=
    probeD_scale_four_ge_two_mul_of_perturb hR (Real.sqrt_nonneg R) le_rfl
      (v₁ := fun _ => v) (v₂ := fun _ => x) (U := fun _ => u) (t := 0)
      (by simpa [v, x] using hvel)
  have hblip := probeB_lipschitz_vectors (R := 4 * R) v v u u'
  have hblip' : |probeB (4 * R) (fun _ => v) (fun _ => u) 0 -
      probeB (4 * R) (fun _ => v) (fun _ => u') 0| ≤ η := by
    have h' : |probeB (4 * R) (fun _ => v) (fun _ => u) 0 -
        probeB (4 * R) (fun _ => v) (fun _ => u') 0| ≤ ‖u - u'‖ := by
      simpa [v, u, u'] using hblip
    have h'' : ‖u - u'‖ ≤ η := by simpa [u, u'] using hU
    exact h'.trans h''
  let b1 : ℝ := probeB (4 * R) (fun _ => v) (fun _ => u) 0
  let b2 : ℝ := probeB (4 * R) (fun _ => v) (fun _ => u') 0
  have hb1pos : 0 < b1 := probeB_pos (by positivity) (fun _ => v) (fun _ => u) 0
  have hb2pos : 0 < b2 := probeB_pos (by positivity) (fun _ => v) (fun _ => u') 0
  have hb1_ge : Real.sqrt (4 * R) ≤ b1 :=
    probeB_ge_sqrt hR4 (fun _ => v) (fun _ => u) 0
  have hsqrt4 : Real.sqrt (4 * R) = 2 * Real.sqrt R := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) R]
    norm_num
  have hR1 : R ≤ 1 := by linarith
  have hRle_sqrt : R ≤ Real.sqrt R := by
    calc R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR.le).symm
      _ ≤ Real.sqrt R := Real.sqrt_le_sqrt (by nlinarith)
  have hb1_8 : 8 * η ≤ b1 := by
    have h1 : 8 * η ≤ 2 * R := by linarith
    have h2 : 2 * R ≤ 2 * Real.sqrt R := by nlinarith
    have h3 : 2 * Real.sqrt R = Real.sqrt (4 * R) := hsqrt4.symm
    linarith [hb1_ge]
  have hb2_le : b2 ≤ b1 + η := by
    have h := (abs_le.mp hblip').1
    linarith
  have hb2_le' : b2 ≤ (9 / 8) * b1 := by nlinarith [hb2_le, hb1_8]
  have hD2 : (8 / 9) * probeD (4 * R) (fun _ => v) (fun _ => u) 0 ≤
      probeD (4 * R) (fun _ => v) (fun _ => u') 0 := by
    unfold probeD
    rw [le_div_iff₀ hb2pos]
    have hb2b1 : b2 / b1 ≤ 9 / 8 := by
      rw [div_le_iff₀ hb1pos]
      nlinarith [hb2_le']
    have hcalc : (8 / 9) * (4 * R / b1) * b2 = (8 / 9) * (4 * R) * (b2 / b1) := by
      field_simp [ne_of_gt hb1pos]
    rw [hcalc]
    calc (8 / 9) * (4 * R) * (b2 / b1) ≤ (8 / 9) * (4 * R) * (9 / 8) := by
          gcongr
      _ = 4 * R := by ring
  have hdR : probeD R (fun _ => x) (fun _ => u) 0 ≤
      (1 / 2) * probeD (4 * R) (fun _ => v) (fun _ => u) 0 := by linarith
  have hD2' : probeD (4 * R) (fun _ => v) (fun _ => u) 0 ≤
      (9 / 8) * probeD (4 * R) (fun _ => v) (fun _ => u') 0 := by
    nlinarith [hD2]
  have hconst : (3 / 2) * probeD R (fun _ => x) (fun _ => u) 0 ≤
      probeD (4 * R) (fun _ => v) (fun _ => u') 0 := by
    calc (3 / 2) * probeD R (fun _ => x) (fun _ => u) 0
        ≤ (3 / 2) * ((1 / 2) * probeD (4 * R) (fun _ => v) (fun _ => u) 0) := by
            exact mul_le_mul_of_nonneg_left hdR (by norm_num)
      _ = (3 / 4) * probeD (4 * R) (fun _ => v) (fun _ => u) 0 := by ring
      _ ≤ (3 / 4) * ((9 / 8) * probeD (4 * R) (fun _ => v) (fun _ => u') 0) := by
            exact mul_le_mul_of_nonneg_left hD2' (by norm_num)
      _ = (27 / 32) * probeD (4 * R) (fun _ => v) (fun _ => u') 0 := by ring
      _ ≤ probeD (4 * R) (fun _ => v) (fun _ => u') 0 := by
            have hnn : 0 ≤ probeD (4 * R) (fun _ => v) (fun _ => u') 0 :=
              (probeD_pos (by positivity) _ _ 0).le
            nlinarith
  have hbridge1 : probeD R (fun _ => x) (fun _ => u) 0 = probeD R X' U t := by
    dsimp [x, u]
    rfl
  have hbridge2 : probeD (4 * R) (fun _ => v) (fun _ => u') 0 =
      probeD (4 * R) Xs' U s' := by
    dsimp [v, u']
    rfl
  rw [hbridge1, hbridge2] at hconst
  exact hconst

lemma probeHit_imp_scale_four {R σ : ℝ} (hR : 0 < R) (hσ : 0 ≤ σ)
    (hσR : σ ≤ Real.sqrt R) {X X' Xs Xs' Y U : ℝ → R3} {t : ℝ}
    (hx : ‖X t - Xs t‖ ≤ R / 10) (hv : ‖X' t - Xs' t‖ ≤ σ)
    (hXhit : probeR X Y t ≤ 10 * probeD R X' U t) :
    probeR Xs Y t ≤ 10 * probeD (4 * R) Xs' U t := by
  have hd : 2 * probeD R X' U t ≤ probeD (4 * R) Xs' U t :=
    probeD_scale_four_ge_two_mul_of_perturb hR hσ hσR (v₁ := Xs') (v₂ := X') (U := U) (t := t) (by rw [norm_sub_rev]; exact hv)
  have hdx : R ≤ probeD R X' U t := le_probeD hR X' U t
  have htri : probeR Xs Y t ≤ probeR X Y t + R / 10 := by
    unfold probeR
    have heq : (Xs t - X t) + (X t - Y t) = Xs t - Y t :=
      sub_add_sub_cancel (Xs t) (X t) (Y t)
    calc ‖Xs t - Y t‖ = ‖(Xs t - X t) + (X t - Y t)‖ := by rw [heq]
      _ ≤ ‖Xs t - X t‖ + ‖X t - Y t‖ := norm_add_le (Xs t - X t) (X t - Y t)
      _ ≤ R / 10 + ‖X t - Y t‖ := by
          have hx' : ‖Xs t - X t‖ ≤ R / 10 := by
            rw [norm_sub_rev]
            exact hx
          linarith
      _ = ‖X t - Y t‖ + R / 10 := by ring
  have h10 : 10 * probeD R X' U t ≤ 5 * probeD (4 * R) Xs' U t := by linarith
  have hpos : R / 10 ≤ (1 / 10) * probeD (4 * R) Xs' U t := by
    have hdR : R ≤ probeD (4 * R) Xs' U t := by
      have h := le_probeD (R := 4 * R) (by positivity) Xs' U t
      linarith
    linarith
  linarith [htri, hXhit, hx, h10, hpos]


lemma probeHit_imp_scale_four_tail {R η : ℝ} (hR : 0 < R) (hR4 : 4 * R ≤ 1)
    (hη : 0 ≤ η) (hηR : η ≤ R / 4)
    {X Xs X' Xs' Y U : ℝ → R3} {t s' : ℝ}
    (hx_s : ‖Xs s' - X s'‖ ≤ R / 10)
    (hx_tail : ‖X t - X s'‖ ≤ η)
    (hY_tail : ‖Y t - Y s'‖ ≤ η)
    (hvel : ‖Xs' s' - X' t‖ ≤ Real.sqrt R)
    (hU_tail : ‖U t - U s'‖ ≤ η)
    (hXhit : probeR X Y t ≤ 10 * probeD R X' U t) :
    probeR Xs Y s' ≤ 10 * probeD (4 * R) Xs' U s' := by
  let D : ℝ := probeD (4 * R) Xs' U s'
  have hcut := probeD_scale_four_tail_cutoff hR hR4 hη hηR hvel hU_tail
  have hdR : probeD R X' U t ≤ (2 / 3) * D := by
    dsimp [D]
    linarith
  have hDpos : 0 ≤ D := (probeD_pos (by positivity) Xs' U s').le
  have hDge : 4 * R ≤ D := by
    dsimp [D]
    exact le_probeD (by positivity) Xs' U s'
  have htri : probeR Xs Y s' ≤ probeR X Y t + R / 10 + 2 * η := by
    have h1 : ‖Xs s' - X s'‖ ≤ R / 10 := hx_s
    have h2 : ‖X s' - X t‖ ≤ η := by
      rw [norm_sub_rev]
      exact hx_tail
    have h3 : ‖X t - Y t‖ = probeR X Y t := rfl
    have h4 : ‖Y t - Y s'‖ ≤ η := hY_tail
    calc probeR Xs Y s'
        = ‖Xs s' - Y s'‖ := rfl
      _ ≤ ‖Xs s' - X s'‖ + ‖X s' - Y s'‖ := by
          have heq : Xs s' - Y s' = (Xs s' - X s') + (X s' - Y s') := by abel
          rw [heq]
          exact norm_add_le _ _
      _ ≤ ‖Xs s' - X s'‖ + (‖X s' - X t‖ + ‖X t - Y s'‖) := by
          have heq : X s' - Y s' = (X s' - X t) + (X t - Y s') := by abel
          have h := norm_add_le (X s' - X t) (X t - Y s')
          rw [heq]
          exact add_le_add (le_refl _) h
      _ ≤ ‖Xs s' - X s'‖ + (‖X s' - X t‖ + (‖X t - Y t‖ + ‖Y t - Y s'‖)) := by
          have heq : X t - Y s' = (X t - Y t) + (Y t - Y s') := by abel
          have h' : ‖X t - Y s'‖ ≤ ‖X t - Y t‖ + ‖Y t - Y s'‖ := by
            rw [heq]
            exact norm_add_le _ _
          exact add_le_add (le_refl _) (add_le_add (le_refl _) h')
      _ ≤ R / 10 + (η + (probeR X Y t + η)) := by
          have h3' : ‖X t - Y t‖ ≤ probeR X Y t := h3.le
          nlinarith [h1, h2, h3', h4]
      _ = probeR X Y t + R / 10 + 2 * η := by ring
  have htail : R / 10 + 2 * η ≤ (3 / 20) * D := by
    have h1 : η ≤ R / 4 := hηR
    have h2 : 2 * η ≤ R / 2 := by linarith
    have h3 : R ≤ D / 4 := by linarith
    linarith
  have hmain : probeR Xs Y s' ≤ (409 / 60) * D := by
    have h1 : probeR Xs Y s' ≤ 10 * probeD R X' U t + (R / 10 + 2 * η) := by
      linarith [htri, hXhit]
    have h2 : probeD R X' U t ≤ (2 / 3) * D := hdR
    have h3 : R / 10 + 2 * η ≤ (3 / 20) * D := htail
    calc probeR Xs Y s' ≤ 10 * probeD R X' U t + (R / 10 + 2 * η) := h1
      _ ≤ 10 * ((2 / 3) * D) + (3 / 20) * D := by
          exact add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num)) h3
      _ = (409 / 60) * D := by ring
  dsimp [D] at hmain hDpos
  nlinarith [hmain, hDpos]

lemma probeHits_subset_scale_four_of_close {R σ : ℝ} (hR : 0 < R) (hσ : 0 ≤ σ)
    (hσR : σ ≤ Real.sqrt R) {X X' Xs Xs' : ℝ → R3} {N : ℕ}
    (Y U : Fin N → ℝ → R3) (J' : Set ℝ) (s' : ℝ)
    (hJ : J' ⊆ Icc 0 s')
    (hx : ∀ t ∈ Icc 0 s', ‖X t - Xs t‖ ≤ R / 10)
    (hv : ∀ t ∈ Icc 0 s', ‖X' t - Xs' t‖ ≤ σ) :
    probeHits X X' Y U R J' ⊆ probeHits Xs Xs' Y U (4 * R) J' := by
  intro j hj
  unfold probeHits at hj ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  obtain ⟨t, htJ, hit⟩ := hj
  refine ⟨t, htJ, ?_⟩
  exact probeHit_imp_scale_four hR hσ hσR (hx t (hJ htJ)) (hv t (hJ htJ)) hit

lemma probeHits20_subset_scale_four_of_close {R σ : ℝ} (hR : 0 < R) (hσ : 0 ≤ σ)
    (hσR : σ ≤ Real.sqrt R) {X X' Xs Xs' : ℝ → R3} {N : ℕ}
    (Y U : Fin N → ℝ → R3) (J' : Set ℝ) (s' : ℝ)
    (hJ : J' ⊆ Icc 0 s')
    (hx : ∀ t ∈ Icc 0 s', ‖X t - Xs t‖ ≤ R / 10)
    (hv : ∀ t ∈ Icc 0 s', ‖X' t - Xs' t‖ ≤ σ) :
    probeHits20 X X' Y U R J' ⊆ probeHits20 Xs Xs' Y U (4 * R) J' := by
  intro j hj
  unfold probeHits20 at hj ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  obtain ⟨t, htJ, hit⟩ := hj
  refine ⟨t, htJ, ?_⟩
  have hd : 2 * probeD R X' (U j) t ≤ probeD (4 * R) Xs' (U j) t :=
    probeD_scale_four_ge_two_mul_of_perturb hR hσ hσR (v₁ := Xs') (v₂ := X') (U := U j) (t := t) (by rw [norm_sub_rev]; exact hv t (hJ htJ))
  have hdx : R ≤ probeD R X' (U j) t := le_probeD hR X' (U j) t
  have htri : probeR Xs (Y j) t ≤ probeR X (Y j) t + R / 10 := by
    unfold probeR
    have heq : (Xs t - X t) + (X t - Y j t) = Xs t - Y j t :=
      sub_add_sub_cancel (Xs t) (X t) (Y j t)
    calc ‖Xs t - Y j t‖ = ‖(Xs t - X t) + (X t - Y j t)‖ := by rw [heq]
      _ ≤ ‖Xs t - X t‖ + ‖X t - Y j t‖ := norm_add_le (Xs t - X t) (X t - Y j t)
      _ ≤ R / 10 + ‖X t - Y j t‖ := by
          have hx' : ‖Xs t - X t‖ ≤ R / 10 := by
            rw [norm_sub_rev]
            exact hx t (hJ htJ)
          linarith
      _ = ‖X t - Y j t‖ + R / 10 := by ring
  have h20 : 20 * probeD R X' (U j) t ≤ 10 * probeD (4 * R) Xs' (U j) t := by linarith
  have hpos : R / 10 ≤ (1 / 10) * probeD (4 * R) Xs' (U j) t := by
    have hdR : R ≤ probeD (4 * R) Xs' (U j) t := by
      have h := le_probeD (R := 4 * R) (by positivity) Xs' (U j) t
      linarith
    linarith
  linarith [htri, hit, h20, hpos]


lemma probe_timeGridPoint_le_iff {N : ℕ} (hN : 1 ≤ N) {u v : ℕ} :
    timeGridPoint N u ≤ timeGridPoint N v ↔ u ≤ v := by
  unfold timeGridPoint
  rw [mul_le_mul_iff_of_pos_right (timeGridStep_pos hN)]
  exact Nat.cast_le

lemma probe_exists_timeGridInterval_prefix (N : ℕ) (hN : 1 ≤ N) (j : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ timeGridPoint N j) :
    ∃ ka kb : ℕ, ka ≤ kb ∧ kb ≤ j ∧
      timeGridPoint N ka ≤ a ∧ b ≤ timeGridPoint N kb ∧
      timeGridPoint N kb - timeGridPoint N ka ≤ (b - a) + 2 * timeGridStep N := by
  obtain ⟨ka, kb0, hka, hkb0, hlen⟩ := exists_timeGridInterval N hN ha hab
  let kb : ℕ := min kb0 j
  have hkb_le_j : kb ≤ j := min_le_right _ _
  have hkb_le_kb0 : kb ≤ kb0 := min_le_left _ _
  have hgrid_le : timeGridPoint N kb ≤ timeGridPoint N kb0 :=
    (probe_timeGridPoint_le_iff hN).mpr hkb_le_kb0
  have hb_le_kb : b ≤ timeGridPoint N kb := by
    by_cases h : kb0 ≤ j
    · have hkb : kb = kb0 := min_eq_left h
      rw [hkb]
      exact hkb0
    · have hkb : kb = j := min_eq_right (le_of_lt (lt_of_not_ge h))
      rw [hkb]
      exact hb
  have hka_le_kb : ka ≤ kb := by
    rw [← probe_timeGridPoint_le_iff hN]
    exact hka.trans (hab.trans (hb_le_kb))
  have hlen' : timeGridPoint N kb - timeGridPoint N ka ≤ (b - a) + 2 * timeGridStep N := by
    linarith
  exact ⟨ka, kb, hka_le_kb, hkb_le_j, hka, hb_le_kb, hlen'⟩

/-- **Step 4, common-interval hit count.**  If a probe `(X,X')` agrees with a net
representative `(Xs,Xs')` on the rounded prefix `[0,s']` to within `R/10` in position and
`√R` in velocity, and `J' ⊆ [0,s']` is a closed interval of length at most `h`, then the
number of `10 d`-hits of `X` on `J'` is bounded by the representative's `4R`-scale
interval bound on the grid-rounded interval. -/
theorem probeHits_card_le_of_grid
    (B : VlasovBackground) {N k_star m : ℕ} {R : Fin m → ℝ} {Cnet Ccard Cconc : ℝ}
    (PN : ProbeNets B N k_star m R Cnet Ccard)
    {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω) (ω : Ω)
    (hgood : ProbeNetsGood B PN S Cconc ω)
    (hN1 : 1 ≤ N) (hstep : 2 * timeGridStep N ≤ probeH N)
    (r : Fin m) (j k : ℕ) (hj1 : 1 ≤ j) (hjT : timeGridPoint N j ≤ B.T) (hk : k ≤ k_star)
    (q : Fin (PN.M r j k)) (i : Fin k)
    (hRpos : 0 < R r)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ timeGridPoint N j)
    (hlen : b - a ≤ probeH N)
    {X X' : ℝ → R3}
    (hx : ∀ t ∈ Icc 0 (timeGridPoint N j),
      ‖X t - ((PN.reps r j k q).x i) t‖ ≤ R r / 10)
    (hv : ∀ t ∈ Icc 0 (timeGridPoint N j),
      ‖X' t - ((PN.reps r j k q).v i) t‖ ≤ Real.sqrt (R r)) :
    ((probeHits X X' (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (R r) (Icc a b)).card : ℝ) ≤
      Cconc * (N : ℝ) * (4 * R r) ^ 2 * probeH N := by
  classical
  obtain ⟨ka, kb, hkakb, hkbj, hka_le, hkb_ge, hlen2⟩ :=
    probe_exists_timeGridInterval_prefix N hN1 j ha hab hb
  have hlen2' : ((kb - ka : ℕ) : ℝ) * timeGridStep N ≤ 2 * probeH N := by
    have hsub : timeGridPoint N kb - timeGridPoint N ka =
        ((kb - ka : ℕ) : ℝ) * timeGridStep N := by
      unfold timeGridPoint
      rw [Nat.cast_sub hkakb]
      ring
    have hle : (b - a) + 2 * timeGridStep N ≤ 2 * probeH N := by linarith
    linarith
  have hgoodInterval := hgood r j hj1 hjT k hk q i ka kb hkakb hkbj hlen2'
  have hcardRep := hgoodInterval.2.1
  have hJsub : Icc a b ⊆ Icc 0 (timeGridPoint N j) := by
    intro t ht
    exact ⟨ha.trans ht.1, ht.2.trans hb⟩
  have h1 := probeHits_subset_scale_four_of_close (R := R r) (σ := Real.sqrt (R r))
    hRpos (Real.sqrt_nonneg (R r)) le_rfl
    (X := X) (X' := X') (Xs := (PN.reps r j k q).x i) (Xs' := (PN.reps r j k q).v i)
    (Y := fun l t => S.Y l t ω) (U := fun l t => S.U l t ω)
    (J' := Icc a b) (s' := timeGridPoint N j) hJsub hx hv
  have h2 : probeHits ((PN.reps r j k q).x i) ((PN.reps r j k q).v i)
      (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (4 * R r) (Icc a b) ⊆
      probeHits ((PN.reps r j k q).x i) ((PN.reps r j k q).v i)
        (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (4 * R r)
        (Icc (timeGridPoint N ka) (timeGridPoint N kb)) := by
    intro l hl
    unfold probeHits at hl ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    obtain ⟨t, ht, hit⟩ := hl
    exact ⟨t, ⟨hka_le.trans ht.1, ht.2.trans hkb_ge⟩, hit⟩
  have hsub := h1.trans h2
  have hcardReal : ((probeHits X X' (fun l t => S.Y l t ω) (fun l t => S.U l t ω)
      (R r) (Icc a b)).card : ℝ) ≤
      ((probeHits ((PN.reps r j k q).x i) ((PN.reps r j k q).v i)
        (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (4 * R r)
        (Icc (timeGridPoint N ka) (timeGridPoint N kb))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcardReal.trans hcardRep


namespace TestGroup

variable {k : ℕ} (TG : TestGroup k)

/-- Time-step bound for the corrected velocity `u`: over an interval of length `b-a`
inside `TG.J`, `u` changes by at most `(C N + Emax)(b-a)`. -/
lemma probe_norm_u_sub_le {k_star : ℕ} (hk : k ≤ k_star) (i : Fin k) {a b : ℝ}
    (ha : a ∈ TG.J) (hb : b ∈ TG.J) (hab : a ≤ b) :
    ‖TG.u i b - TG.u i a‖ ≤
      ((k_star : ℝ) * (gmConst k_star TG.G TG.C₀ TG.Emax) ^ 2 * TG.N + TG.Emax) *
        (b - a) := by
  have hJ : Icc a b ⊆ TG.J := Icc_subset_Icc ha.1 hb.2
  have hu : TG.u i b - TG.u i a = ∫ t in a..b, TG.uDeriv i t := by
    simpa [GroupSystem.uDeriv, GroupSystem.partners] using TG.hu_int i a ha b hb
  have hint : IntervalIntegrable (TG.uDeriv i) volume a b :=
    uDeriv_intervalIntegrable_I TG hab hJ i
  have hmono : ∫ t in a..b, ‖TG.uDeriv i t‖ ≤
      ∫ t in a..b, ((k_star : ℝ) * (gmConst k_star TG.G TG.C₀ TG.Emax) ^ 2 * TG.N + TG.Emax) := by
    refine intervalIntegral.integral_mono_on hab hint.norm (intervalIntegrable_const) ?_
    intro t ht
    exact TG.norm_uDeriv_le hk i (hJ ht)
  calc ‖TG.u i b - TG.u i a‖
      = ‖∫ t in a..b, TG.uDeriv i t‖ := by rw [hu]
    _ ≤ ∫ t in a..b, ‖TG.uDeriv i t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t in a..b, ((k_star : ℝ) * (gmConst k_star TG.G TG.C₀ TG.Emax) ^ 2 * TG.N + TG.Emax) :=
        hmono
    _ = ((k_star : ℝ) * (gmConst k_star TG.G TG.C₀ TG.Emax) ^ 2 * TG.N + TG.Emax) *
        (b - a) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Time-step bound for `v = u + g` with an arbitrary pointwise bound `B` on `g`. -/
lemma probe_norm_v_sub_le_of_g_bound {k_star : ℕ} (hk : k ≤ k_star) (i : Fin k) {a b : ℝ}
    (ha : a ∈ TG.J) (hb : b ∈ TG.J) (hab : a ≤ b)
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ t ∈ TG.J, ‖TG.g i t‖ ≤ B) :
    ‖TG.v i b - TG.v i a‖ ≤
      ((k_star : ℝ) * (gmConst k_star TG.G TG.C₀ TG.Emax) ^ 2 * TG.N + TG.Emax) *
        (b - a) + 2 * B := by
  have hvb := TG.hv_eq i b hb
  have hva := TG.hv_eq i a ha
  have hsplit : TG.v i b - TG.v i a =
      (TG.u i b - TG.u i a) + (TG.g i b - TG.g i a) := by
    rw [hvb, hva]
    abel
  have h1 := TG.probe_norm_u_sub_le hk i ha hb hab
  have h2 : ‖TG.g i b - TG.g i a‖ ≤ 2 * B := by
    calc ‖TG.g i b - TG.g i a‖ ≤ ‖TG.g i b‖ + ‖TG.g i a‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hg b hb) (hg a ha)
      _ = 2 * B := by ring
  calc ‖TG.v i b - TG.v i a‖
      = ‖(TG.u i b - TG.u i a) + (TG.g i b - TG.g i a)‖ := by rw [hsplit]
    _ ≤ ‖TG.u i b - TG.u i a‖ + ‖TG.g i b - TG.g i a‖ := norm_add_le _ _
    _ ≤ (((k_star : ℝ) * (gmConst k_star TG.G TG.C₀ TG.Emax) ^ 2 * TG.N + TG.Emax) *
          (b - a)) + 2 * B := add_le_add h1 h2

lemma probe_norm_v_sub_le {k_star : ℕ} (hk : k ≤ k_star) (i : Fin k) {a b : ℝ}
    (ha : a ∈ TG.J) (hb : b ∈ TG.J) (hab : a ≤ b) :
    ‖TG.v i b - TG.v i a‖ ≤
      ((k_star : ℝ) * (gmConst k_star TG.G TG.C₀ TG.Emax) ^ 2 * TG.N + TG.Emax) *
        (b - a) + 2 * (TG.G * TG.N ^ (-(1 / 3 : ℝ))) := by
  have hB : 0 ≤ TG.G * TG.N ^ (-(1 / 3 : ℝ)) :=
    mul_nonneg TG.hG (Real.rpow_nonneg TG.hN.le _)
  exact TG.probe_norm_v_sub_le_of_g_bound hk i ha hb hab hB (fun t ht => TG.hg_bound i t ht)

end TestGroup


/-- **Step 4, tail hit count.**  Same as `probeHits_card_le_of_grid`, but for an interval
`[a,b]` that extends past the rounded prefix.  Hits before the prefix are handled by the
common-interval transfer; hits after it are sent to the last grid point using the tail
position/velocity estimates supplied as hypotheses. -/
theorem probeHits_card_le_of_grid_tail
    (B : VlasovBackground) {N k_star m : ℕ} {R : Fin m → ℝ} {Cnet Ccard Cconc : ℝ}
    (PN : ProbeNets B N k_star m R Cnet Ccard)
    {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω) (ω : Ω)
    (hgood : ProbeNetsGood B PN S Cconc ω)
    (hN1 : 1 ≤ N) (hstep : 2 * timeGridStep N ≤ probeH N)
    (r : Fin m) (j k : ℕ) (hj1 : 1 ≤ j) (hjT : timeGridPoint N j ≤ B.T) (hk : k ≤ k_star)
    (q : Fin (PN.M r j k)) (i : Fin k)
    (hRpos : 0 < R r) (hR4 : 4 * R r ≤ 1)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb_tail : timeGridPoint N j < b)
    (hlen : b - a ≤ probeH N)
    {X X' : ℝ → R3}
    (hx : ∀ t ∈ Icc 0 (timeGridPoint N j),
      ‖X t - ((PN.reps r j k q).x i) t‖ ≤ R r / 10)
    (hv : ∀ t ∈ Icc 0 (timeGridPoint N j),
      ‖X' t - ((PN.reps r j k q).v i) t‖ ≤ Real.sqrt (R r))
    (η : ℝ) (hη : 0 ≤ η) (hηR : η ≤ R r / 4)
    (hx_tail : ∀ t ∈ Icc a b, timeGridPoint N j < t →
      ‖X t - X (timeGridPoint N j)‖ ≤ η)
    (hY_tail : ∀ l : Fin N, ∀ t ∈ Icc a b, timeGridPoint N j < t →
      ‖S.Y l t ω - S.Y l (timeGridPoint N j) ω‖ ≤ η)
    (hU_tail : ∀ l : Fin N, ∀ t ∈ Icc a b, timeGridPoint N j < t →
      ‖S.U l t ω - S.U l (timeGridPoint N j) ω‖ ≤ η)
    (hvel_tail : ∀ t ∈ Icc a b, timeGridPoint N j < t →
      ‖((PN.reps r j k q).v i) (timeGridPoint N j) - X' t‖ ≤ Real.sqrt (R r)) :
    ((probeHits X X' (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (R r) (Icc a b)).card : ℝ) ≤
      Cconc * (N : ℝ) * (4 * R r) ^ 2 * probeH N := by
  classical
  obtain ⟨ka, hka_le, hka_err⟩ := exists_timeGridPoint_le N hN1 ha
  let a_idx : ℕ := min ka j
  have ha_idx_le_j : a_idx ≤ j := min_le_right _ _
  have hgrid_a_le : timeGridPoint N a_idx ≤ a := by
    dsimp [a_idx]
    by_cases h : ka ≤ j
    · rw [min_eq_left h]
      exact hka_le
    · have hjk : j ≤ ka := le_of_lt (lt_of_not_ge h)
      rw [min_eq_right hjk]
      exact (probe_timeGridPoint_le_iff hN1).mpr hjk |>.trans hka_le
  have hgrid_a_le_s' : timeGridPoint N a_idx ≤ timeGridPoint N j :=
    (probe_timeGridPoint_le_iff hN1).mpr ha_idx_le_j
  have hlen2 : timeGridPoint N j - timeGridPoint N a_idx ≤
      (b - a) + timeGridStep N := by
    by_cases hcase : a_idx = j
    · have : timeGridPoint N j - timeGridPoint N a_idx = 0 := by rw [hcase]; ring
      linarith
    · have hka_lt : ka < j := by
        by_contra hge
        have hjk : j ≤ ka := le_of_not_gt hge
        have : a_idx = j := by
          dsimp [a_idx]
          rw [min_eq_right hjk]
        exact hcase this
      have ha_idx_eq : a_idx = ka := by
        dsimp [a_idx]
        rw [min_eq_left (le_of_lt hka_lt)]
      have hka_step : timeGridPoint N (ka + 1) = timeGridPoint N ka + timeGridStep N := by
        unfold timeGridPoint
        push_cast
        ring
      have ha_lt_s' : a < timeGridPoint N j := by
        have hlt : a - timeGridPoint N ka < timeGridStep N := hka_err
        have h1 : a < timeGridPoint N ka + timeGridStep N := by linarith
        have h2 : timeGridPoint N ka + timeGridStep N = timeGridPoint N (ka + 1) := hka_step.symm
        have h3 : timeGridPoint N (ka + 1) ≤ timeGridPoint N j :=
          (probe_timeGridPoint_le_iff hN1).mpr (by omega)
        linarith
      have h1 : timeGridPoint N j - a ≤ b - a := by linarith
      have h2 : a - timeGridPoint N ka ≤ timeGridStep N := le_of_lt hka_err
      have h3 : timeGridPoint N j - timeGridPoint N a_idx = timeGridPoint N j - timeGridPoint N ka := by
        rw [ha_idx_eq]
      rw [h3]
      linarith
  have hlen2' : ((j - a_idx : ℕ) : ℝ) * timeGridStep N ≤ 2 * probeH N := by
    have hsub : timeGridPoint N j - timeGridPoint N a_idx =
        ((j - a_idx : ℕ) : ℝ) * timeGridStep N := by
      unfold timeGridPoint
      rw [Nat.cast_sub ha_idx_le_j]
      ring
    have hle : (b - a) + timeGridStep N ≤ 2 * probeH N := by linarith
    linarith
  have hgoodInterval := hgood r j hj1 hjT k hk q i a_idx j ha_idx_le_j le_rfl hlen2'
  have hcardRep := hgoodInterval.2.1
  have hsub : probeHits X X' (fun l t => S.Y l t ω) (fun l t => S.U l t ω)
      (R r) (Icc a b) ⊆
      probeHits ((PN.reps r j k q).x i) ((PN.reps r j k q).v i)
        (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (4 * R r)
        (Icc (timeGridPoint N a_idx) (timeGridPoint N j)) := by
    intro l hl
    unfold probeHits at hl ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    obtain ⟨t, ht, hit⟩ := hl
    by_cases hts : t ≤ timeGridPoint N j
    · refine ⟨t, ?_, ?_⟩
      · exact ⟨hgrid_a_le.trans ht.1, hts⟩
      · exact probeHit_imp_scale_four hRpos (Real.sqrt_nonneg _) le_rfl
          (hx t ⟨ha.trans ht.1, hts⟩) (hv t ⟨ha.trans ht.1, hts⟩) hit
    · have hst : timeGridPoint N j < t := lt_of_not_ge hts
      refine ⟨timeGridPoint N j, ?_, ?_⟩
      · exact ⟨hgrid_a_le_s', le_rfl⟩
      have hs'_nonneg : 0 ≤ timeGridPoint N j := by
        unfold timeGridPoint
        exact mul_nonneg (Nat.cast_nonneg _) (timeGridStep_pos hN1).le
      have hh := probeHit_imp_scale_four_tail (R := R r) (η := η) hRpos hR4 hη hηR
          (X := X) (Xs := (PN.reps r j k q).x i) (X' := X') (Xs' := (PN.reps r j k q).v i)
          (Y := fun u => S.Y l u ω) (U := fun u => S.U l u ω) (t := t)
          (s' := timeGridPoint N j)
          (by
            rw [norm_sub_rev]
            exact hx (timeGridPoint N j) ⟨hs'_nonneg, le_rfl⟩)
          (hx_tail t ht hst) (hY_tail l t ht hst) (hvel_tail t ht hst) (hU_tail l t ht hst) hit
      simpa using hh
  have hcardReal : ((probeHits X X' (fun l t => S.Y l t ω) (fun l t => S.U l t ω)
      (R r) (Icc a b)).card : ℝ) ≤
      ((probeHits ((PN.reps r j k q).x i) ((PN.reps r j k q).v i)
        (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (4 * R r)
        (Icc (timeGridPoint N a_idx) (timeGridPoint N j))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcardReal.trans hcardRep

lemma probe_norm_coulombK_sub_le_of_ge {y y' : R3} {ρ : ℝ} (hρ : 0 < ρ)
    (hy : ρ ≤ ‖y‖) (hy' : ρ ≤ ‖y'‖) :
    ‖coulombK y - coulombK y'‖ ≤ (4 / ρ ^ 3) * ‖y - y'‖ := by
  have hy0 : y ≠ 0 := by
    intro h
    rw [h] at hy
    simp at hy
    linarith
  have hy'0 : y' ≠ 0 := by
    intro h
    rw [h] at hy'
    simp at hy'
    linarith
  have hN : (0 : ℝ) < 1 := by norm_num
  have h := norm_coulombK_sub_le (N := 1) hN hy0 hy'0
  simp only [inv_one, one_smul] at h
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hr' : 0 < ‖y'‖ := norm_pos_iff.mpr hy'0
  have hk : secantKernel 2 1 ‖y‖ ‖y'‖ ≤ 4 / ρ ^ 3 := by
    unfold secantKernel
    field_simp [ne_of_gt hr, ne_of_gt hr', ne_of_gt hρ]
    have h1 : ρ * ρ ≤ ‖y‖ * ‖y'‖ :=
      mul_le_mul hy hy' hρ.le (norm_nonneg y)
    have h2 : (‖y‖ + ‖y'‖) * ρ ≤ 2 * (‖y‖ * ‖y'‖) := by
      have h2a : ‖y‖ * ρ ≤ ‖y‖ * ‖y'‖ :=
        mul_le_mul_of_nonneg_left hy' hr.le
      have h2b : ‖y'‖ * ρ ≤ ‖y‖ * ‖y'‖ := by
        have h := mul_le_mul_of_nonneg_left hy hr'.le
        simpa [mul_comm] using h
      linarith
    have h3 : (‖y‖ * ‖y'‖) * ((‖y‖ + ‖y'‖) * ρ) ≤
        2 * (‖y‖ * ‖y'‖) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ‖y‖ * ‖y'‖)
      nlinarith
    have h4 : (‖y‖ + ‖y'‖) * ρ ^ 3 ≤
        (‖y‖ * ‖y'‖) * ((‖y‖ + ‖y'‖) * ρ) := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (‖y‖ + ‖y'‖) * ρ)
      nlinarith
    have h5 : (‖y‖ + ‖y'‖) * ρ ^ 3 ≤ 2 * (‖y‖ * ‖y'‖) ^ 2 := h4.trans h3
    nlinarith [h5]
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_right hk (norm_nonneg (y - y'))


/-
## Step 4 roadmap (remaining)

The following pieces are the exact remaining content for the transfer from the grid
representatives to arbitrary probes/intervals.  The deterministic geometric helpers
already present are `probeB_scale_four_le`, `probeD_scale_four_ge`,
`probeHits_subset_scale_four` and `probe_norm_coulombK_sub_le_of_ge`.

1. Perturbation geometry: prove that if the velocity errors differ by at most `σ` and
   `σ ≤ √R`, then `probeB (4R) v₁ U ≤ 3 * probeB R v₂ U` (or a directly usable
   `probeD` comparison).  This is a `min`/`max` Lipschitz estimate.
2. Grid rounding and restriction: for `0 ≤ s ≤ B.T`, choose `j` with
   `timeGridPoint N j ≤ s < timeGridPoint N (j+1)` (use `TimeGrid.exists_timeGridPoint_le`).
   For `j ≥ 1` use `TG.restrictPrefix (timeGridPoint N j)` and `ProbeNets.cover`; for
   `s < N⁻²⁰` (including `j = 0`) either construct a net at prefix `0` or extend the
   probe to the first grid point with perturbation bound `2 R (log N)^2` and use the
   extra scale `2R`.  The `s < N⁻²⁰` singular/field integrals are trivial because
   `probeD ≥ R`, so only the hit count is nontrivial.
3. Loss-tail estimates: on a single grid step, positions change by `O(N⁻²⁰)` and the
   corrected velocities by `O(N⁻¹⁹)`; together with the net `R/10`, `Cnet R (log N)^2`
   estimates this gives `d_j*/d_j = 1+o(1)` uniformly (compare at the last grid point).
4. Transfer `probeWindowBounds`:
   * hit count: map arbitrary `10 d`-hits to representative `10 d_{4R}`-hits at the same
     time (or at the last grid point in the tail) and use the `4R` interval bound;
   * singular integrals: split the representative integral on `{r* ≥ d*_R/2}` into
     `{r* ≥ d*_R}` (event) plus the annulus; bound the annulus using the hit count and
     the deterministic `probeSingleBounds` (`ν = 2, 3`);
   * signed field: discard the representative's enlarged hit list (controlled by the
     20d/4R count and `probeSingleBounds` at `ν = 2`), use
     `probe_norm_coulombK_sub_le_of_ge` and the representative's `ν = 3` bound, and
     the prior Lipschitz bound for `E` to compare `∫ E(t,X)` with `∫ E(t,X*)`.
5. Single bounds: for `s > 0` apply `probeSingleBounds_of_isProbeMember`; for `s = 0`
   the defining integrals are over a singleton/zero-measure set and vanish.
6. Final assembly: enlarge the constant to dominate `Cconc`, the deterministic
   single-bound constant, and the transfer constants; intersect the Step 3 event with
   the compact-support event; conclude `probeGood` for all listed scales, all
   `0 ≤ s ≤ B.T`, all probe members and all intervals.
-/


lemma probeWindowBounds_mono {B : VlasovBackground} {N : ℕ}
    {X X' : ℝ → R3} {Y U : Fin N → ℝ → R3} {R s C C' : ℝ}
    (hN : 0 ≤ (N : ℝ)) (hR : 0 ≤ R) (hL : 0 ≤ probeLog N) (hh : 0 ≤ probeH N)
    (hCC : C ≤ C') :
    probeWindowBounds B X X' Y U R s C → probeWindowBounds B X X' Y U R s C' := by
  intro h J' hJ
  obtain ⟨h1, h2, h3, h4⟩ := h J' hJ
  have hA1 : 0 ≤ (N : ℝ) * R ^ 2 * probeH N := by positivity
  have hA3 : 0 ≤ probeLog N * probeH N := mul_nonneg hL hh
  have hA4 : 0 ≤ R * probeLog N * probeH N := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1' : ((probeHits X X' Y U R J').card : ℝ) ≤
        C * ((N : ℝ) * R ^ 2 * probeH N) := by simpa [mul_assoc] using h1
    have hle := mul_le_mul_of_nonneg_right hCC hA1
    exact h1'.trans (by simpa [mul_assoc] using hle)
  · have h2' : (N : ℝ)⁻¹ * (∑ j : Fin N,
        probeSingularIntegral X X' (Y j) (U j) R J' 2) ≤ C * probeH N := h2
    have hle := mul_le_mul_of_nonneg_right hCC hh
    exact h2'.trans (by simpa [mul_assoc] using hle)
  · have h3' : (N : ℝ)⁻¹ * (∑ j : Fin N,
        probeSingularIntegral X X' (Y j) (U j) R J' 3) ≤ C * (probeLog N * probeH N) := by
        simpa [mul_assoc] using h3
    have hle := mul_le_mul_of_nonneg_right hCC hA3
    exact h3'.trans (by simpa [mul_assoc] using hle)
  · have h4' : ‖(N : ℝ)⁻¹ • (∑ j : Fin N,
        probeFieldIntegral X X' (Y j) (U j) R J') - ∫ t in J', B.E t (X t)‖ ≤
        C * (R * probeLog N * probeH N) := by simpa [mul_assoc] using h4
    have hle := mul_le_mul_of_nonneg_right hCC hA4
    exact h4'.trans (by simpa [mul_assoc] using hle)

lemma probeSingleBounds_mono {N : ℕ} {X X' : ℝ → R3}
    {Y U : Fin N → ℝ → R3} {R s C C' : ℝ}
    (hR : 0 ≤ R) (hL : 0 ≤ probeLog N) (hCC : C ≤ C') :
    probeSingleBounds X X' Y U R s C → probeSingleBounds X X' Y U R s C' := by
  intro h j
  obtain ⟨h1, h2⟩ := h j
  have hA1 : 0 ≤ probeLog N / R := div_nonneg hL hR
  have hA2 : 0 ≤ probeLog N / R ^ 2 := div_nonneg hL (sq_nonneg R)
  refine ⟨?_, ?_⟩
  · have hle : C * probeLog N / R ≤ C' * probeLog N / R := by
      have h := mul_le_mul_of_nonneg_right hCC hA1
      simpa [mul_div_assoc] using h
    exact h1.trans hle
  · have hle : C * probeLog N / R ^ 2 ≤ C' * probeLog N / R ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hCC hA2
      simpa [mul_div_assoc] using h
    exact h2.trans hle

lemma probeSingleBounds_zero {N : ℕ} {X X' : ℝ → R3}
    {Y U : Fin N → ℝ → R3} {R C : ℝ}
    (hC : 0 ≤ C) (hR : 0 < R) (hL : 0 ≤ probeLog N) :
    probeSingleBounds X X' Y U R 0 C := by
  intro j
  have hvol : volume (probeSingleDomain X X' (Y j) (U j) R 0) = 0 := by
    have hsub : probeSingleDomain X X' (Y j) (U j) R 0 ⊆ ({0} : Set ℝ) := by
      intro t ht
      have ht0 : t ∈ Icc (0 : ℝ) 0 := ht.1
      simp only [Set.mem_Icc] at ht0
      have : t = 0 := le_antisymm ht0.2 ht0.1
      simp [this]
    refine measure_mono_null hsub ?_
    simp
  have hz2 : probeRawIntegral X (Y j)
      (probeSingleDomain X X' (Y j) (U j) R 0) 2 = 0 := by
    unfold probeRawIntegral
    exact setIntegral_measure_zero _ hvol
  have hz3 : probeRawIntegral X (Y j)
      (probeSingleDomain X X' (Y j) (U j) R 0) 3 = 0 := by
    unfold probeRawIntegral
    exact setIntegral_measure_zero _ hvol
  refine ⟨?_, ?_⟩
  · rw [hz2]
    have hnn : 0 ≤ C * probeLog N / R := by
      exact div_nonneg (mul_nonneg hC hL) hR.le
    linarith
  · rw [hz3]
    have hnn : 0 ≤ C * probeLog N / R ^ 2 := by
      exact div_nonneg (mul_nonneg hC hL) (sq_nonneg R)
    linarith


/-- A single-particle background characteristic `TestGroup 1` on `[0, s₁]` started from `z₀`
with `‖z₀.1‖ + ‖z₀.2‖ ≤ B.C0` and zero perturbation `g = 0`.  Used for the tiny-prefix case
`s < N⁻²⁰` where `TG` itself is only defined up to `s`. -/
private noncomputable def singleParticleTestGroup (B : VlasovBackground) (N : ℕ) (hN3 : 3 ≤ N)
    (s₁ : ℝ) (hs₁0 : 0 ≤ s₁) (hs₁T : s₁ ≤ B.T) (z₀ : PhasePoint)
    (hz₀ : ‖z₀.1‖ + ‖z₀.2‖ ≤ B.C0) : TestGroup 1 where
  N := (N : ℝ)
  hN := by exact_mod_cast (by omega : 0 < N)
  L₀ := B.L0
  hL₀ := B.hL0
  t₀ := 0
  t₁ := s₁
  ht := hs₁0
  cls := fun _ => 0
  x := fun _ t => (B.Φ t z₀).1
  v := fun _ t => (B.Φ t z₀).2
  u := fun _ t => (B.Φ t z₀).2
  g := fun _ _ => 0
  F := fun _ t => B.E t (B.Φ t z₀).1
  B := fun _ _ => 0
  hsep := fun i j _ hne => absurd (Subsingleton.elim i j) hne
  hx_cont := fun _ => (B.hΦ_cont_pos z₀).mono (Icc_subset_Icc_right hs₁T)
  hv_cont := fun _ => (B.hΦ_cont_vel z₀).mono (Icc_subset_Icc_right hs₁T)
  hv_eq := fun _ _ _ => by simp
  hF_int := fun _ => by
    have hcont : ContinuousOn (fun t => B.E t (B.Φ t z₀).1) (Icc 0 s₁) :=
      B.hE_cont.comp (continuousOn_id.prodMk ((B.hΦ_cont_pos z₀).mono (Icc_subset_Icc_right hs₁T)))
        (fun t ht => ⟨⟨ht.1, ht.2.trans hs₁T⟩, trivial⟩)
    exact hcont.intervalIntegrable_of_Icc hs₁0
  hB_int := fun _ => intervalIntegrable_const
  hx_int := fun _ a ha b hb => by
    have haT : a ∈ Icc 0 B.T := ⟨ha.1, ha.2.trans hs₁T⟩
    have hbT : b ∈ Icc 0 B.T := ⟨hb.1, hb.2.trans hs₁T⟩
    have h1 := B.hΦ_ode_pos a haT z₀
    have h2 := B.hΦ_ode_pos b hbT z₀
    have hint_a : IntervalIntegrable (fun t => (B.Φ t z₀).2) volume 0 a :=
      ((B.hΦ_cont_vel z₀).mono (Icc_subset_Icc_right haT.2)).intervalIntegrable_of_Icc ha.1
    have hint_b : IntervalIntegrable (fun t => (B.Φ t z₀).2) volume 0 b :=
      ((B.hΦ_cont_vel z₀).mono (Icc_subset_Icc_right hbT.2)).intervalIntegrable_of_Icc hb.1
    have hsub := intervalIntegral.integral_add_adjacent_intervals hint_a
      (hint_a.symm.trans hint_b)
    -- Use `∫_a^b = ∫_0^b - ∫_0^a`:
    have hab_eq : ∫ u in a..b, (B.Φ u z₀).2 = (∫ u in (0 : ℝ)..b, (B.Φ u z₀).2) - ∫ u in (0 : ℝ)..a, (B.Φ u z₀).2 := by
      have h := intervalIntegral.integral_add_adjacent_intervals hint_a
        (by
          have hsub_uIcc : uIcc a b ⊆ Icc 0 B.T := Set.uIcc_subset_Icc haT hbT
          exact ((B.hΦ_cont_vel z₀).mono hsub_uIcc).intervalIntegrable)
      exact eq_sub_of_add_eq' h
    rw [hab_eq, ← h1, ← h2]
    abel
  hu_int := fun i a ha b hb => by
    have haT : a ∈ Icc 0 B.T := ⟨ha.1, ha.2.trans hs₁T⟩
    have hbT : b ∈ Icc 0 B.T := ⟨hb.1, hb.2.trans hs₁T⟩
    have h1 := B.hΦ_ode_vel a haT z₀
    have h2 := B.hΦ_ode_vel b hbT z₀
    have hcontE : ContinuousOn (fun t => B.E t (B.Φ t z₀).1) (Icc 0 B.T) :=
      B.hE_cont.comp (continuousOn_id.prodMk (B.hΦ_cont_pos z₀)) (fun t ht => ⟨ht, trivial⟩)
    have hint_a : IntervalIntegrable (fun t => B.E t (B.Φ t z₀).1) volume 0 a :=
      (hcontE.mono (Icc_subset_Icc_right haT.2)).intervalIntegrable_of_Icc ha.1
    have hint_ab : IntervalIntegrable (fun t => B.E t (B.Φ t z₀).1) volume a b := by
      have hsub_uIcc : uIcc a b ⊆ Icc 0 B.T := Set.uIcc_subset_Icc haT hbT
      exact (hcontE.mono hsub_uIcc).intervalIntegrable
    have hab_eq : ∫ u in a..b, B.E u (B.Φ u z₀).1 =
        (∫ u in (0 : ℝ)..b, B.E u (B.Φ u z₀).1) - ∫ u in (0 : ℝ)..a, B.E u (B.Φ u z₀).1 :=
      eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals hint_a hint_ab)
    have hpart : (Finset.univ.filter fun j : Fin 1 => (0 : ℕ) = 0 ∧ i ≠ j) = ∅ := by
      ext j; simp [Subsingleton.elim i j]
    rw [hpart]
    simp only [Finset.sum_empty, smul_zero, zero_add, add_zero]
    rw [hab_eq, ← h1, ← h2]
    abel
  hF_lip := fun _ _ t ht => by
    have htT : t ∈ Icc 0 B.T := ⟨ht.1, ht.2.trans hs₁T⟩
    exact B.hE_lip t htT _ _
  ht₀ := rfl
  s_le_one := hs₁T.trans B.hT_le_one
  hN3 := by exact_mod_cast hN3
  G := 1
  hG := zero_le_one
  C₀ := B.C0
  hC₀ := by linarith [B.hC0]
  Emax := B.Emax
  hEmax := B.hEmax
  hB_zero := fun _ _ => rfl
  hF_bound := fun _ t ht => B.hE_bound t ⟨ht.1, ht.2.trans hs₁T⟩ _
  hg_bound := fun _ _ _ => by simp only [norm_zero]; positivity
  hinit_xv := fun _ => by simpa [B.Phi_zero z₀] using hz₀
  hinit_sep := fun i j _ hne => absurd (Subsingleton.elim i j) hne

private lemma singleParticleTestGroup_isNetGroup (B : VlasovBackground) (N : ℕ) (hN3 : 3 ≤ N)
    (R s₁ : ℝ) (hR0 : 0 < R) (hs₁0 : 0 ≤ s₁) (hs₁T : s₁ ≤ B.T) (z₀ : PhasePoint)
    (hz₀ : ‖z₀.1‖ + ‖z₀.2‖ ≤ B.C0) :
    IsNetGroup B.E B.L0 B.C0 B.Emax (R * (Real.log (N : ℝ)) ^ 2) (N : ℝ) s₁
      (singleParticleTestGroup B N hN3 s₁ hs₁0 hs₁T z₀ hz₀).cls
      (singleParticleTestGroup B N hN3 s₁ hs₁0 hs₁T z₀ hz₀) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => ?_⟩
  simp only [singleParticleTestGroup, norm_zero]
  positivity

/-- Trivial length-based bounds on `probeSingularIntegral` (`ν = 2, 3`) and `probeFieldIntegral`
over any measurable subset `D ⊆ Icc a b` (`a ≤ b`). -/
private lemma probe_trivial_integral_bounds (B : VlasovBackground)
    {X X' Y U : ℝ → R3} {R a b : ℝ} (hR0 : 0 < R) (hab : a ≤ b)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b))
    (hY : ContinuousOn Y (Icc a b)) (hU : ContinuousOn U (Icc a b)) :
    probeSingularIntegral X X' Y U R (Icc a b) 2 ≤ (b - a) * (R ^ 2)⁻¹ ∧
    probeSingularIntegral X X' Y U R (Icc a b) 3 ≤ (b - a) * (R ^ 3)⁻¹ ∧
    ‖probeFieldIntegral X X' Y U R (Icc a b)‖ ≤ (b - a) * (R ^ 2)⁻¹ := by
  let D : Set ℝ := Icc a b ∩ {t | probeD R X' U t ≤ probeR X Y t}
  have hr_cont : ContinuousOn (probeR X Y) (Icc a b) := continuousOn_probeR hX hY
  have hd_cont : ContinuousOn (probeD R X' U) (Icc a b) := continuousOn_probeD hR0 hX' hU
  have hD_meas : MeasurableSet D := by
    have hr_ext := hr_cont.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
    have hd_ext := hd_cont.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
    have heq : D = Icc a b ∩ {t | (Icc a b).piecewise (probeD R X' U) (fun _ => 0) t ≤
        (Icc a b).piecewise (probeR X Y) (fun _ => 0) t} := by
      ext t; by_cases ht : t ∈ Icc a b <;> simp [D, ht]
    rw [heq]; exact measurableSet_Icc.inter (measurableSet_le hd_ext hr_ext)
  have hD_fin : volume D < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top
  have hD_vol : volume.real D ≤ b - a := by
    have h1 : volume D ≤ volume (Icc a b) := measure_mono Set.inter_subset_left
    have h2 : volume.real D ≤ volume.real (Icc a b) :=
      ENNReal.toReal_mono measure_Icc_lt_top.ne h1
    simpa [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] using h2
  have hd_geR : ∀ t, R ≤ probeD R X' U t := by
    intro t; unfold probeD probeB
    exact (le_div_iff₀ (lt_min one_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hR0) (le_max_left _ _)))).mpr
      (by nlinarith [min_le_left (1 : ℝ) (max (Real.sqrt R) ‖X' t - U t‖)])
  have hpow_le : ∀ (ν : ℕ), 1 ≤ ν → ∀ t ∈ D, (probeR X Y t ^ ν)⁻¹ ≤ (R ^ ν)⁻¹ := by
    intro ν hν t ht
    have hr_ge : R ≤ probeR X Y t := (hd_geR t).trans ht.2
    exact inv_anti₀ (pow_pos hR0 ν) (pow_le_pow_left₀ hR0.le hr_ge ν)
  have hsing_le : ∀ (ν : ℕ), 1 ≤ ν → probeSingularIntegral X X' Y U R (Icc a b) ν ≤ (b - a) * (R ^ ν)⁻¹ := by
    intro ν hν
    unfold probeSingularIntegral probeRawIntegral
    have hcont : ContinuousOn (fun t => (probeR X Y t ^ ν)⁻¹) D :=
      ((hr_cont.mono Set.inter_subset_left).pow ν).inv₀ fun t ht =>
        pow_ne_zero ν (ne_of_gt (lt_of_lt_of_le hR0 ((hd_geR t).trans ht.2)))
    have hint : IntegrableOn (fun t => (probeR X Y t ^ ν)⁻¹) D volume := by
      refine IntegrableOn.of_bound hD_fin (hcont.aestronglyMeasurable hD_meas) ((R ^ ν)⁻¹) ?_
      filter_upwards [ae_restrict_mem hD_meas] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) ν))]
      exact hpow_le ν hν t ht
    have h1 := setIntegral_mono_on hint (integrableOn_const (hs := hD_fin.ne)) hD_meas (hpow_le ν hν)
    rw [setIntegral_const, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hD_vol (by positivity))
  refine ⟨hsing_le 2 (by norm_num), hsing_le 3 (by norm_num), ?_⟩
  have hnorm_K : ∀ y : R3, ‖coulombK y‖ = (‖y‖ ^ 2)⁻¹ := by
    intro y
    by_cases hy : y = 0
    · subst hy; simp [coulombK]
    · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      unfold coulombK
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hpos 3))]
      field_simp [ne_of_gt hpos]
  calc ‖probeFieldIntegral X X' Y U R (Icc a b)‖
      ≤ ∫ t in D, ‖coulombK (X t - Y t)‖ ∂volume := norm_integral_le_integral_norm _
    _ = probeSingularIntegral X X' Y U R (Icc a b) 2 :=
        integral_congr_ae (Filter.Eventually.of_forall fun t => by
          dsimp only; rw [hnorm_K (X t - Y t)]; rfl)
    _ ≤ (b - a) * (R ^ 2)⁻¹ := hsing_le 2 (by norm_num)

/-- Characteristic position and velocity change over any subinterval `[t₁, t₂] ⊆ [0, B.T]`,
assuming `‖z₀.1‖ + ‖z₀.2‖ ≤ B.C0`. -/
private lemma characteristic_lip_on_Icc (B : VlasovBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (ω : Ω) (l : Fin N)
    (hsupp : ‖(S.Z l ω).1‖ + ‖(S.Z l ω).2‖ ≤ B.C0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) B.T) (ht₂ : t₂ ∈ Icc (0 : ℝ) B.T) (hle : t₁ ≤ t₂) :
    ‖S.Y l t₂ ω - S.Y l t₁ ω‖ ≤ (B.C0 + B.Emax) * (t₂ - t₁) ∧
    ‖S.U l t₂ ω - S.U l t₁ ω‖ ≤ B.Emax * (t₂ - t₁) := by
  have hcontE : ContinuousOn (fun u => B.E u (S.Y l u ω)) (Icc 0 B.T) :=
    B.hE_cont.comp (continuousOn_id.prodMk (S.continuousOn_Y l ω)) (fun u hu => ⟨hu, trivial⟩)
  have hU_diff : S.U l t₂ ω - S.U l t₁ ω = ∫ u in t₁..t₂, B.E u (S.Y l u ω) := by
    have h1 := S.U_sub l ω ht₁
    have h2 := S.U_sub l ω ht₂
    have ha : IntervalIntegrable (fun u => B.E u (S.Y l u ω)) volume 0 t₁ :=
      (hcontE.mono (Icc_subset_Icc_right ht₁.2)).intervalIntegrable_of_Icc ht₁.1
    have hab : IntervalIntegrable (fun u => B.E u (S.Y l u ω)) volume t₁ t₂ :=
      (hcontE.mono (Icc_subset_Icc ht₁.1 ht₂.2)).intervalIntegrable_of_Icc hle
    have h3 := eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals ha hab)
    rw [h3, ← h1, ← h2]; abel
  have hU_bound : ‖S.U l t₂ ω - S.U l t₁ ω‖ ≤ B.Emax * (t₂ - t₁) := by
    rw [hU_diff]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂) (C := B.Emax)
      (f := fun u => B.E u (S.Y l u ω)) fun u hu => by
        rw [uIoc_of_le hle] at hu
        exact B.hE_bound u ⟨ht₁.1.trans hu.1.le, hu.2.trans ht₂.2⟩ _
    simpa [abs_of_nonneg (sub_nonneg.mpr hle), mul_comm] using h
  have hU_abs : ∀ u ∈ Icc (0 : ℝ) B.T, ‖S.U l u ω‖ ≤ B.C0 + B.Emax := by
    intro u hu
    have hsub := S.U_sub l ω hu
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u) (C := B.Emax)
      (f := fun s => B.E s (S.Y l s ω)) fun s hs => by
        rw [uIoc_of_le hu.1] at hs
        exact B.hE_bound s ⟨hs.1.le, hs.2.trans hu.2⟩ _
    have hU0 : ‖(S.Z l ω).2‖ ≤ B.C0 := by linarith [norm_nonneg (S.Z l ω).1]
    have hlen : |u - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hu.1]; exact hu.2.trans B.hT_le_one
    have h1 : ‖S.U l u ω - (S.Z l ω).2‖ ≤ B.Emax := by
      rw [hsub]
      calc ‖∫ s in (0 : ℝ)..u, B.E s (S.Y l s ω)‖ ≤ B.Emax * |u - 0| := hint
        _ ≤ B.Emax * 1 := mul_le_mul_of_nonneg_left hlen B.hEmax
        _ = B.Emax := mul_one _
    calc ‖S.U l u ω‖ = ‖(S.U l u ω - (S.Z l ω).2) + (S.Z l ω).2‖ := by abel_nf
      _ ≤ ‖S.U l u ω - (S.Z l ω).2‖ + ‖(S.Z l ω).2‖ := norm_add_le _ _
      _ ≤ B.C0 + B.Emax := by linarith
  have hY_diff : S.Y l t₂ ω - S.Y l t₁ ω = ∫ u in t₁..t₂, S.U l u ω := by
    have h1 := S.Y_sub l ω ht₁
    have h2 := S.Y_sub l ω ht₂
    have ha : IntervalIntegrable (fun u => S.U l u ω) volume 0 t₁ :=
      ((S.continuousOn_U l ω).mono (Icc_subset_Icc_right ht₁.2)).intervalIntegrable_of_Icc ht₁.1
    have hab : IntervalIntegrable (fun u => S.U l u ω) volume t₁ t₂ :=
      ((S.continuousOn_U l ω).mono (Icc_subset_Icc ht₁.1 ht₂.2)).intervalIntegrable_of_Icc hle
    have h3 := eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals ha hab)
    rw [h3, ← h1, ← h2]; abel
  have hY_bound : ‖S.Y l t₂ ω - S.Y l t₁ ω‖ ≤ (B.C0 + B.Emax) * (t₂ - t₁) := by
    rw [hY_diff]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂)
      (C := B.C0 + B.Emax) (f := fun u => S.U l u ω) fun u hu => by
        rw [uIoc_of_le hle] at hu
        exact hU_abs u ⟨ht₁.1.trans hu.1.le, hu.2.trans ht₂.2⟩
    simpa [abs_of_nonneg (sub_nonneg.mpr hle), mul_comm] using h
  exact ⟨hY_bound, hU_bound⟩

/-- The Step 4 window transfer with an explicit enlarged constant `Cwin` (depending only on
`B, k_star, Cnet, Cconc`).  On a Step 3 net event and the compact-support event, every probe
member satisfies `probeWindowBounds` with constant `Cwin` for all listed scales and prefixes. -/
def ProbeWindowTransferAt (B : VlasovBackground) (k_star : ℕ) (γ : ℝ)
    (N : ℕ) (Cnet Ccard Cconc Cwin : ℝ) : Prop :=
  3 ≤ N →
  ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω)
    (m : ℕ), m ≤ N → ∀ (R : Fin m → ℝ),
    (∀ r : Fin m, (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) ≤ R r ∧
      R r ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ)) →
    ∀ (PN : ProbeNets B N k_star m R Cnet Ccard) (ω : Ω),
      ProbeNetsGood B PN S Cconc ω →
      (∀ j : Fin N, ‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0) →
      ∀ (r : Fin m) (s : ℝ), 0 ≤ s → s ≤ B.T →
      ∀ {k : ℕ} (TG : TestGroup k) (i : Fin k),
        IsProbeMember B N k_star (R r) s TG i →
        probeWindowBounds B (TG.x i) (TG.v i)
          (fun j t => S.Y j t ω) (fun j t => S.U j t ω) (R r) s Cwin

set_option maxHeartbeats 4000000 in
/-- **Step 4 window transfer theorem**: for all sufficiently large `N`, `ProbeWindowTransferAt`
holds with an explicit constant `Cwin` depending only on `B, k_star, Cconc`. -/
theorem probe_window_transfer
    (B : VlasovBackground) (k_star : ℕ) (γ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 20)
    (Cnet Ccard Cconc : ℝ)
    (hCnet : 0 < Cnet) (hCcard : 0 < Ccard) (hCconc : 0 < Cconc) :
    ∃ Cwin : ℝ, 0 < Cwin ∧ ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N →
      ProbeWindowTransferAt.{u} B k_star γ N Cnet Ccard Cconc Cwin := by
  obtain ⟨Cs, hCs_pos, hCs⟩ := probeSingleBounds_of_isProbeMember B k_star
  let Cgm : ℝ := TestGroup.gmConst k_star 1 B.C0 B.Emax
  have hCgm_pos : 0 < Cgm := by
    unfold Cgm TestGroup.gmConst
    have h1 : 0 ≤ (k_star : ℝ) := by positivity
    have hC0 : 0 < B.C0 := by linarith [B.hC0]
    have hE : 0 ≤ B.Emax := B.hEmax
    positivity
  let CgmV : ℝ := (k_star : ℝ) * Cgm ^ 2
  have hCgmV_nn : 0 ≤ CgmV := by positivity
  let Cwin : ℝ := max (32 * Cconc) (max (16 * Cconc * Cs + 8 * Cconc + 2)
    (32 * Cconc * Cs + 5 * Cconc + B.L0 + 3))
  have hCwin_pos : 0 < Cwin := lt_of_lt_of_le (by positivity : 0 < 32 * Cconc) (le_max_left _ _)
  -- Asymptotic threshold `N1` ensuring all small-step and scale comparisons hold for `N ≥ N1`.
  -- Key inequalities for `N ≥ N1` and `N^(-1/2+γ) ≤ R ≤ N^(-1/2+2γ)`:
  --   (1) `N ≥ 256`, `1 ≤ probeLog N`
  --   (2) `timeGridPoint N 1 = N⁻²⁰ ≤ B.T` and `2 * N⁻²⁰ ≤ probeH N`
  --   (3) `4 * R ≤ 1` and `(Cnet + 3) * R * L² ≤ √R / 4` and `R * L ≤ 1`
  --   (4) `(Cgm + B.C0 + B.Emax + 1) * N⁻²⁰ ≤ R / 4`
  --   (5) `(Cgm * N + B.Emax) * N⁻²⁰ ≤ √R / 4`
  --   (6) `2 * N⁻²⁰ * (R⁻³ + R⁻² + B.Emax) ≤ R * probeH N` (covers all tiny-sliver integrals!)
  -- All of (1)-(6) follow from `log N` growing slower than any positive power of `N`
  -- (`isLittleO_log_rpow_atTop`).
  have hN1_ex : ∃ N1 : ℕ, 256 ≤ N1 ∧ ∀ N : ℕ, N1 ≤ N →
      let Nr : ℝ := (N : ℝ)
      let L : ℝ := probeLog N
      let h : ℝ := probeH N
      1 ≤ L ∧
      timeGridPoint N 1 ≤ B.T ∧
      2 * timeGridStep N ≤ h ∧
      ∀ R : ℝ, Nr ^ (-(1 / 2 : ℝ) + γ) ≤ R → R ≤ Nr ^ (-(1 / 2 : ℝ) + 2 * γ) →
        4 * R ≤ 1 ∧
        (Cnet + 3) * R * L ^ 2 ≤ Real.sqrt R / 4 ∧
        R * L ≤ 1 ∧
        (Cgm + B.C0 + B.Emax + 1) * timeGridStep N ≤ R / 4 ∧
        (CgmV * Nr + B.Emax) * timeGridStep N ≤ Real.sqrt R / 4 ∧
        2 * timeGridStep N * ((R ^ 3)⁻¹ + (R ^ 2)⁻¹ + B.Emax) ≤ R * h := by
    -- Show each condition holds eventually as `N → ∞`, then intersect.
    have hev_L : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) ≤ probeLog N := by
      filter_upwards [Filter.eventually_ge_atTop 256] with N hN
      have hExp : Real.exp 1 < (N : ℝ) := by
        have := Real.exp_one_lt_d9
        have hN' : (256 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      exact le_of_lt ((Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < N)).mpr hExp)
    have hev_stepT : ∀ᶠ N : ℕ in Filter.atTop, timeGridPoint N 1 ≤ B.T := by
      have ht : Filter.Tendsto (fun N : ℕ => ((N : ℝ) ^ (-(20 : ℝ)))) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 20)).comp tendsto_natCast_atTop_atTop
      filter_upwards [ht.eventually (gt_mem_nhds B.hT)] with N hN
      have h1 : timeGridPoint N 1 = (N : ℝ) ^ (-(20 : ℝ)) := by
        unfold timeGridPoint timeGridStep; simp
      rw [h1]; exact hN.le
    have hev_log_pow : ∀ (p : ℝ), 0 < p → ∀ (K : ℝ),
        ∀ᶠ N : ℕ in Filter.atTop, K * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ p := by
      intro p hp K
      have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (p / 2)) Filter.atTop (nhds 0) := by
        simpa [Real.rpow_pos_of_pos] using (isLittleO_log_rpow_atTop (by positivity : 0 < p / 2)).tendsto_div_nhds_zero
      have h2 := h1.comp tendsto_natCast_atTop_atTop
      have hKpos : 0 < max K 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      have hε : 0 < (Real.sqrt (max K 1))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hKpos)
      filter_upwards [h2.eventually (gt_mem_nhds hε), Filter.eventually_ge_atTop 3] with N hN hN3
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      have hle : Real.log (N : ℝ) ≤ (Real.sqrt (max K 1))⁻¹ * (N : ℝ) ^ (p / 2) :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hNpos _)).mp hN.le
      have hsq := pow_le_pow_left₀ hlog_nn hle 2
      rw [mul_pow, inv_pow, Real.sq_sqrt hKpos.le,
        ← Real.rpow_natCast ((N : ℝ) ^ (p / 2)) 2, ← Real.rpow_mul hNpos.le] at hsq
      have hpow : (p / 2) * (2 : ℕ) = p := by push_cast; ring
      rw [hpow] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq hKpos.le
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hKpos), one_mul] at hmul
      exact (mul_le_mul_of_nonneg_right (le_max_left K 1) (sq_nonneg _)).trans hmul
    have hev_2step : ∀ᶠ N : ℕ in Filter.atTop, 2 * timeGridStep N ≤ probeH N := by
      filter_upwards [hev_log_pow 18 (by norm_num) 2, hev_L, Filter.eventually_ge_atTop 256] with N hN hLge1 hN256
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      have hLpos : 0 < probeLog N := lt_of_lt_of_le one_pos hLge1
      have hLpow : (probeLog N) ^ (4 / 5 : ℝ) ≤ (probeLog N) ^ 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le hLge1 (by norm_num : (4 / 5 : ℝ) ≤ 2)
        simpa [Real.rpow_two] using h
      have h2L : 2 * (probeLog N) ^ (4 / 5 : ℝ) ≤ (N : ℝ) ^ 20 := by
        have h1 : (N : ℝ) ^ (18 : ℝ) ≤ (N : ℝ) ^ (20 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        calc 2 * (probeLog N) ^ (4 / 5 : ℝ) ≤ 2 * (probeLog N) ^ 2 :=
              mul_le_mul_of_nonneg_left hLpow (by norm_num)
          _ ≤ (N : ℝ) ^ (18 : ℝ) := hN
          _ ≤ (N : ℝ) ^ (20 : ℝ) := h1
          _ = (N : ℝ) ^ 20 := by norm_cast
      unfold timeGridStep probeH
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hNpos 20)]
      calc (2 : ℝ) = (2 * (probeLog N) ^ (4 / 5 : ℝ)) * ((probeLog N) ^ (4 / 5 : ℝ))⁻¹ := by
            field_simp [ne_of_gt (Real.rpow_pos_of_pos hLpos _)]
        _ ≤ (N : ℝ) ^ 20 * ((probeLog N) ^ (4 / 5 : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right h2L (by positivity)
        _ = ((probeLog N) ^ (4 / 5 : ℝ))⁻¹ * (N : ℝ) ^ 20 := mul_comm _ _
    have hev_4R : ∀ᶠ N : ℕ in Filter.atTop, 4 * (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) ≤ 1 := by
      have hp : 0 < (1 / 2 : ℝ) - 2 * γ := by linarith
      have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ)) Filter.atTop (nhds 0) := by
        have hfun : (fun N : ℕ => (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ)) =
            (fun x : ℝ => x ^ (-((1 / 2 : ℝ) - 2 * γ))) ∘ (Nat.cast : ℕ → ℝ) := by
          funext N; simp only [Function.comp_apply]; congr 1; ring
        rw [hfun]
        exact (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop
      filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with N hN
      linarith
    have hev_vel : ∀ᶠ N : ℕ in Filter.atTop,
        4 * (Cnet + 3) * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ ((1 / 4 : ℝ) - γ) :=
      hev_log_pow ((1 / 4 : ℝ) - γ) (by linarith) (4 * (Cnet + 3))
    have hev_RL : ∀ᶠ N : ℕ in Filter.atTop,
        1 * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * γ) :=
      hev_log_pow ((1 / 2 : ℝ) - 2 * γ) (by linarith) 1
    have hev_eta : ∀ᶠ N : ℕ in Filter.atTop,
        4 * (Cgm + B.C0 + B.Emax + 1) ≤ (N : ℝ) ^ (19 : ℝ) := by
      have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (19 : ℝ)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 19)).comp tendsto_natCast_atTop_atTop
      exact ht.eventually (Filter.eventually_ge_atTop _)
    have hev_vtail : ∀ᶠ N : ℕ in Filter.atTop,
        4 * (CgmV + B.Emax) ≤ (N : ℝ) ^ (18 : ℝ) := by
      have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (18 : ℝ)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 18)).comp tendsto_natCast_atTop_atTop
      exact ht.eventually (Filter.eventually_ge_atTop _)
    have hev_sliver : ∀ᶠ N : ℕ in Filter.atTop,
        2 * (2 + B.Emax) * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ (17 : ℝ) :=
      hev_log_pow 17 (by norm_num) (2 * (2 + B.Emax))
    have hall := (((((((hev_L.and hev_stepT).and hev_2step).and hev_4R).and hev_vel).and hev_RL).and
      ((hev_eta.and hev_vtail).and hev_sliver)).and (Filter.eventually_ge_atTop 256))
    rcases Filter.eventually_atTop.mp hall with ⟨N1, hN1⟩
    refine ⟨max N1 256, le_max_right _ _, fun N hN => ?_⟩
    have hN' : N1 ≤ N := (le_max_left _ _).trans hN
    obtain ⟨⟨⟨⟨⟨⟨⟨hL, hstepT⟩, h2step⟩, h4R⟩, hvel⟩, hRL⟩, ⟨⟨heta, hvtail⟩, hsliver⟩⟩, hN256⟩ := hN1 N hN'
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hLpos : 0 < probeLog N := lt_of_lt_of_le one_pos hL
    refine ⟨hL, hstepT, h2step, fun R hRlo hRhi => ?_⟩
    have hRpos : 0 < R := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hRlo
    have h4R_le : 4 * R ≤ 1 := by linarith
    have hRle1 : R ≤ 1 := by linarith
    refine ⟨h4R_le, ?_, ?_, ?_, ?_, ?_⟩
    · -- `(Cnet + 3) * R * L² ≤ √R / 4`
      have hsqrt_le : Real.sqrt R ≤ (N : ℝ) ^ (-(1 / 4 : ℝ) + γ) := by
        calc Real.sqrt R ≤ Real.sqrt ((N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ)) := Real.sqrt_le_sqrt hRhi
          _ = ((N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
          _ = (N : ℝ) ^ ((-(1 / 2 : ℝ) + 2 * γ) * (1 / 2 : ℝ)) := (Real.rpow_mul hNpos.le _ _).symm
          _ = (N : ℝ) ^ (-(1 / 4 : ℝ) + γ) := by congr 1; ring
      have h1 : 4 * (Cnet + 3) * Real.sqrt R * (Real.log (N : ℝ)) ^ 2 ≤ 1 := by
        calc 4 * (Cnet + 3) * Real.sqrt R * (Real.log (N : ℝ)) ^ 2
            = (4 * (Cnet + 3) * (Real.log (N : ℝ)) ^ 2) * Real.sqrt R := by ring
          _ ≤ (N : ℝ) ^ ((1 / 4 : ℝ) - γ) * (N : ℝ) ^ (-(1 / 4 : ℝ) + γ) :=
              mul_le_mul hvel hsqrt_le (Real.sqrt_nonneg _) (by positivity)
          _ = (N : ℝ) ^ (((1 / 4 : ℝ) - γ) + (-(1 / 4 : ℝ) + γ)) := (Real.rpow_add hNpos _ _).symm
          _ = 1 := by norm_num
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg R)
      have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hRpos.le
      have h3 : 4 * (Cnet + 3) * R * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt R := by
        calc 4 * (Cnet + 3) * R * (Real.log (N : ℝ)) ^ 2
            = 4 * (Cnet + 3) * (Real.sqrt R * Real.sqrt R) * (Real.log (N : ℝ)) ^ 2 := by rw [hsq]
          _ = 4 * (Cnet + 3) * Real.sqrt R * (Real.log (N : ℝ)) ^ 2 * Real.sqrt R := by ring
          _ ≤ 1 * Real.sqrt R := h2
          _ = Real.sqrt R := one_mul _
      unfold probeLog
      linarith
    · -- `R * L ≤ 1`
      have hLleL2 : probeLog N ≤ (Real.log (N : ℝ)) ^ 2 := by
        have hL' : 1 ≤ Real.log (N : ℝ) := hL
        unfold probeLog; nlinarith
      calc R * probeLog N ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) * (Real.log (N : ℝ)) ^ 2 :=
            mul_le_mul hRhi hLleL2 hLpos.le (by positivity)
        _ ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * γ) := by
            refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (N : ℝ) ^ ((-(1 / 2 : ℝ) + 2 * γ) + ((1 / 2 : ℝ) - 2 * γ)) := (Real.rpow_add hNpos _ _).symm
        _ = 1 := by norm_num
    · -- `(Cgm + B.C0 + B.Emax + 1) * N⁻²⁰ ≤ R / 4`
      have hstep_rpow : timeGridStep N = (N : ℝ) ^ (-(20 : ℝ)) := by
        unfold timeGridStep; rw [Real.rpow_neg hNpos.le, ← Real.rpow_natCast]; norm_num
      have hstep_le : timeGridStep N * (N : ℝ) ^ (19 : ℝ) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) := by
        rw [hstep_rpow, ← Real.rpow_add hNpos]
        exact Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
      have h1 : 4 * (Cgm + B.C0 + B.Emax + 1) * timeGridStep N ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) := by
        calc 4 * (Cgm + B.C0 + B.Emax + 1) * timeGridStep N
            ≤ (N : ℝ) ^ (19 : ℝ) * timeGridStep N :=
              mul_le_mul_of_nonneg_right heta (by unfold timeGridStep; positivity)
          _ = timeGridStep N * (N : ℝ) ^ (19 : ℝ) := mul_comm _ _
          _ ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) := hstep_le
      linarith
    · -- `(Cgm * N + B.Emax) * N⁻²⁰ ≤ √R / 4`
      have hstep_rpow : timeGridStep N = (N : ℝ) ^ (-(20 : ℝ)) := by
        unfold timeGridStep; rw [Real.rpow_neg hNpos.le, ← Real.rpow_natCast]; norm_num
      have hsqrt_ge : (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ Real.sqrt R := by
        have hlo : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R :=
          (Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)).trans hRlo
        calc (N : ℝ) ^ (-(1 / 4 : ℝ))
            = ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul hNpos.le]; congr 1; ring
          _ = Real.sqrt ((N : ℝ) ^ (-(1 / 2 : ℝ))) := (Real.sqrt_eq_rpow _).symm
          _ ≤ Real.sqrt R := Real.sqrt_le_sqrt hlo
      have h1 : 4 * (CgmV * (N : ℝ) + B.Emax) * timeGridStep N ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
        have hle1 : CgmV * (N : ℝ) + B.Emax ≤ (CgmV + B.Emax) * (N : ℝ) := by
          nlinarith [B.hEmax]
        have h2 : 4 * (CgmV * (N : ℝ) + B.Emax) * timeGridStep N ≤
            (N : ℝ) ^ (18 : ℝ) * (N : ℝ) * timeGridStep N := by
          have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
          have : 4 * (CgmV * (N : ℝ) + B.Emax) ≤ (N : ℝ) ^ (18 : ℝ) * (N : ℝ) := by
            calc 4 * (CgmV * (N : ℝ) + B.Emax) ≤ (4 * (CgmV + B.Emax)) * (N : ℝ) := by linarith
              _ ≤ (N : ℝ) ^ (18 : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right hvtail hNpos.le
          exact mul_le_mul_of_nonneg_right this hstep_nn
        have h3 : (N : ℝ) ^ (18 : ℝ) * (N : ℝ) * timeGridStep N ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [hstep_rpow, show (N : ℝ) ^ (18 : ℝ) * (N : ℝ) = (N : ℝ) ^ (19 : ℝ) by
            rw [← Real.rpow_add_one (ne_of_gt hNpos)]; norm_num]
          rw [← Real.rpow_add hNpos]
          exact Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
        exact h2.trans h3
      linarith
    · -- `2 * N⁻²⁰ * (R⁻³ + R⁻² + B.Emax) ≤ R * probeH N`
      have hE_nn : 0 ≤ B.Emax := B.hEmax
      have hstep_rpow : timeGridStep N = (N : ℝ) ^ (-(20 : ℝ)) := by
        unfold timeGridStep; rw [Real.rpow_neg hNpos.le, ← Real.rpow_natCast]; norm_num
      have hRlo_half : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R :=
        (Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)).trans hRlo
      have hRinv : R⁻¹ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        have h := inv_anti₀ (Real.rpow_pos_of_pos hNpos _) hRlo_half
        rwa [← Real.rpow_neg hNpos.le, neg_neg] at h
      have hRinv4 : (R ^ 4)⁻¹ ≤ (N : ℝ) ^ (2 : ℝ) := by
        rw [← inv_pow]
        calc (R⁻¹) ^ 4 ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hRinv 4
          _ = (N : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
      have hsum_le : (R ^ 3)⁻¹ + (R ^ 2)⁻¹ + B.Emax ≤ (2 + B.Emax) * (R ^ 3)⁻¹ := by
        have h1 : (1 : ℝ) ≤ (R ^ 3)⁻¹ := by
          rw [one_le_inv₀ (pow_pos hRpos 3)]; exact pow_le_one₀ hRpos.le hRle1
        have h2 : (R ^ 2)⁻¹ ≤ (R ^ 3)⁻¹ :=
          inv_anti₀ (pow_pos hRpos 3) (by rw [pow_succ]; nlinarith [sq_nonneg R])
        nlinarith [B.hEmax]
      have hdiv_le : 2 * timeGridStep N * ((R ^ 3)⁻¹ + (R ^ 2)⁻¹ + B.Emax) / R ≤
          2 * (2 + B.Emax) * timeGridStep N * (N : ℝ) ^ (2 : ℝ) := by
        have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
        have h1 : 2 * timeGridStep N * ((R ^ 3)⁻¹ + (R ^ 2)⁻¹ + B.Emax) / R ≤
            2 * timeGridStep N * ((2 + B.Emax) * (R ^ 3)⁻¹) / R := by
          gcongr
        have h2 : 2 * timeGridStep N * ((2 + B.Emax) * (R ^ 3)⁻¹) / R =
            2 * (2 + B.Emax) * timeGridStep N * (R ^ 4)⁻¹ := by
          field_simp [ne_of_gt hRpos]
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hRinv4 (by positivity))
      have hLpow : (probeLog N) ^ (4 / 5 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (4 / 5 : ℝ) ≤ 2)
        simpa [Real.rpow_two, probeLog] using h
      have hbound_h : 2 * (2 + B.Emax) * timeGridStep N * (N : ℝ) ^ (2 : ℝ) ≤ probeH N := by
        rw [hstep_rpow]
        unfold probeH
        rw [Real.rpow_neg hLpos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
        have hpow18 : (N : ℝ) ^ (-(20 : ℝ)) * (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ (-(18 : ℝ)) := by
          rw [← Real.rpow_add hNpos]; norm_num
        calc 2 * (2 + B.Emax) * (N : ℝ) ^ (-(20 : ℝ)) * (N : ℝ) ^ (2 : ℝ) * (probeLog N) ^ (4 / 5 : ℝ)
            = (2 * (2 + B.Emax) * (probeLog N) ^ (4 / 5 : ℝ)) * ((N : ℝ) ^ (-(20 : ℝ)) * (N : ℝ) ^ (2 : ℝ)) := by ring
          _ ≤ (2 * (2 + B.Emax) * (Real.log (N : ℝ)) ^ 2) * (N : ℝ) ^ (-(18 : ℝ)) := by
              rw [hpow18]; exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hLpow (by positivity)) (by positivity)
          _ ≤ (N : ℝ) ^ (17 : ℝ) * (N : ℝ) ^ (-(18 : ℝ)) :=
              mul_le_mul_of_nonneg_right hsliver (by positivity)
          _ = (N : ℝ) ^ (-(1 : ℝ)) := by rw [← Real.rpow_add hNpos]; norm_num
          _ ≤ (N : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
          _ = 1 := Real.rpow_zero _
      exact (div_le_iff₀ hRpos).mp (hdiv_le.trans hbound_h) |>.trans_eq (mul_comm _ _)
  rcases hN1_ex with ⟨N1, hN1_256, hN1⟩
  refine ⟨Cwin, hCwin_pos, N1, fun N hN hN3 Ω _ S m hm R hR PN ω hgood hsupp r s hs0 hsT k TG i hIs => ?_⟩
  obtain ⟨hL1, hstepT, h2step, hscale⟩ := hN1 N hN
  obtain ⟨h4R, hvel_R, hRL1, heta_R, hvtail_R, hsliver_R⟩ := hscale (R r) (hR r).1 (hR r).2
  have hN256 : 256 ≤ N := hN1_256.trans hN
  have hN1_le : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hRpos : 0 < R r := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) (hR r).1
  have hRle1 : R r ≤ 1 := by linarith
  have hRlo_half : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R r :=
    (Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)).trans (hR r).1
  have hLpos : 0 < probeLog N := lt_of_lt_of_le one_pos hL1
  have hhpos : 0 < probeH N := probeH_pos (by omega : 1 < N)
  have hEmax_nn : 0 ≤ B.Emax := B.hEmax
  have hC0_pos : 0 < B.C0 := by linarith [B.hC0]
  have hIs0 : IsProbeMember B N k_star (R r) s TG i := hIs
  rcases hIs with ⟨hk, hnet⟩
  simp only [IsNetGroup] at hnet
  rcases hnet with ⟨hTN, hTt, hTL0, hTC0, hTEmax, hTG1, hTcls, hTF, hTg⟩
  have hgm := TG.apriori_bounds hk
  have hCgm_eq : TestGroup.gmConst k_star TG.G TG.C₀ TG.Emax = Cgm := by
    simp [Cgm, hTG1, hTC0, hTEmax]
  rw [hCgm_eq] at hgm
  -- Uniform position/velocity Lipschitz bounds for `TG.x i` and `TG.v i` on `[0, s]`.
  have hX_lip : ∀ t₁ t₂ : ℝ, t₁ ∈ TG.J → t₂ ∈ TG.J → t₁ ≤ t₂ →
      ‖TG.x i t₂ - TG.x i t₁‖ ≤ Cgm * (t₂ - t₁) := by
    intro t₁ t₂ ht₁ ht₂ hle
    rw [TG.hx_int i t₁ ht₁ t₂ ht₂]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂) (C := Cgm)
      (f := TG.v i) fun u hu => by
        rw [uIoc_of_le hle] at hu
        exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hgm.1 i u ⟨ht₁.1.trans hu.1.le, hu.2.trans ht₂.2⟩)
    simpa [abs_of_nonneg (sub_nonneg.mpr hle), mul_comm] using h
  have hV_lip : ∀ t₁ t₂ : ℝ, t₁ ∈ TG.J → t₂ ∈ TG.J → t₁ ≤ t₂ →
      ‖TG.v i t₂ - TG.v i t₁‖ ≤ (CgmV * (N : ℝ) + B.Emax) * (t₂ - t₁) + 2 * (R r * (Real.log (N : ℝ)) ^ 2) := by
    intro t₁ t₂ ht₁ ht₂ hle
    have h := TG.probe_norm_v_sub_le_of_g_bound hk i ht₁ ht₂ hle
      (by positivity : 0 ≤ R r * (Real.log (N : ℝ)) ^ 2) (fun t ht => hTg i t ht)
    simpa [hTN, hTG1, hTC0, hTEmax, CgmV, Cgm] using h
  -- Now prove `probeWindowBounds` for an arbitrary closed interval `J' = Icc a b ⊆ [0, s]` of length ≤ `probeH N`.
  intro J' ⟨a, b, ha0, hab, hbs, hlen, hJ'eq⟩
  subst hJ'eq
  have hX_cont : ContinuousOn (TG.x i) (Icc a b) := by
    have h : ContinuousOn (TG.x i) (Icc 0 s) := by simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hx_cont i
    exact h.mono (Icc_subset_Icc ha0 hbs)
  have hX'_cont : ContinuousOn (TG.v i) (Icc a b) := by
    have h : ContinuousOn (TG.v i) (Icc 0 s) := by simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hv_cont i
    exact h.mono (Icc_subset_Icc ha0 hbs)
  have hsubT : Icc a b ⊆ Icc 0 B.T := Icc_subset_Icc ha0 (hbs.trans hsT)
  -- Helper: tiny-interval bound for any `[u, v] ⊆ [a, b]` with `v - u ≤ 2 * timeGridStep N`.
  have htiny_bounds : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → v - u ≤ 2 * timeGridStep N →
      (N : ℝ)⁻¹ * (∑ l : Fin N, probeSingularIntegral (TG.x i) (TG.v i)
          (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v) 2) ≤ probeH N ∧
      (N : ℝ)⁻¹ * (∑ l : Fin N, probeSingularIntegral (TG.x i) (TG.v i)
          (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v) 3) ≤ probeLog N * probeH N ∧
      ‖(N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i)
          (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v)) -
        ∫ t in Icc u v, B.E t (TG.x i t) ∂volume‖ ≤ R r * probeLog N * probeH N := by
    intro u v hau huv hvb hvu_len
    have huv_sub : Icc u v ⊆ Icc a b := Icc_subset_Icc hau hvb
    have huv_T : Icc u v ⊆ Icc 0 B.T := huv_sub.trans hsubT
    have hpt : ∀ l : Fin N,
        probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v) 2 ≤
          (v - u) * (R r ^ 2)⁻¹ ∧
        probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v) 3 ≤
          (v - u) * (R r ^ 3)⁻¹ ∧
        ‖probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v)‖ ≤
          (v - u) * (R r ^ 2)⁻¹ := fun l =>
      probe_trivial_integral_bounds B hRpos huv (hX_cont.mono huv_sub) (hX'_cont.mono huv_sub)
        ((S.continuousOn_Y l ω).mono huv_T) ((S.continuousOn_U l ω).mono huv_T)
    have h2 : (N : ℝ)⁻¹ * (∑ l : Fin N, probeSingularIntegral (TG.x i) (TG.v i)
        (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v) 2) ≤ (v - u) * (R r ^ 2)⁻¹ := by
      calc (N : ℝ)⁻¹ * ∑ l : Fin N, _ ≤ (N : ℝ)⁻¹ * ∑ _l : Fin N, ((v - u) * (R r ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => (hpt l).1) (inv_nonneg.mpr hNpos.le)
        _ = (v - u) * (R r ^ 2)⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hNpos), one_mul]
    have h3 : (N : ℝ)⁻¹ * (∑ l : Fin N, probeSingularIntegral (TG.x i) (TG.v i)
        (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v) 3) ≤ (v - u) * (R r ^ 3)⁻¹ := by
      calc (N : ℝ)⁻¹ * ∑ l : Fin N, _ ≤ (N : ℝ)⁻¹ * ∑ _l : Fin N, ((v - u) * (R r ^ 3)⁻¹) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => (hpt l).2.1) (inv_nonneg.mpr hNpos.le)
        _ = (v - u) * (R r ^ 3)⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hNpos), one_mul]
    have hF : ‖(N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i)
        (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v)) -
        ∫ t in Icc u v, B.E t (TG.x i t) ∂volume‖ ≤ (v - u) * ((R r ^ 2)⁻¹ + B.Emax) := by
      have h1 : ‖(N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i)
          (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v))‖ ≤ (v - u) * (R r ^ 2)⁻¹ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
        calc (N : ℝ)⁻¹ * ‖∑ l : Fin N, _‖
            ≤ (N : ℝ)⁻¹ * ∑ l : Fin N, ‖probeFieldIntegral (TG.x i) (TG.v i)
                (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
          _ ≤ (N : ℝ)⁻¹ * ∑ _l : Fin N, ((v - u) * (R r ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => (hpt l).2.2) (inv_nonneg.mpr hNpos.le)
          _ = (v - u) * (R r ^ 2)⁻¹ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hNpos), one_mul]
      have hE : ‖∫ t in Icc u v, B.E t (TG.x i t) ∂volume‖ ≤ (v - u) * B.Emax := by
        have hEcont : ContinuousOn (fun t => B.E t (TG.x i t)) (Icc u v) :=
          B.hE_cont.comp (continuousOn_id.prodMk (hX_cont.mono huv_sub)) (fun t ht => ⟨huv_T ht, trivial⟩)
        calc ‖∫ t in Icc u v, B.E t (TG.x i t) ∂volume‖
            ≤ ∫ t in Icc u v, ‖B.E t (TG.x i t)‖ ∂volume := norm_integral_le_integral_norm _
          _ ≤ ∫ _t in Icc u v, B.Emax ∂volume :=
              setIntegral_mono_on (hEcont.integrableOn_compact isCompact_Icc).norm
                (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
                (fun t ht => B.hE_bound t (huv_T ht) _)
          _ = (v - u) * B.Emax := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]
      calc ‖_ - _‖ ≤ ‖(N : ℝ)⁻¹ • ∑ l : Fin N, _‖ + ‖∫ t in Icc u v, B.E t (TG.x i t) ∂volume‖ :=
            norm_sub_le _ _
        _ ≤ (v - u) * (R r ^ 2)⁻¹ + (v - u) * B.Emax := add_le_add h1 hE
        _ = (v - u) * ((R r ^ 2)⁻¹ + B.Emax) := by ring
    refine ⟨?_, ?_, ?_⟩
    · have hle : (v - u) * (R r ^ 2)⁻¹ ≤ 2 * timeGridStep N * ((R r ^ 3)⁻¹ + (R r ^ 2)⁻¹ + B.Emax) := by
        have h1 : (R r ^ 2)⁻¹ ≤ (R r ^ 3)⁻¹ + (R r ^ 2)⁻¹ + B.Emax := by linarith [B.hEmax, inv_nonneg.mpr (pow_nonneg hRpos.le 3)]
        exact mul_le_mul hvu_len h1 (by positivity) (by unfold timeGridStep; positivity)
      have hRh : R r * probeH N ≤ probeH N := by nlinarith
      exact h2.trans (hle.trans (hsliver_R.trans hRh))
    · have hle : (v - u) * (R r ^ 3)⁻¹ ≤ 2 * timeGridStep N * ((R r ^ 3)⁻¹ + (R r ^ 2)⁻¹ + B.Emax) := by
        have h1 : (R r ^ 3)⁻¹ ≤ (R r ^ 3)⁻¹ + (R r ^ 2)⁻¹ + B.Emax := by linarith [B.hEmax, inv_nonneg.mpr (pow_nonneg hRpos.le 2)]
        exact mul_le_mul hvu_len h1 (by positivity) (by unfold timeGridStep; positivity)
      have hRh : R r * probeH N ≤ probeLog N * probeH N := by
        have : R r ≤ probeLog N := hRle1.trans hL1
        exact mul_le_mul_of_nonneg_right this hhpos.le
      exact h3.trans (hle.trans (hsliver_R.trans hRh))
    · have hle : (v - u) * ((R r ^ 2)⁻¹ + B.Emax) ≤ 2 * timeGridStep N * ((R r ^ 3)⁻¹ + (R r ^ 2)⁻¹ + B.Emax) := by
        have h1 : (R r ^ 2)⁻¹ + B.Emax ≤ (R r ^ 3)⁻¹ + (R r ^ 2)⁻¹ + B.Emax := by linarith [inv_nonneg.mpr (pow_nonneg hRpos.le 3)]
        exact mul_le_mul hvu_len h1 (by positivity) (by unfold timeGridStep; positivity)
      have hRh : R r * probeH N ≤ R r * probeLog N * probeH N := by
        have := mul_le_mul_of_nonneg_left hL1 (mul_nonneg hRpos.le hhpos.le)
        linarith
      exact hF.trans (hle.trans (hsliver_R.trans hRh))
  -- Round `s` down to the nearest grid point `timeGridPoint N j ≤ s < timeGridPoint N (j + 1)`.
  obtain ⟨j, hj_le, hj_lt⟩ := exists_timeGridPoint_le N hN1_le hs0
  have hjT : timeGridPoint N j ≤ B.T := hj_le.trans hsT
  by_cases hj0 : j = 0
  · -- Small-`s` case: `s < timeGridPoint N 1 = N⁻²⁰`.
    subst hj0
    have hs_lt : s < timeGridStep N := by
      simpa [timeGridPoint] using hj_lt
    have hba_tiny : b - a ≤ 2 * timeGridStep N := by
      have : b - a ≤ s := by linarith
      have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
      linarith
    obtain ⟨ht2, ht3, htF⟩ := htiny_bounds a b le_rfl hab le_rfl hba_tiny
    -- Hit count via 1-particle background characteristic `TG1` on `[0, timeGridPoint N 1]`.
    have h1_le_kstar : 1 ≤ k_star := by have := i.isLt; omega
    let z₀ : PhasePoint := (TG.x i 0, TG.v i 0)
    have hz₀ : ‖z₀.1‖ + ‖z₀.2‖ ≤ B.C0 := by rw [← hTC0]; exact TG.hinit_xv i
    have hs1_nn : 0 ≤ timeGridPoint N 1 := by unfold timeGridPoint timeGridStep; positivity
    let TG1 := singleParticleTestGroup B N hN3 (timeGridPoint N 1) hs1_nn hstepT z₀ hz₀
    have hTG1_net := singleParticleTestGroup_isNetGroup B N hN3 (R r) (timeGridPoint N 1) hRpos hs1_nn hstepT z₀ hz₀
    obtain ⟨q, _, hqx, hqv⟩ := PN.cover r 1 1 le_rfl hstepT h1_le_kstar TG1.cls TG1 hTG1_net
    let Xs := (PN.reps r 1 1 q).x 0
    let Xs' := (PN.reps r 1 1 q).v 0
    have hqx0 : ‖TG.x i 0 - Xs 0‖ ≤ R r / 10 := by
      have h := hqx 0 0 ⟨le_rfl, hs1_nn⟩
      simpa [TG1, singleParticleTestGroup, B.Phi_zero, z₀, Xs] using h
    have hqv0 : ‖TG.v i 0 - Xs' 0‖ ≤ Cnet * R r * (Real.log (N : ℝ)) ^ 2 := by
      have h := hqv 0 0 ⟨le_rfl, hs1_nn⟩
      simpa [TG1, singleParticleTestGroup, B.Phi_zero, z₀, Xs'] using h
    have hgood0 := hgood r 1 le_rfl hstepT 1 h1_le_kstar q 0 0 1 (by omega) le_rfl (by
      have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
      simpa using (by linarith : timeGridStep N ≤ 2 * probeH N))
    have hhits_sub : probeHits (TG.x i) (TG.v i) (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (R r) (Icc a b) ⊆
        probeHits Xs Xs' (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (4 * R r)
          (Icc (timeGridPoint N 0) (timeGridPoint N 1)) := by
      intro l hl
      unfold probeHits at hl ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      rcases hl with ⟨t, ht, hhit⟩
      have htJ : t ∈ TG.J := by rw [GroupSystem.J, TG.ht₀, hTt]; exact ⟨ha0.trans ht.1, ht.2.trans hbs⟩
      have ht0_le : 0 ≤ t := ha0.trans ht.1
      have ht_le_step : t ≤ timeGridStep N := (ht.2.trans hbs).trans hs_lt.le
      have hX_t0 : ‖TG.x i t - TG.x i 0‖ ≤ (Cgm + B.C0 + B.Emax + 1) * timeGridStep N := by
        have h1 := hX_lip 0 t TG.zero_mem_J htJ ht0_le
        rw [sub_zero] at h1
        have h2 : Cgm * t ≤ Cgm * timeGridStep N := mul_le_mul_of_nonneg_left ht_le_step hCgm_pos.le
        have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
        have hC0_nn : 0 ≤ B.C0 := by linarith [B.hC0]
        nlinarith [B.hEmax]
      have hY_t0 := characteristic_lip_on_Icc B S ω l (hsupp l) ⟨le_rfl, B.hT.le⟩
        ⟨ht0_le, (ht.2.trans hbs).trans hsT⟩ ht0_le
      have hY_le : ‖S.Y l t ω - S.Y l 0 ω‖ ≤ (Cgm + B.C0 + B.Emax + 1) * timeGridStep N := by
        have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
        nlinarith [hY_t0.1, hCgm_pos]
      have hU_le : ‖S.U l t ω - S.U l 0 ω‖ ≤ (Cgm + B.C0 + B.Emax + 1) * timeGridStep N := by
        have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
        have hC0_nn : 0 ≤ B.C0 := by linarith [B.hC0]
        nlinarith [hY_t0.2, hCgm_pos]
      have hV_le : ‖Xs' 0 - TG.v i t‖ ≤ Real.sqrt (R r) := by
        have h1 := hV_lip 0 t TG.zero_mem_J htJ ht0_le
        rw [sub_zero] at h1
        have h2 : (CgmV * (N : ℝ) + B.Emax) * t ≤ (CgmV * (N : ℝ) + B.Emax) * timeGridStep N :=
          mul_le_mul_of_nonneg_left ht_le_step (by positivity)
        have htri : ‖Xs' 0 - TG.v i t‖ ≤ ‖TG.v i 0 - Xs' 0‖ + ‖TG.v i t - TG.v i 0‖ := by
          have : Xs' 0 - TG.v i t = -(TG.v i 0 - Xs' 0) - (TG.v i t - TG.v i 0) := by abel
          rw [this]; exact (norm_sub_le _ _).trans (by rw [norm_neg])
        have hL2_nn : 0 ≤ R r * (Real.log (N : ℝ)) ^ 2 := by positivity
        have hvel' : (Cnet + 3) * R r * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt (R r) / 4 := hvel_R
        nlinarith [hvel', hvtail_R, hqv0]
      have hhit0 := probeHit_imp_scale_four_tail (R := R r) (η := (Cgm + B.C0 + B.Emax + 1) * timeGridStep N)
        hRpos h4R (by unfold timeGridStep; positivity) heta_R
        (X := TG.x i) (X' := TG.v i) (Xs := Xs) (Xs' := Xs')
        (Y := fun u => S.Y l u ω) (U := fun u => S.U l u ω) (t := t) (s' := 0)
        (by rw [norm_sub_rev]; exact hqx0) hX_t0 hY_le hV_le hU_le hhit
      exact ⟨0, ⟨by simp [timeGridPoint], hs1_nn⟩, hhit0⟩
    have hcard_le : ((probeHits (TG.x i) (TG.v i) (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (R r) (Icc a b)).card : ℝ) ≤
        Cwin * (N : ℝ) * R r ^ 2 * probeH N := by
      have h1 : ((probeHits (TG.x i) (TG.v i) (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (R r) (Icc a b)).card : ℝ) ≤
          ((probeHits Xs Xs' (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (4 * R r)
            (Icc (timeGridPoint N 0) (timeGridPoint N 1))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hhits_sub
      have h2 := h1.trans hgood0.2.1
      have hC_ge : 16 * Cconc ≤ Cwin := (by linarith : 16 * Cconc ≤ 32 * Cconc).trans (le_max_left _ _)
      have hcalc : Cconc * (N : ℝ) * (4 * R r) ^ 2 * probeH N = 16 * Cconc * (N : ℝ) * R r ^ 2 * probeH N := by ring
      rw [hcalc] at h2
      exact h2.trans (by gcongr)
    have hCwin_ge1 : 1 ≤ Cwin :=
      (by have : 0 < 16 * Cconc * Cs := (by positivity); linarith :
          (1 : ℝ) ≤ 16 * Cconc * Cs + 8 * Cconc + 2).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    refine ⟨hcard_le, ht2.trans (by nlinarith), ht3.trans (by nlinarith [mul_nonneg hLpos.le hhpos.le]),
      htF.trans (by nlinarith [mul_nonneg (mul_nonneg hRpos.le hLpos.le) hhpos.le])⟩
  · -- Main case: `1 ≤ j`, so `s' = timeGridPoint N j ≤ s < timeGridPoint N (j + 1)`.
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
    let s' : ℝ := timeGridPoint N j
    have hs'0 : 0 ≤ s' := by unfold s' timeGridPoint timeGridStep; positivity
    have hs'_le_s : s' ≤ s := hj_le
    have hs_sub_s' : s - s' ≤ timeGridStep N := by
      have h : timeGridPoint N (j + 1) = s' + timeGridStep N := by
        unfold s' timeGridPoint; push_cast; ring
      linarith
    have hs'_pos : 0 < s' := by
      have h1 : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      unfold s' timeGridPoint timeGridStep; positivity
    -- Restrict `TG` to `[0, s']` and cover by net representative `q`.
    let TG' := TG.restrictPrefix s' hs'0 (by rwa [hTt])
    have hTG'_net : IsNetGroup B.E B.L0 B.C0 B.Emax (R r * (Real.log (N : ℝ)) ^ 2) (N : ℝ) s' TG'.cls TG' := by
      refine ⟨hTN, rfl, hTL0, hTC0, hTEmax, hTG1, rfl, hTF, fun p t ht => ?_⟩
      exact hTg p t ⟨by rw [TG.ht₀]; exact ht.1, ht.2.trans (by rwa [hTt])⟩
    obtain ⟨q, _, hqx, hqv⟩ := PN.cover r j k hj1 hjT hk TG'.cls TG' hTG'_net
    let Rep := PN.reps r j k q
    let Xs := Rep.x i
    let Xs' := Rep.v i
    have hqx_i : ∀ t ∈ Icc 0 s', ‖TG.x i t - Xs t‖ ≤ R r / 10 := hqx i
    have hqv_i : ∀ t ∈ Icc 0 s', ‖TG.v i t - Xs' t‖ ≤ Cnet * R r * (Real.log (N : ℝ)) ^ 2 := hqv i
    have hqv_sqrt4 : ∀ t ∈ Icc 0 s', ‖TG.v i t - Xs' t‖ ≤ Real.sqrt (R r) / 4 := fun t ht =>
      (hqv_i t ht).trans (by
        have hvel' : (Cnet + 3) * R r * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt (R r) / 4 := hvel_R
        nlinarith [hvel', show 0 ≤ R r * (Real.log (N : ℝ)) ^ 2 by positivity])
    have hqv_sqrt : ∀ t ∈ Icc 0 s', ‖TG.v i t - Xs' t‖ ≤ Real.sqrt (R r) := fun t ht =>
      (hqv_sqrt4 t ht).trans (by linarith [Real.sqrt_nonneg (R r)])
    -- Bound 1: Hit count on `Icc a b` (using `probeHits_card_le_of_grid` or `_tail`).
    have hcard_le : ((probeHits (TG.x i) (TG.v i) (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (R r) (Icc a b)).card : ℝ) ≤
        Cwin * (N : ℝ) * R r ^ 2 * probeH N := by
      have hC_ge : 16 * Cconc ≤ Cwin := (by linarith : 16 * Cconc ≤ 32 * Cconc).trans (le_max_left _ _)
      by_cases hbs' : b ≤ s'
      · have h1 := probeHits_card_le_of_grid B PN S ω hgood hN1_le h2step r j k hj1 hjT hk q i
          hRpos a b ha0 hab hbs' hlen hqx_i hqv_sqrt
        have hcalc : Cconc * (N : ℝ) * (4 * R r) ^ 2 * probeH N = 16 * Cconc * (N : ℝ) * R r ^ 2 * probeH N := by ring
        rw [hcalc] at h1
        exact h1.trans (by gcongr)
      · push Not at hbs'
        have h1 := probeHits_card_le_of_grid_tail B PN S ω hgood hN1_le h2step r j k hj1 hjT hk q i
          hRpos h4R a b ha0 hab hbs' hlen hqx_i hqv_sqrt
          ((Cgm + B.C0 + B.Emax + 1) * timeGridStep N) (by unfold timeGridStep; positivity) heta_R
          (fun t ht htgt => by
            have htJ : t ∈ TG.J := by rw [GroupSystem.J, TG.ht₀, hTt]; exact ⟨ha0.trans ht.1, ht.2.trans hbs⟩
            have hs'J : s' ∈ TG.J := by rw [GroupSystem.J, TG.ht₀, hTt]; exact ⟨hs'0, hs'_le_s⟩
            have h := hX_lip s' t hs'J htJ htgt.le
            have hdt : t - s' ≤ timeGridStep N := by linarith [ht.2.trans hbs]
            have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
            have hC0_nn : 0 ≤ B.C0 := by linarith [B.hC0]
            nlinarith [B.hEmax, hCgm_pos])
          (fun l t ht htgt => by
            have h := (characteristic_lip_on_Icc B S ω l (hsupp l) ⟨hs'0, hjT⟩
              ⟨ha0.trans ht.1, (ht.2.trans hbs).trans hsT⟩ htgt.le).1
            have hdt : t - s' ≤ timeGridStep N := by linarith [ht.2.trans hbs]
            have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
            nlinarith [hCgm_pos])
          (fun l t ht htgt => by
            have h := (characteristic_lip_on_Icc B S ω l (hsupp l) ⟨hs'0, hjT⟩
              ⟨ha0.trans ht.1, (ht.2.trans hbs).trans hsT⟩ htgt.le).2
            have hdt : t - s' ≤ timeGridStep N := by linarith [ht.2.trans hbs]
            have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
            have hC0_nn : 0 ≤ B.C0 := by linarith [B.hC0]
            nlinarith [hCgm_pos])
          (fun t ht htgt => by
            have htJ : t ∈ TG.J := by rw [GroupSystem.J, TG.ht₀, hTt]; exact ⟨ha0.trans ht.1, ht.2.trans hbs⟩
            have hs'J : s' ∈ TG.J := by rw [GroupSystem.J, TG.ht₀, hTt]; exact ⟨hs'0, hs'_le_s⟩
            have hv1 := hV_lip s' t hs'J htJ htgt.le
            have hdt : t - s' ≤ timeGridStep N := by linarith [ht.2.trans hbs]
            have hv2 : (CgmV * (N : ℝ) + B.Emax) * (t - s') ≤ (CgmV * (N : ℝ) + B.Emax) * timeGridStep N :=
              mul_le_mul_of_nonneg_left hdt (by positivity)
            have htri : ‖Xs' s' - TG.v i t‖ ≤ ‖TG.v i s' - Xs' s'‖ + ‖TG.v i t - TG.v i s'‖ := by
              have : Xs' s' - TG.v i t = -(TG.v i s' - Xs' s') - (TG.v i t - TG.v i s') := by abel
              rw [this]; exact (norm_sub_le _ _).trans (by rw [norm_neg])
            have hL2_nn : 0 ≤ R r * (Real.log (N : ℝ)) ^ 2 := by positivity
            have hvel' : (Cnet + 3) * R r * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt (R r) / 4 := hvel_R
            nlinarith [hvel', hvtail_R, hqv_i s' ⟨hs'0, le_rfl⟩])
        have hcalc : Cconc * (N : ℝ) * (4 * R r) ^ 2 * probeH N = 16 * Cconc * (N : ℝ) * R r ^ 2 * probeH N := by ring
        rw [hcalc] at h1
        exact h1.trans (by gcongr)
    -- For the 3 integral bounds: if `s' ≤ a`, the entire `[a, b]` is a tiny tail of length ≤ `N⁻²⁰`.
    by_cases hs'a : s' ≤ a
    · have hba_tiny : b - a ≤ 2 * timeGridStep N := by
        have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
        linarith
      obtain ⟨ht2, ht3, htF⟩ := htiny_bounds a b le_rfl hab le_rfl hba_tiny
      have hCwin_ge1 : 1 ≤ Cwin :=
        (by have : 0 < 16 * Cconc * Cs := (by positivity); linarith :
            (1 : ℝ) ≤ 16 * Cconc * Cs + 8 * Cconc + 2).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      exact ⟨hcard_le, ht2.trans (by nlinarith), ht3.trans (by nlinarith [mul_nonneg hLpos.le hhpos.le]),
        htF.trans (by nlinarith [mul_nonneg (mul_nonneg hRpos.le hLpos.le) hhpos.le])⟩
    -- Otherwise `a < s'`: split `Icc a b` at `b' := min b s'` into prefix `Icc a b' ⊆ [0, s']`
    -- and tail `Icc b' b` (length ≤ `timeGridStep N`).
    push Not at hs'a
    let b' : ℝ := min b s'
    have hab' : a ≤ b' := le_min hab hs'a.le
    have hb's' : b' ≤ s' := min_le_right _ _
    have hb'b : b' ≤ b := min_le_left _ _
    have hbb'_tiny : b - b' ≤ 2 * timeGridStep N := by
      have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
      by_cases h : b ≤ s'
      · simp [b', min_eq_left h]; linarith
      · push Not at h; simp [b', min_eq_right h.le]; linarith
    obtain ⟨htail2, htail3, htailF⟩ := htiny_bounds b' b hab' hb'b le_rfl hbb'_tiny
    -- Round `Icc a b' ⊆ [0, s']` to grid interval `Icc t_ka t_kb ⊆ [0, s']`.
    obtain ⟨ka, kb, hkakb, hkbj, hka_le, hkb_ge, hgrid_len⟩ :=
      probe_exists_timeGridInterval_prefix N hN1_le j ha0 hab' hb's'
    have hgrid_len2 : ((kb - ka : ℕ) : ℝ) * timeGridStep N ≤ 2 * probeH N := by
      have hsub : timeGridPoint N kb - timeGridPoint N ka = ((kb - ka : ℕ) : ℝ) * timeGridStep N := by
        unfold timeGridPoint; rw [Nat.cast_sub hkakb]; ring
      have hb'a : b' - a ≤ probeH N := by linarith
      linarith
    have hgoodI := hgood r j hj1 hjT k hk q i ka kb hkakb hkbj hgrid_len2
    let Jg : Set ℝ := Icc (timeGridPoint N ka) (timeGridPoint N kb)
    let H4 : Finset (Fin N) := probeHits Xs Xs' (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (4 * R r) Jg
    have hH4_card : (H4.card : ℝ) ≤ 16 * Cconc * (N : ℝ) * R r ^ 2 * probeH N := by
      have h := hgoodI.2.1
      have hcalc : Cconc * (N : ℝ) * (4 * R r) ^ 2 * probeH N = 16 * Cconc * (N : ℝ) * R r ^ 2 * probeH N := by ring
      rwa [hcalc] at h
    -- Deterministic single bounds for `(TG, i)` on `[0, s]` and `(Rep, i)` on `[0, s']`.
    have hs_pos : 0 < s := hs'_pos.trans_le hs'_le_s
    have hsingle_TG := hCs hN256 S ω (R r) s hRpos hRle1 hs_pos hsT hRlo_half TG i hIs0
    have hRep_isMember : IsProbeMember B N k_star (R r) s' Rep i := ⟨hk, PN.isNet r j k q⟩
    have hsingle_Rep := hCs hN256 S ω (R r) s' hRpos hRle1 hs'_pos hjT hRlo_half Rep i hRep_isMember
    have hRep_t1 : Rep.t₁ = s' := (PN.isNet r j k q).2.1
    have hRep_X_cont : ContinuousOn Xs (Icc 0 s') := by
      change ContinuousOn (Rep.x i) (Icc 0 s')
      simpa [GroupSystem.J, Rep.ht₀, hRep_t1] using Rep.hx_cont i
    have hRep_X'_cont : ContinuousOn Xs' (Icc 0 s') := by
      change ContinuousOn (Rep.v i) (Icc 0 s')
      simpa [GroupSystem.J, Rep.ht₀, hRep_t1] using Rep.hv_cont i
    -- Helper: `probeSingularIntegral` on `Icc a b'` is bounded by `probeSingleBounds` for any `l`.
    have hsing_le_single_TG : ∀ (l : Fin N) (ν : ℕ), (ν = 2 ∨ ν = 3) →
        probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') ν ≤
          probeRawIntegral (TG.x i) (fun t => S.Y l t ω)
            (probeSingleDomain (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) s) ν := by
      intro l ν hν
      have hX_s : ContinuousOn (TG.x i) (Icc 0 s) := by simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hx_cont i
      have hX'_s : ContinuousOn (TG.v i) (Icc 0 s) := by simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hv_cont i
      have hY_s : ContinuousOn (fun t => S.Y l t ω) (Icc 0 s) := (S.continuousOn_Y l ω).mono (Icc_subset_Icc_right hsT)
      have hU_s : ContinuousOn (fun t => S.U l t ω) (Icc 0 s) := (S.continuousOn_U l ω).mono (Icc_subset_Icc_right hsT)
      have hd_ge : ∀ t, R r / 2 ≤ probeD (R r) (TG.v i) (fun t => S.U l t ω) t / 2 := by
        intro t; have h1 : R r ≤ probeD (R r) (TG.v i) (fun t => S.U l t ω) t := by
          unfold probeD probeB
          exact (le_div_iff₀ (lt_min one_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hRpos) (le_max_left _ _)))).mpr
            (by nlinarith [min_le_left (1 : ℝ) (max (Real.sqrt (R r)) ‖TG.v i t - S.U l t ω‖)])
        linarith
      have hmeas_dom : MeasurableSet (probeSingleDomain (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) s) := by
        unfold probeSingleDomain
        have hr_e := (continuousOn_probeR hX_s hY_s).measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
        have hd_e := ((continuousOn_probeD hRpos hX'_s hU_s).div_const 2).measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
        have heq : Icc 0 s ∩ {t | probeD (R r) (TG.v i) (fun t => S.U l t ω) t / 2 ≤ probeR (TG.x i) (fun t => S.Y l t ω) t} =
            Icc 0 s ∩ {t | (Icc 0 s).piecewise (fun t => probeD (R r) (TG.v i) (fun t => S.U l t ω) t / 2) (fun _ => 0) t ≤
              (Icc 0 s).piecewise (probeR (TG.x i) (fun t => S.Y l t ω)) (fun _ => 0) t} := by
          ext t; by_cases ht : t ∈ Icc 0 s <;> simp [ht]
        rw [heq]; exact measurableSet_Icc.inter (measurableSet_le hd_e hr_e)
      have hint_dom : IntegrableOn (fun t => (probeR (TG.x i) (fun t => S.Y l t ω) t ^ ν)⁻¹)
          (probeSingleDomain (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) s) volume := by
        have hcont : ContinuousOn (fun t => (probeR (TG.x i) (fun t => S.Y l t ω) t ^ ν)⁻¹)
            (probeSingleDomain (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) s) :=
          (((continuousOn_probeR hX_s hY_s).mono Set.inter_subset_left).pow ν).inv₀ fun t ht =>
            pow_ne_zero ν (ne_of_gt (lt_of_lt_of_le (by positivity : 0 < R r / 2) ((hd_ge t).trans ht.2)))
        refine IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top)
          (hcont.aestronglyMeasurable hmeas_dom) (((R r / 2) ^ ν)⁻¹) ?_
        filter_upwards [ae_restrict_mem hmeas_dom] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) ν))]
        exact inv_anti₀ (pow_pos (by positivity) ν) (pow_le_pow_left₀ (by positivity) ((hd_ge t).trans ht.2) ν)
      refine setIntegral_mono_set hint_dom
        (Filter.Eventually.of_forall fun t => inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) ν))
        (Filter.Eventually.of_forall fun t ht => ?_)
      refine ⟨⟨ha0.trans ht.1.1, ht.1.2.trans (hb'b.trans hbs)⟩, ?_⟩
      exact (half_le_self (probeD_pos hRpos _ _ t).le).trans ht.2
    -- Key non-hit geometry: for `l ∉ H4` and `t ∈ Icc a b'`, BOTH `r(t) ≥ d(t)` and `r*(t) ≥ d*(t)`
    -- and `r(t) ≥ r*(t) / 2`!
    have hnonhit_geom : ∀ l : Fin N, l ∉ H4 → ∀ t ∈ Icc a b',
        probeD (R r) (TG.v i) (fun u => S.U l u ω) t ≤ probeR (TG.x i) (fun u => S.Y l u ω) t ∧
        probeD (R r) Xs' (fun u => S.U l u ω) t ≤ probeR Xs (fun u => S.Y l u ω) t ∧
        probeR Xs (fun u => S.Y l u ω) t / 2 ≤ probeR (TG.x i) (fun u => S.Y l u ω) t ∧
        0 < probeR Xs (fun u => S.Y l u ω) t := by
      intro l hl t ht
      have ht_s' : t ∈ Icc 0 s' := ⟨ha0.trans ht.1, ht.2.trans hb's'⟩
      have ht_Jg : t ∈ Jg := ⟨hka_le.trans ht.1, ht.2.trans hkb_ge⟩
      have hnot_hit : ¬ (probeR Xs (fun u => S.Y l u ω) t ≤ 10 * probeD (4 * R r) Xs' (fun u => S.U l u ω) t) := by
        intro hhit
        exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨t, ht_Jg, hhit⟩⟩)
      have hrstar_gt : 10 * probeD (4 * R r) Xs' (fun u => S.U l u ω) t < probeR Xs (fun u => S.Y l u ω) t :=
        lt_of_not_ge hnot_hit
      have hd4_ge : 2 * probeD (R r) Xs' (fun u => S.U l u ω) t ≤ probeD (4 * R r) Xs' (fun u => S.U l u ω) t :=
        probeD_scale_four_ge hRpos Xs' (fun u => S.U l u ω) t
      have hd_star_pos : 0 < probeD (R r) Xs' (fun u => S.U l u ω) t := probeD_pos hRpos _ _ t
      have hd_star_geR : R r ≤ probeD (R r) Xs' (fun u => S.U l u ω) t := by
        unfold probeD probeB
        exact (le_div_iff₀ (lt_min one_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hRpos) (le_max_left _ _)))).mpr
          (by nlinarith [min_le_left (1 : ℝ) (max (Real.sqrt (R r)) ‖Xs' t - S.U l t ω‖)])
      have hdsame := probeD_same_scale_bounds hRpos hRle1 (by positivity : 0 ≤ Real.sqrt (R r) / 4) le_rfl
        (v1 := Xs') (v2 := TG.v i) (U := fun u => S.U l u ω) t
        (by rw [norm_sub_rev]; exact hqv_sqrt4 t ht_s')
      have htri : probeR Xs (fun u => S.Y l u ω) t - R r / 10 ≤ probeR (TG.x i) (fun u => S.Y l u ω) t := by
        have h1 : ‖Xs t - S.Y l t ω‖ ≤ ‖TG.x i t - S.Y l t ω‖ + ‖TG.x i t - Xs t‖ := by
          have : Xs t - S.Y l t ω = (TG.x i t - S.Y l t ω) - (TG.x i t - Xs t) := by abel
          rw [this]; exact norm_sub_le _ _
        unfold probeR
        linarith [hqx_i t ht_s']
      refine ⟨by linarith [hdsame.2], by linarith, by linarith, by linarith⟩
    -- Helper: split `probeSingularIntegral` over `Icc a b` into `Icc a b'` + `Icc b' b`.
    have hsing_split : ∀ (l : Fin N) (ν : ℕ), (ν = 2 ∨ ν = 3) →
        probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b) ν ≤
          probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') ν +
          probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc b' b) ν := by
      intro l ν hν
      let S_cut : Set ℝ := {t | probeD (R r) (TG.v i) (fun u => S.U l u ω) t ≤ probeR (TG.x i) (fun u => S.Y l u ω) t}
      have hunion : Icc a b ∩ S_cut = (Icc a b' ∩ S_cut) ∪ (Ioc b' b ∩ S_cut) := by
        ext t; simp only [mem_inter_iff, mem_union, mem_Icc, mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hs⟩
          by_cases h : t ≤ b'
          · exact Or.inl ⟨⟨h1, h⟩, hs⟩
          · exact Or.inr ⟨⟨lt_of_not_ge h, h2⟩, hs⟩
        · rintro (⟨⟨h1, h2⟩, hs⟩ | ⟨⟨h1, h2⟩, hs⟩)
          · exact ⟨⟨h1, h2.trans hb'b⟩, hs⟩
          · exact ⟨⟨hab'.trans h1.le, h2⟩, hs⟩
      have hdisj : Disjoint (Icc a b' ∩ S_cut) (Ioc b' b ∩ S_cut) := by
        rw [Set.disjoint_left]; rintro t ⟨⟨_, h1⟩, _⟩ ⟨⟨h2, _⟩, _⟩; linarith
      have hd_ge : ∀ t, R r ≤ probeD (R r) (TG.v i) (fun u => S.U l u ω) t := by
        intro t; unfold probeD probeB
        exact (le_div_iff₀ (lt_min one_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hRpos) (le_max_left _ _)))).mpr
          (by nlinarith [min_le_left (1 : ℝ) (max (Real.sqrt (R r)) ‖TG.v i t - S.U l t ω‖)])
      have hmeas_Icc : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → MeasurableSet (Icc u v ∩ S_cut) := by
        intro u v hau huv hvb
        have hY := (S.continuousOn_Y l ω).mono ((Icc_subset_Icc hau hvb).trans hsubT)
        have hU := (S.continuousOn_U l ω).mono ((Icc_subset_Icc hau hvb).trans hsubT)
        have hr_e := (continuousOn_probeR (hX_cont.mono (Icc_subset_Icc hau hvb)) hY).measurable_piecewise
          (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
        have hd_e := (continuousOn_probeD hRpos (hX'_cont.mono (Icc_subset_Icc hau hvb)) hU).measurable_piecewise
          (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
        have heq : Icc u v ∩ S_cut = Icc u v ∩ {t | (Icc u v).piecewise (probeD (R r) (TG.v i) (fun u => S.U l u ω)) (fun _ => 0) t ≤
            (Icc u v).piecewise (probeR (TG.x i) (fun u => S.Y l u ω)) (fun _ => 0) t} := by
          ext t; by_cases ht : t ∈ Icc u v <;> simp [S_cut, ht]
        rw [heq]; exact measurableSet_Icc.inter (measurableSet_le hd_e hr_e)
      have hint_Icc : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
          IntegrableOn (fun t => (probeR (TG.x i) (fun t => S.Y l t ω) t ^ ν)⁻¹) (Icc u v ∩ S_cut) volume := by
        intro u v hau huv hvb
        have hY := (S.continuousOn_Y l ω).mono ((Icc_subset_Icc hau hvb).trans hsubT)
        have hcont : ContinuousOn (fun t => (probeR (TG.x i) (fun t => S.Y l t ω) t ^ ν)⁻¹) (Icc u v ∩ S_cut) :=
          (((continuousOn_probeR (hX_cont.mono (Icc_subset_Icc hau hvb)) hY).mono Set.inter_subset_left).pow ν).inv₀
            fun t ht => pow_ne_zero ν (ne_of_gt (lt_of_lt_of_le hRpos ((hd_ge t).trans ht.2)))
        refine IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top)
          (hcont.aestronglyMeasurable (hmeas_Icc u v hau huv hvb)) ((R r ^ ν)⁻¹) ?_
        filter_upwards [ae_restrict_mem (hmeas_Icc u v hau huv hvb)] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) ν))]
        exact inv_anti₀ (pow_pos hRpos ν) (pow_le_pow_left₀ hRpos.le ((hd_ge t).trans ht.2) ν)
      have hIoc_eq : Ioc b' b ∩ S_cut = (Icc b' b ∩ S_cut) \ {b'} := by
        ext t; simp only [mem_inter_iff, mem_Ioc, mem_diff, mem_Icc, mem_singleton_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, hs⟩; exact ⟨⟨⟨h1.le, h2⟩, hs⟩, ne_of_gt h1⟩
        · rintro ⟨⟨⟨h1, h2⟩, hs⟩, hne⟩; exact ⟨⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩, hs⟩
      have hmeas_Ioc : MeasurableSet (Ioc b' b ∩ S_cut) := by
        rw [hIoc_eq]; exact (hmeas_Icc b' b hab' hb'b le_rfl).diff (measurableSet_singleton b')
      unfold probeSingularIntegral probeRawIntegral
      rw [hunion, setIntegral_union hdisj hmeas_Ioc (hint_Icc a b' le_rfl hab' hb'b)
        ((hint_Icc b' b hab' hb'b le_rfl).mono_set (by rw [hIoc_eq]; exact Set.diff_subset))]
      refine add_le_add le_rfl ?_
      exact setIntegral_mono_set (hint_Icc b' b hab' hb'b le_rfl)
        (Filter.Eventually.of_forall fun t => inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) ν))
        (Filter.Eventually.of_forall (by rw [hIoc_eq]; exact Set.diff_subset))
    -- Prefix singular integral comparison for `l ∉ H4`.
    have hsing_nonhit : ∀ (l : Fin N), l ∉ H4 → ∀ (ν : ℕ), (ν = 2 ∨ ν = 3) →
        probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') ν ≤
          (2 : ℝ) ^ ν * probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg ν := by
      intro l hl ν hν
      have hdomX : Icc a b' ∩ {t | probeD (R r) (TG.v i) (fun u => S.U l u ω) t ≤
            probeR (TG.x i) (fun u => S.Y l u ω) t} = Icc a b' :=
        Set.inter_eq_left.mpr fun t ht => (hnonhit_geom l hl t ht).1
      have hdomXs : Icc a b' ⊆ Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤
            probeR Xs (fun u => S.Y l u ω) t} := fun t ht =>
        ⟨⟨hka_le.trans ht.1, ht.2.trans hkb_ge⟩, (hnonhit_geom l hl t ht).2.1⟩
      have hY_Jg : ContinuousOn (fun t => S.Y l t ω) Jg :=
        (S.continuousOn_Y l ω).mono (Icc_subset_Icc (by unfold timeGridPoint timeGridStep; positivity)
          ((show timeGridPoint N kb ≤ s' by
            unfold s' timeGridPoint; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkbj)
              (by unfold timeGridStep; positivity)).trans hjT))
      have hXs_Jg : ContinuousOn Xs Jg :=
        hRep_X_cont.mono (Icc_subset_Icc (by unfold timeGridPoint timeGridStep; positivity)
          (by
            unfold s' timeGridPoint
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkbj) (by unfold timeGridStep; positivity)))
      have hd_star_ge : ∀ t, R r ≤ probeD (R r) Xs' (fun u => S.U l u ω) t := by
        intro t; unfold probeD probeB
        exact (le_div_iff₀ (lt_min one_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hRpos) (le_max_left _ _)))).mpr
          (by nlinarith [min_le_left (1 : ℝ) (max (Real.sqrt (R r)) ‖Xs' t - S.U l t ω‖)])
      have hU_Jg : ContinuousOn (fun t => S.U l t ω) Jg :=
        (S.continuousOn_U l ω).mono (Icc_subset_Icc (by unfold timeGridPoint timeGridStep; positivity)
          ((show timeGridPoint N kb ≤ s' by
            unfold s' timeGridPoint; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkbj)
              (by unfold timeGridStep; positivity)).trans hjT))
      have hXs'_Jg : ContinuousOn Xs' Jg :=
        hRep_X'_cont.mono (Icc_subset_Icc (by unfold timeGridPoint timeGridStep; positivity)
          (by
            unfold s' timeGridPoint
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkbj) (by unfold timeGridStep; positivity)))
      have hmeas_Jg : MeasurableSet (Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤
            probeR Xs (fun u => S.Y l u ω) t}) := by
        have hr_e := (continuousOn_probeR hXs_Jg hY_Jg).measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
        have hd_e := (continuousOn_probeD hRpos hXs'_Jg hU_Jg).measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
        have heq : Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤ probeR Xs (fun u => S.Y l u ω) t} =
            Jg ∩ {t | Jg.piecewise (probeD (R r) Xs' (fun u => S.U l u ω)) (fun _ => 0) t ≤
              Jg.piecewise (probeR Xs (fun u => S.Y l u ω)) (fun _ => 0) t} := by
          ext t; by_cases ht : t ∈ Jg <;> simp [ht]
        rw [heq]; exact measurableSet_Icc.inter (measurableSet_le hd_e hr_e)
      have hint_Jg : IntegrableOn (fun t => (probeR Xs (fun u => S.Y l u ω) t ^ ν)⁻¹)
          (Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤ probeR Xs (fun u => S.Y l u ω) t}) volume := by
        have hcont : ContinuousOn (fun t => (probeR Xs (fun u => S.Y l u ω) t ^ ν)⁻¹)
            (Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤ probeR Xs (fun u => S.Y l u ω) t}) :=
          (((continuousOn_probeR hXs_Jg hY_Jg).mono Set.inter_subset_left).pow ν).inv₀ fun t ht =>
            pow_ne_zero ν (ne_of_gt (lt_of_lt_of_le hRpos ((hd_star_ge t).trans ht.2)))
        refine IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top)
          (hcont.aestronglyMeasurable hmeas_Jg) ((R r ^ ν)⁻¹) ?_
        filter_upwards [ae_restrict_mem hmeas_Jg] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) ν))]
        exact inv_anti₀ (pow_pos hRpos ν) (pow_le_pow_left₀ hRpos.le ((hd_star_ge t).trans ht.2) ν)
      have hcont_ab' : ContinuousOn (fun t => (probeR (TG.x i) (fun u => S.Y l u ω) t ^ ν)⁻¹) (Icc a b') := by
        refine (((continuousOn_probeR (hX_cont.mono (Icc_subset_Icc le_rfl hb'b))
          ((S.continuousOn_Y l ω).mono ((Icc_subset_Icc le_rfl hb'b).trans hsubT))).pow ν).inv₀) fun t ht => ?_
        have hpos := (hnonhit_geom l hl t ht).2.2.2
        exact pow_ne_zero ν (ne_of_gt (lt_of_lt_of_le (by positivity) (hnonhit_geom l hl t ht).2.2.1))
      unfold probeSingularIntegral probeRawIntegral
      rw [hdomX]
      calc ∫ t in Icc a b', (probeR (TG.x i) (fun u => S.Y l u ω) t ^ ν)⁻¹ ∂volume
          ≤ ∫ t in Icc a b', (2 : ℝ) ^ ν * (probeR Xs (fun u => S.Y l u ω) t ^ ν)⁻¹ ∂volume := by
            refine setIntegral_mono_on (hcont_ab'.integrableOn_compact isCompact_Icc)
              ((hint_Jg.mono_set hdomXs).const_mul ((2 : ℝ) ^ ν)) measurableSet_Icc fun t ht => ?_
            have hge := (hnonhit_geom l hl t ht).2.2.1
            have hpos := (hnonhit_geom l hl t ht).2.2.2
            calc (probeR (TG.x i) (fun u => S.Y l u ω) t ^ ν)⁻¹
                ≤ ((probeR Xs (fun u => S.Y l u ω) t / 2) ^ ν)⁻¹ :=
                  inv_anti₀ (pow_pos (by positivity) ν) (pow_le_pow_left₀ (by positivity) hge ν)
              _ = (2 : ℝ) ^ ν * (probeR Xs (fun u => S.Y l u ω) t ^ ν)⁻¹ := by
                  rw [div_pow, inv_div, div_eq_mul_inv, mul_comm]
        _ = (2 : ℝ) ^ ν * ∫ t in Icc a b', (probeR Xs (fun u => S.Y l u ω) t ^ ν)⁻¹ ∂volume :=
            integral_const_mul _ _
        _ ≤ (2 : ℝ) ^ ν * ∫ t in Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤
              probeR Xs (fun u => S.Y l u ω) t}, (probeR Xs (fun u => S.Y l u ω) t ^ ν)⁻¹ ∂volume :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_Jg
              (Filter.Eventually.of_forall fun t => inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) ν))
              (Filter.Eventually.of_forall hdomXs)) (by positivity)
    refine ⟨hcard_le, ?_, ?_, ?_⟩
    · -- Bound 2: `ν = 2` singular integral on `Icc a b`.
      have hsplit_sum : (N : ℝ)⁻¹ * ∑ l : Fin N,
          probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b) 2 ≤
          ((N : ℝ)⁻¹ * ∑ l : Fin N,
            probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 2) +
          ((N : ℝ)⁻¹ * ∑ l : Fin N,
            probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc b' b) 2) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hsing_split l 2 (Or.inl rfl)) (inv_nonneg.mpr hNpos.le)
      have hpref2 : (N : ℝ)⁻¹ * ∑ l : Fin N,
          probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 2 ≤
          (16 * Cconc * Cs + 4 * Cconc) * probeH N := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin N => l ∈ H4), mul_add]
        have hhit_part : (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∈ H4),
            probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 2 ≤
            16 * Cconc * Cs * probeH N := by
          have h1 : ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∈ H4),
              probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 2 ≤
              (H4.card : ℝ) * (Cs * probeLog N / R r) := by
            have hf : Finset.univ.filter (fun l : Fin N => l ∈ H4) = H4 := by ext l; simp
            rw [hf]
            calc ∑ l ∈ H4, _ ≤ ∑ _l ∈ H4, (Cs * probeLog N / R r) :=
                  Finset.sum_le_sum fun l _ => (hsing_le_single_TG l 2 (Or.inl rfl)).trans (hsingle_TG l).1
              _ = (H4.card : ℝ) * (Cs * probeLog N / R r) := by rw [Finset.sum_const, nsmul_eq_mul]
          calc (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∈ H4), _
              ≤ (N : ℝ)⁻¹ * ((16 * Cconc * (N : ℝ) * R r ^ 2 * probeH N) * (Cs * probeLog N / R r)) :=
                mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hH4_card (by positivity)))
                  (inv_nonneg.mpr hNpos.le)
            _ = 16 * Cconc * Cs * (R r * probeLog N) * probeH N := by
                field_simp [ne_of_gt hNpos, ne_of_gt hRpos]
            _ ≤ 16 * Cconc * Cs * 1 * probeH N := by gcongr
            _ = 16 * Cconc * Cs * probeH N := by ring
        have hnonhit_part : (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4),
            probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 2 ≤
            4 * Cconc * probeH N := by
          have h1 : ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4),
              probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 2 ≤
              4 * ∑ l : Fin N, probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 2 := by
            rw [Finset.mul_sum]
            calc ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4), _
                ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4),
                    (4 * probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 2) :=
                  Finset.sum_le_sum fun l hl => by
                    have h := hsing_nonhit l (Finset.mem_filter.mp hl).2 2 (Or.inl rfl)
                    norm_num at h; exact h
              _ ≤ ∑ l : Fin N, (4 * probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 2) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ => by
                    unfold probeSingularIntegral probeRawIntegral
                    exact mul_nonneg (by norm_num) (integral_nonneg fun t => inv_nonneg.mpr (sq_nonneg _))
          calc (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4), _
              ≤ 4 * ((N : ℝ)⁻¹ * ∑ l : Fin N,
                  probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 2) := by
                have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNpos.le); linarith
            _ ≤ 4 * (Cconc * probeH N) := mul_le_mul_of_nonneg_left hgoodI.1.2.1 (by norm_num)
            _ = 4 * Cconc * probeH N := by ring
        linarith
      have hC_ge : 16 * Cconc * Cs + 4 * Cconc + 1 ≤ Cwin :=
        (by linarith [hCconc] : 16 * Cconc * Cs + 4 * Cconc + 1 ≤ 16 * Cconc * Cs + 8 * Cconc + 2).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      calc (N : ℝ)⁻¹ * ∑ l : Fin N, _ ≤ (16 * Cconc * Cs + 4 * Cconc) * probeH N + probeH N := by linarith
        _ = (16 * Cconc * Cs + 4 * Cconc + 1) * probeH N := by ring
        _ ≤ Cwin * probeH N := mul_le_mul_of_nonneg_right hC_ge hhpos.le
    · -- Bound 3: `ν = 3` singular integral on `Icc a b`.
      have hsplit_sum : (N : ℝ)⁻¹ * ∑ l : Fin N,
          probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b) 3 ≤
          ((N : ℝ)⁻¹ * ∑ l : Fin N,
            probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 3) +
          ((N : ℝ)⁻¹ * ∑ l : Fin N,
            probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc b' b) 3) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hsing_split l 3 (Or.inr rfl)) (inv_nonneg.mpr hNpos.le)
      have hpref3 : (N : ℝ)⁻¹ * ∑ l : Fin N,
          probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 3 ≤
          (16 * Cconc * Cs + 8 * Cconc) * probeLog N * probeH N := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin N => l ∈ H4), mul_add]
        have hhit_part : (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∈ H4),
            probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 3 ≤
            16 * Cconc * Cs * probeLog N * probeH N := by
          have h1 : ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∈ H4),
              probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 3 ≤
              (H4.card : ℝ) * (Cs * probeLog N / R r ^ 2) := by
            have hf : Finset.univ.filter (fun l : Fin N => l ∈ H4) = H4 := by ext l; simp
            rw [hf]
            calc ∑ l ∈ H4, _ ≤ ∑ _l ∈ H4, (Cs * probeLog N / R r ^ 2) :=
                  Finset.sum_le_sum fun l _ => (hsing_le_single_TG l 3 (Or.inr rfl)).trans (hsingle_TG l).2
              _ = (H4.card : ℝ) * (Cs * probeLog N / R r ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          calc (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∈ H4), _
              ≤ (N : ℝ)⁻¹ * ((16 * Cconc * (N : ℝ) * R r ^ 2 * probeH N) * (Cs * probeLog N / R r ^ 2)) :=
                mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hH4_card (by positivity)))
                  (inv_nonneg.mpr hNpos.le)
            _ = 16 * Cconc * Cs * probeLog N * probeH N := by
                field_simp [ne_of_gt hNpos, ne_of_gt hRpos]
        have hnonhit_part : (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4),
            probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 3 ≤
            8 * Cconc * probeLog N * probeH N := by
          have h1 : ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4),
              probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 3 ≤
              8 * ∑ l : Fin N, probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 3 := by
            rw [Finset.mul_sum]
            calc ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4), _
                ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4),
                    (8 * probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 3) :=
                  Finset.sum_le_sum fun l hl => by
                    have h := hsing_nonhit l (Finset.mem_filter.mp hl).2 3 (Or.inr rfl)
                    norm_num at h; exact h
              _ ≤ ∑ l : Fin N, (8 * probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 3) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ => by
                    unfold probeSingularIntegral probeRawIntegral
                    exact mul_nonneg (by norm_num) (integral_nonneg fun t => inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) 3))
          calc (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4), _
              ≤ 8 * ((N : ℝ)⁻¹ * ∑ l : Fin N,
                  probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 3) := by
                have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNpos.le); linarith
            _ ≤ 8 * (Cconc * probeLog N * probeH N) := mul_le_mul_of_nonneg_left hgoodI.1.2.2.1 (by norm_num)
            _ = 8 * Cconc * probeLog N * probeH N := by ring
        linarith
      have hC_ge : 16 * Cconc * Cs + 8 * Cconc + 1 ≤ Cwin :=
        (by linarith : 16 * Cconc * Cs + 8 * Cconc + 1 ≤ 16 * Cconc * Cs + 8 * Cconc + 2).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      calc (N : ℝ)⁻¹ * ∑ l : Fin N, _
          ≤ (16 * Cconc * Cs + 8 * Cconc) * probeLog N * probeH N + probeLog N * probeH N := by linarith
        _ = (16 * Cconc * Cs + 8 * Cconc + 1) * (probeLog N * probeH N) := by ring
        _ ≤ Cwin * (probeLog N * probeH N) := mul_le_mul_of_nonneg_right hC_ge (mul_nonneg hLpos.le hhpos.le)
        _ = Cwin * probeLog N * probeH N := by ring
    · -- Bound 4: Signed field integral on `Icc a b`.
      -- Split `Icc a b` into `Icc a b'` + `Icc b' b` (the tail `Icc b' b` is already bounded by `htailF`).
      have hfield_split : ∀ (X₀ X₀' : ℝ → R3) (u m₀ v : ℝ),
          u ≤ m₀ → m₀ ≤ v → Icc u v ⊆ Icc 0 B.T →
          ContinuousOn X₀ (Icc u v) → ContinuousOn X₀' (Icc u v) →
          ∀ l : Fin N,
            probeFieldIntegral X₀ X₀' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v) =
              probeFieldIntegral X₀ X₀' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u m₀) +
              probeFieldIntegral X₀ X₀' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc m₀ v) := by
        intro X₀ X₀' u m₀ v hum hmv huvT hX₀ hX₀' l
        let Sc : Set ℝ := {t | probeD (R r) X₀' (fun t => S.U l t ω) t ≤ probeR X₀ (fun t => S.Y l t ω) t}
        have hunion : Icc u v ∩ Sc = (Icc u m₀ ∩ Sc) ∪ (Ioc m₀ v ∩ Sc) := by
          ext t; simp only [mem_inter_iff, mem_union, mem_Icc, mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hs⟩
            by_cases h : t ≤ m₀
            · exact Or.inl ⟨⟨h1, h⟩, hs⟩
            · exact Or.inr ⟨⟨lt_of_not_ge h, h2⟩, hs⟩
          · rintro (⟨⟨h1, h2⟩, hs⟩ | ⟨⟨h1, h2⟩, hs⟩)
            · exact ⟨⟨h1, h2.trans hmv⟩, hs⟩
            · exact ⟨⟨hum.trans h1.le, h2⟩, hs⟩
        have hdisj : Disjoint (Icc u m₀ ∩ Sc) (Ioc m₀ v ∩ Sc) := by
          rw [Set.disjoint_left]; rintro t ⟨⟨_, h1⟩, _⟩ ⟨⟨h2, _⟩, _⟩; linarith
        have hIoc_ae : (Ioc m₀ v ∩ Sc : Set ℝ) =ᵐ[volume] (Icc m₀ v ∩ Sc : Set ℝ) := by
          rw [MeasureTheory.ae_eq_set]
          refine ⟨?_, ?_⟩
          · have hemp : (Ioc m₀ v ∩ Sc) \ (Icc m₀ v ∩ Sc) = ∅ := by
              ext t
              simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc,
                Set.mem_empty_iff_false, iff_false]
              rintro ⟨⟨⟨h1, h2⟩, hs⟩, hnot⟩
              exact hnot ⟨⟨h1.le, h2⟩, hs⟩
            rw [hemp, measure_empty]
          · refine measure_mono_null (fun t ht => ?_) (measure_singleton m₀)
            simp only [mem_diff, mem_inter_iff, mem_Icc, mem_Ioc, mem_singleton_iff] at ht ⊢
            by_contra hne
            exact ht.2 ⟨⟨lt_of_le_of_ne ht.1.1.1 (Ne.symm hne), ht.1.1.2⟩, ht.1.2⟩
        have hd_ge : ∀ t, R r ≤ probeD (R r) X₀' (fun t => S.U l t ω) t := by
          intro t; unfold probeD probeB
          exact (le_div_iff₀ (lt_min one_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hRpos) (le_max_left _ _)))).mpr
            (by nlinarith [min_le_left (1 : ℝ) (max (Real.sqrt (R r)) ‖X₀' t - S.U l t ω‖)])
        have hmeas_sub : ∀ p q : ℝ, u ≤ p → p ≤ q → q ≤ v → MeasurableSet (Icc p q ∩ Sc) := by
          intro p q hup hpq hqv
          have hY := (S.continuousOn_Y l ω).mono ((Icc_subset_Icc hup hqv).trans huvT)
          have hU := (S.continuousOn_U l ω).mono ((Icc_subset_Icc hup hqv).trans huvT)
          have hr_e := (continuousOn_probeR (hX₀.mono (Icc_subset_Icc hup hqv)) hY).measurable_piecewise
            (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
          have hd_e := (continuousOn_probeD hRpos (hX₀'.mono (Icc_subset_Icc hup hqv)) hU).measurable_piecewise
            (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
          have heq : Icc p q ∩ Sc = Icc p q ∩ {t | (Icc p q).piecewise (probeD (R r) X₀' (fun t => S.U l t ω)) (fun _ => 0) t ≤
              (Icc p q).piecewise (probeR X₀ (fun t => S.Y l t ω)) (fun _ => 0) t} := by
            ext t; by_cases ht : t ∈ Icc p q <;> simp [Sc, ht]
          rw [heq]; exact measurableSet_Icc.inter (measurableSet_le hd_e hr_e)
        have hint_sub : ∀ p q : ℝ, u ≤ p → p ≤ q → q ≤ v →
            IntegrableOn (fun t => coulombK (X₀ t - S.Y l t ω)) (Icc p q ∩ Sc) volume := by
          intro p q hup hpq hqv
          have hY := (S.continuousOn_Y l ω).mono ((Icc_subset_Icc hup hqv).trans huvT)
          have hcont : ContinuousOn (fun t => coulombK (X₀ t - S.Y l t ω)) (Icc p q ∩ Sc) := by
            unfold coulombK
            have hdiff : ContinuousOn (fun t => X₀ t - S.Y l t ω) (Icc p q ∩ Sc) :=
              ((hX₀.mono (Icc_subset_Icc hup hqv)).sub hY).mono Set.inter_subset_left
            refine ((hdiff.norm.pow 3).inv₀ fun t ht => ?_).smul (M := ℝ) hdiff
            exact pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le hRpos ((hd_ge t).trans ht.2)))
          refine IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top)
            (hcont.aestronglyMeasurable (hmeas_sub p q hup hpq hqv)) ((R r ^ 2)⁻¹) ?_
          filter_upwards [ae_restrict_mem (hmeas_sub p q hup hpq hqv)] with t ht
          have hpos : 0 < ‖X₀ t - S.Y l t ω‖ := lt_of_lt_of_le hRpos ((hd_ge t).trans ht.2)
          have hK : ‖coulombK (X₀ t - S.Y l t ω)‖ = (‖X₀ t - S.Y l t ω‖ ^ 2)⁻¹ := by
            unfold coulombK; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hpos 3))]
            field_simp [ne_of_gt hpos]
          rw [hK]
          exact inv_anti₀ (pow_pos hRpos 2) (pow_le_pow_left₀ hRpos.le ((hd_ge t).trans ht.2) 2)
        have hmeas_Ioc : MeasurableSet (Ioc m₀ v ∩ Sc) := by
          have heq : Ioc m₀ v ∩ Sc = (Icc m₀ v ∩ Sc) \ {m₀} := by
            ext t; simp only [mem_inter_iff, mem_Ioc, mem_diff, mem_Icc, mem_singleton_iff]
            constructor
            · rintro ⟨⟨h1, h2⟩, hs⟩; exact ⟨⟨⟨h1.le, h2⟩, hs⟩, ne_of_gt h1⟩
            · rintro ⟨⟨⟨h1, h2⟩, hs⟩, hne⟩; exact ⟨⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩, hs⟩
          rw [heq]; exact (hmeas_sub m₀ v hum hmv le_rfl).diff (measurableSet_singleton m₀)
        unfold probeFieldIntegral
        rw [hunion, setIntegral_union hdisj hmeas_Ioc (hint_sub u m₀ le_rfl hum hmv)
          ((hint_sub m₀ v hum hmv le_rfl).congr_set_ae hIoc_ae),
          setIntegral_congr_set hIoc_ae]
      -- Also split `∫_{Icc a b} B.E t (X t)` into `Icc a b'` + `Icc b' b`.
      have hE_split : ∀ (X₀ : ℝ → R3) (u m₀ v : ℝ),
          u ≤ m₀ → m₀ ≤ v → Icc u v ⊆ Icc 0 B.T → ContinuousOn X₀ (Icc u v) →
          ∫ t in Icc u v, B.E t (X₀ t) ∂volume =
            (∫ t in Icc u m₀, B.E t (X₀ t) ∂volume) + ∫ t in Icc m₀ v, B.E t (X₀ t) ∂volume := by
        intro X₀ u m₀ v hum hmv huvT hX₀
        have hEcont : ContinuousOn (fun t => B.E t (X₀ t)) (Icc u v) :=
          B.hE_cont.comp (continuousOn_id.prodMk hX₀) (fun t ht => ⟨huvT ht, trivial⟩)
        rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (hum.trans hmv),
          ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hum,
          ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hmv]
        exact (intervalIntegral.integral_add_adjacent_intervals
          ((hEcont.mono (Icc_subset_Icc le_rfl hmv)).intervalIntegrable_of_Icc hum)
          ((hEcont.mono (Icc_subset_Icc hum le_rfl)).intervalIntegrable_of_Icc hmv)).symm
      -- Split total error on `Icc a b` into prefix `Icc a b'` + tail `Icc b' b`.
      have htot_split :
          (N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b)) -
            ∫ t in Icc a b, B.E t (TG.x i t) ∂volume =
          ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) -
            ∫ t in Icc a b', B.E t (TG.x i t) ∂volume) +
          ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc b' b)) -
            ∫ t in Icc b' b, B.E t (TG.x i t) ∂volume) := by
        have hsum : ∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b) =
            (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) +
            (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc b' b)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ => hfield_split (TG.x i) (TG.v i) a b' b hab' hb'b hsubT hX_cont hX'_cont l
        rw [hsum, smul_add, hE_split (TG.x i) a b' b hab' hb'b hsubT hX_cont]
        abel
      -- Now bound the prefix `Icc a b'` by comparing against `(Xs, Xs')` on `Jg = Icc t_ka t_kb`.
      have hJg_sub_s' : Jg ⊆ Icc 0 s' := Icc_subset_Icc (by unfold timeGridPoint timeGridStep; positivity)
        (by
          unfold s' timeGridPoint
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkbj) (by unfold timeGridStep; positivity))
      have hJg_sub_T : Jg ⊆ Icc 0 B.T := hJg_sub_s'.trans (Icc_subset_Icc_right hjT)
      have hXs_Jg_cont : ContinuousOn Xs Jg := hRep_X_cont.mono hJg_sub_s'
      have hXs'_Jg_cont : ContinuousOn Xs' Jg := hRep_X'_cont.mono hJg_sub_s'
      -- Step A: Compare `Xs` on `Icc a b'` with `Xs` on `Jg` (the two end slivers `[t_ka, a]` and `[b', t_kb]` each have length ≤ `N⁻²⁰`).
      have hsliver_Xs :
          ‖((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) -
              ∫ t in Icc a b', B.E t (Xs t) ∂volume) -
            ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg) -
              ∫ t in Jg, B.E t (Xs t) ∂volume)‖ ≤
            R r * probeLog N * probeH N := by
        have hka_b' : timeGridPoint N ka ≤ b' := hka_le.trans hab'
        have hsum_Jg : ∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg =
            (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc (timeGridPoint N ka) a)) +
            (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) +
            (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc b' (timeGridPoint N kb))) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hfield_split Xs Xs' (timeGridPoint N ka) b' (timeGridPoint N kb) hka_b' hkb_ge hJg_sub_T hXs_Jg_cont hXs'_Jg_cont l,
            hfield_split Xs Xs' (timeGridPoint N ka) a b' hka_le hab'
              ((Icc_subset_Icc le_rfl hkb_ge).trans hJg_sub_T)
              (hXs_Jg_cont.mono (Icc_subset_Icc le_rfl hkb_ge))
              (hXs'_Jg_cont.mono (Icc_subset_Icc le_rfl hkb_ge)) l]
        have hE_Jg : ∫ t in Jg, B.E t (Xs t) ∂volume =
            (∫ t in Icc (timeGridPoint N ka) a, B.E t (Xs t) ∂volume) +
            (∫ t in Icc a b', B.E t (Xs t) ∂volume) +
            (∫ t in Icc b' (timeGridPoint N kb), B.E t (Xs t) ∂volume) := by
          rw [hE_split Xs (timeGridPoint N ka) b' (timeGridPoint N kb) hka_b' hkb_ge hJg_sub_T hXs_Jg_cont,
            hE_split Xs (timeGridPoint N ka) a b' hka_le hab'
              ((Icc_subset_Icc le_rfl hkb_ge).trans hJg_sub_T)
              (hXs_Jg_cont.mono (Icc_subset_Icc le_rfl hkb_ge))]
        have hdiff_eq :
            ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) -
              ∫ t in Icc a b', B.E t (Xs t) ∂volume) -
            ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg) -
              ∫ t in Jg, B.E t (Xs t) ∂volume) =
            -((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc (timeGridPoint N ka) a)) -
              ∫ t in Icc (timeGridPoint N ka) a, B.E t (Xs t) ∂volume) -
            ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc b' (timeGridPoint N kb))) -
              ∫ t in Icc b' (timeGridPoint N kb), B.E t (Xs t) ∂volume) := by
          rw [hsum_Jg, hE_Jg, smul_add, smul_add]; abel
        have hbd_sliver : ∀ u v : ℝ, timeGridPoint N ka ≤ u → u ≤ v → v ≤ timeGridPoint N kb →
            ‖(N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v)) -
              ∫ t in Icc u v, B.E t (Xs t) ∂volume‖ ≤ (v - u) * ((R r ^ 2)⁻¹ + B.Emax) := by
          intro u v hku huv hvk
          have huv_Jg : Icc u v ⊆ Jg := Icc_subset_Icc hku hvk
          have h1 : ‖(N : ℝ)⁻¹ • ∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v)‖ ≤
              (v - u) * (R r ^ 2)⁻¹ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
            calc (N : ℝ)⁻¹ * ‖∑ l : Fin N, _‖
                ≤ (N : ℝ)⁻¹ * ∑ l : Fin N, ‖probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v)‖ :=
                  mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
              _ ≤ (N : ℝ)⁻¹ * ∑ _l : Fin N, ((v - u) * (R r ^ 2)⁻¹) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ =>
                    (probe_trivial_integral_bounds B hRpos huv (hXs_Jg_cont.mono huv_Jg) (hXs'_Jg_cont.mono huv_Jg)
                      ((S.continuousOn_Y l ω).mono (huv_Jg.trans hJg_sub_T))
                      ((S.continuousOn_U l ω).mono (huv_Jg.trans hJg_sub_T))).2.2)
                    (inv_nonneg.mpr hNpos.le)
              _ = (v - u) * (R r ^ 2)⁻¹ := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hNpos), one_mul]
          have hE : ‖∫ t in Icc u v, B.E t (Xs t) ∂volume‖ ≤ (v - u) * B.Emax := by
            have hEcont : ContinuousOn (fun t => B.E t (Xs t)) (Icc u v) :=
              B.hE_cont.comp (continuousOn_id.prodMk (hXs_Jg_cont.mono huv_Jg)) (fun t ht => ⟨hJg_sub_T (huv_Jg ht), trivial⟩)
            calc ‖∫ t in Icc u v, B.E t (Xs t) ∂volume‖
                ≤ ∫ t in Icc u v, ‖B.E t (Xs t)‖ ∂volume := norm_integral_le_integral_norm _
              _ ≤ ∫ _t in Icc u v, B.Emax ∂volume :=
                  setIntegral_mono_on (hEcont.integrableOn_compact isCompact_Icc).norm
                    (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
                    (fun t ht => B.hE_bound t (hJg_sub_T (huv_Jg ht)) _)
              _ = (v - u) * B.Emax := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                    ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]
          calc ‖_ - _‖ ≤ ‖(N : ℝ)⁻¹ • ∑ l : Fin N, _‖ + ‖∫ t in Icc u v, B.E t (Xs t) ∂volume‖ := norm_sub_le _ _
            _ ≤ (v - u) * (R r ^ 2)⁻¹ + (v - u) * B.Emax := add_le_add h1 hE
            _ = (v - u) * ((R r ^ 2)⁻¹ + B.Emax) := by ring
        rw [hdiff_eq]
        have hlen_sum : (a - timeGridPoint N ka) + (timeGridPoint N kb - b') ≤ 2 * timeGridStep N := by linarith
        have h1 := hbd_sliver (timeGridPoint N ka) a le_rfl hka_le (hab'.trans hkb_ge)
        have h2 := hbd_sliver b' (timeGridPoint N kb) hka_b' hkb_ge le_rfl
        have h3 : ‖-((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc (timeGridPoint N ka) a)) -
              ∫ t in Icc (timeGridPoint N ka) a, B.E t (Xs t) ∂volume) -
            ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc b' (timeGridPoint N kb))) -
              ∫ t in Icc b' (timeGridPoint N kb), B.E t (Xs t) ∂volume)‖ ≤
            ((a - timeGridPoint N ka) + (timeGridPoint N kb - b')) * ((R r ^ 2)⁻¹ + B.Emax) := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_neg]
          linarith [h1, h2]
        have h4 : ((a - timeGridPoint N ka) + (timeGridPoint N kb - b')) * ((R r ^ 2)⁻¹ + B.Emax) ≤
            2 * timeGridStep N * ((R r ^ 3)⁻¹ + (R r ^ 2)⁻¹ + B.Emax) :=
          mul_le_mul hlen_sum (by linarith [inv_nonneg.mpr (pow_nonneg hRpos.le 3)])
            (by positivity) (by unfold timeGridStep; positivity)
        have hRh : R r * probeH N ≤ R r * probeLog N * probeH N := by
          have := mul_le_mul_of_nonneg_left hL1 (mul_nonneg hRpos.le hhpos.le); linarith
        exact h3.trans (h4.trans (hsliver_R.trans hRh))
      -- Step B: Compare `∫_{Icc a b'} B.E t (X t)` with `∫_{Icc a b'} B.E t (Xs t)`.
      have hE_diff : ‖(∫ t in Icc a b', B.E t (TG.x i t) ∂volume) -
            (∫ t in Icc a b', B.E t (Xs t) ∂volume)‖ ≤ B.L0 * R r * probeLog N * probeH N := by
        have hE1 : ContinuousOn (fun t => B.E t (TG.x i t)) (Icc a b') :=
          B.hE_cont.comp (continuousOn_id.prodMk (hX_cont.mono (Icc_subset_Icc le_rfl hb'b)))
            (fun t ht => ⟨hsubT (Icc_subset_Icc le_rfl hb'b ht), trivial⟩)
        have hE2 : ContinuousOn (fun t => B.E t (Xs t)) (Icc a b') :=
          B.hE_cont.comp (continuousOn_id.prodMk (hXs_Jg_cont.mono (Icc_subset_Icc hka_le hkb_ge)))
            (fun t ht => ⟨hsubT (Icc_subset_Icc le_rfl hb'b ht), trivial⟩)
        rw [← integral_sub (hE1.integrableOn_compact isCompact_Icc) (hE2.integrableOn_compact isCompact_Icc)]
        calc ‖∫ t in Icc a b', (B.E t (TG.x i t) - B.E t (Xs t)) ∂volume‖
            ≤ ∫ t in Icc a b', ‖B.E t (TG.x i t) - B.E t (Xs t)‖ ∂volume := norm_integral_le_integral_norm _
          _ ≤ ∫ _t in Icc a b', (B.L0 * (R r / 10)) ∂volume := by
              refine setIntegral_mono_on ((hE1.sub hE2).integrableOn_compact isCompact_Icc).norm
                (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun t ht => ?_
              have ht_s' : t ∈ Icc 0 s' := ⟨ha0.trans ht.1, ht.2.trans hb's'⟩
              exact (B.hE_lip t ⟨ht_s'.1, ht_s'.2.trans hjT⟩ _ _).trans
                (mul_le_mul_of_nonneg_left (hqx_i t ht_s') B.hL0)
          _ = (b' - a) * (B.L0 * (R r / 10)) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                ENNReal.toReal_ofReal (sub_nonneg.mpr hab')]
          _ ≤ probeH N * (B.L0 * R r) := by
              have hL0_nn : 0 ≤ B.L0 := B.hL0
              have h1 : b' - a ≤ probeH N := by linarith
              have h2 : B.L0 * (R r / 10) ≤ B.L0 * R r := by nlinarith [B.hL0]
              exact mul_le_mul h1 h2 (by positivity) hhpos.le
          _ ≤ B.L0 * R r * probeLog N * probeH N := by
              have hL0_nn : 0 ≤ B.L0 := B.hL0
              have := mul_le_mul_of_nonneg_left hL1 (by positivity : 0 ≤ B.L0 * R r * probeH N)
              linarith
      -- Step C: Compare `N⁻¹ • ∑ probeFieldIntegral X` with `N⁻¹ • ∑ probeFieldIntegral Xs` on `Icc a b'`.
      have hF_diff : ‖(N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i)
              (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) -
            (N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs'
              (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b'))‖ ≤
          (32 * Cconc * Cs + 4 * Cconc) * R r * probeLog N * probeH N := by
        rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
        have hsum_le : ‖∑ l : Fin N, (probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') -
              probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b'))‖ ≤
            ∑ l : Fin N, ‖probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') -
              probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')‖ :=
          norm_sum_le _ _
        refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)).trans ?_
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin N => l ∈ H4), mul_add]
        -- Hit particles `l ∈ H4`: each has norm ≤ `2 * Cs * L / R`.
        have hhit_F : (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∈ H4),
            ‖probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') -
              probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')‖ ≤
            32 * Cconc * Cs * R r * probeLog N * probeH N := by
          have hnorm_K : ∀ y : R3, ‖coulombK y‖ = (‖y‖ ^ 2)⁻¹ := by
            intro y; by_cases hy : y = 0
            · subst hy; simp [coulombK]
            · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
              unfold coulombK; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hpos 3))]
              field_simp [ne_of_gt hpos]
          have hsingle_Rep_le : ∀ l : Fin N,
              probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 2 ≤
                Cs * probeLog N / R r := by
            intro l
            have hY_s' : ContinuousOn (fun t => S.Y l t ω) (Icc 0 s') := (S.continuousOn_Y l ω).mono (Icc_subset_Icc_right hjT)
            have hU_s' : ContinuousOn (fun t => S.U l t ω) (Icc 0 s') := (S.continuousOn_U l ω).mono (Icc_subset_Icc_right hjT)
            have hd_ge : ∀ t, R r / 2 ≤ probeD (R r) Xs' (fun t => S.U l t ω) t / 2 := by
              intro t; have h1 : R r ≤ probeD (R r) Xs' (fun t => S.U l t ω) t := by
                unfold probeD probeB
                exact (le_div_iff₀ (lt_min one_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hRpos) (le_max_left _ _)))).mpr
                  (by nlinarith [min_le_left (1 : ℝ) (max (Real.sqrt (R r)) ‖Xs' t - S.U l t ω‖)])
              linarith
            have hmeas_dom : MeasurableSet (probeSingleDomain Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) s') := by
              unfold probeSingleDomain
              have hr_e := (continuousOn_probeR hRep_X_cont hY_s').measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
              have hd_e := ((continuousOn_probeD hRpos hRep_X'_cont hU_s').div_const 2).measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
              have heq : Icc 0 s' ∩ {t | probeD (R r) Xs' (fun t => S.U l t ω) t / 2 ≤ probeR Xs (fun t => S.Y l t ω) t} =
                  Icc 0 s' ∩ {t | (Icc 0 s').piecewise (fun t => probeD (R r) Xs' (fun t => S.U l t ω) t / 2) (fun _ => 0) t ≤
                    (Icc 0 s').piecewise (probeR Xs (fun t => S.Y l t ω)) (fun _ => 0) t} := by
                ext t; by_cases ht : t ∈ Icc 0 s' <;> simp [ht]
              rw [heq]; exact measurableSet_Icc.inter (measurableSet_le hd_e hr_e)
            have hint_dom : IntegrableOn (fun t => (probeR Xs (fun t => S.Y l t ω) t ^ 2)⁻¹)
                (probeSingleDomain Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) s') volume := by
              have hcont : ContinuousOn (fun t => (probeR Xs (fun t => S.Y l t ω) t ^ 2)⁻¹)
                  (probeSingleDomain Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) s') :=
                (((continuousOn_probeR hRep_X_cont hY_s').mono Set.inter_subset_left).pow 2).inv₀ fun t ht =>
                  pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le (by positivity : 0 < R r / 2) ((hd_ge t).trans ht.2)))
              refine IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top)
                (hcont.aestronglyMeasurable hmeas_dom) (((R r / 2) ^ 2)⁻¹) ?_
              filter_upwards [ae_restrict_mem hmeas_dom] with t ht
              rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
              exact inv_anti₀ (pow_pos (by positivity) 2) (pow_le_pow_left₀ (by positivity) ((hd_ge t).trans ht.2) 2)
            refine (setIntegral_mono_set hint_dom
              (Filter.Eventually.of_forall fun t => inv_nonneg.mpr (sq_nonneg _))
              (Filter.Eventually.of_forall fun t (ht : t ∈ Icc a b' ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤ probeR Xs (fun u => S.Y l u ω) t}) =>
                ⟨⟨ha0.trans ht.1.1, ht.1.2.trans hb's'⟩,
                  (half_le_self (probeD_pos hRpos Xs' (fun t => S.U l t ω) t).le).trans ht.2⟩)).trans (hsingle_Rep l).1
          have h1 : ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∈ H4),
              ‖probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') -
                probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')‖ ≤
              (H4.card : ℝ) * (2 * Cs * probeLog N / R r) := by
            have hf : Finset.univ.filter (fun l : Fin N => l ∈ H4) = H4 := by ext l; simp
            rw [hf]
            calc ∑ l ∈ H4, _ ≤ ∑ _l ∈ H4, (2 * Cs * probeLog N / R r) := by
                  refine Finset.sum_le_sum fun l _ => ?_
                  have hF1 : ‖probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')‖ ≤
                      Cs * probeLog N / R r := by
                    calc ‖probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')‖
                        ≤ probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 2 := by
                          calc _ ≤ ∫ t in _, ‖coulombK (TG.x i t - S.Y l t ω)‖ ∂volume := norm_integral_le_integral_norm _
                            _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun t => by dsimp only; rw [hnorm_K]; rfl)
                      _ ≤ Cs * probeLog N / R r := (hsing_le_single_TG l 2 (Or.inl rfl)).trans (hsingle_TG l).1
                  have hF2 : ‖probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')‖ ≤
                      Cs * probeLog N / R r := by
                    calc ‖probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')‖
                        ≤ probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 2 := by
                          calc _ ≤ ∫ t in _, ‖coulombK (Xs t - S.Y l t ω)‖ ∂volume := norm_integral_le_integral_norm _
                            _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun t => by dsimp only; rw [hnorm_K]; rfl)
                      _ ≤ Cs * probeLog N / R r := hsingle_Rep_le l
                  calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
                    _ ≤ Cs * probeLog N / R r + Cs * probeLog N / R r := add_le_add hF1 hF2
                    _ = 2 * Cs * probeLog N / R r := by ring
              _ = (H4.card : ℝ) * (2 * Cs * probeLog N / R r) := by rw [Finset.sum_const, nsmul_eq_mul]
          calc (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∈ H4), _
              ≤ (N : ℝ)⁻¹ * ((16 * Cconc * (N : ℝ) * R r ^ 2 * probeH N) * (2 * Cs * probeLog N / R r)) :=
                mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hH4_card (by positivity)))
                  (inv_nonneg.mpr hNpos.le)
            _ = 32 * Cconc * Cs * R r * probeLog N * probeH N := by
                field_simp [ne_of_gt hNpos, ne_of_gt hRpos]; ring
        -- Non-hit particles `l ∉ H4`: cutoff sets are both `Icc a b'`, apply `probe_norm_coulombK_sub_le_of_ge`.
        have hnonhit_F : (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4),
            ‖probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') -
              probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')‖ ≤
            4 * Cconc * R r * probeLog N * probeH N := by
          have hterm : ∀ l : Fin N, l ∉ H4 →
              ‖probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') -
                probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')‖ ≤
              4 * R r * probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 3 := by
            intro l hl
            have hdomX : Icc a b' ∩ {t | probeD (R r) (TG.v i) (fun u => S.U l u ω) t ≤
                  probeR (TG.x i) (fun u => S.Y l u ω) t} = Icc a b' :=
              Set.inter_eq_left.mpr fun t ht => (hnonhit_geom l hl t ht).1
            have hdomXs : Icc a b' ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤
                  probeR Xs (fun u => S.Y l u ω) t} = Icc a b' :=
              Set.inter_eq_left.mpr fun t ht => (hnonhit_geom l hl t ht).2.1
            have hdomXs_Jg : Icc a b' ⊆ Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤
                  probeR Xs (fun u => S.Y l u ω) t} := fun t ht =>
              ⟨⟨hka_le.trans ht.1, ht.2.trans hkb_ge⟩, (hnonhit_geom l hl t ht).2.1⟩
            have hY_ab' : ContinuousOn (fun t => S.Y l t ω) (Icc a b') :=
              (S.continuousOn_Y l ω).mono ((Icc_subset_Icc le_rfl hb'b).trans hsubT)
            have hK1 : ContinuousOn (fun t => coulombK (TG.x i t - S.Y l t ω)) (Icc a b') := by
              unfold coulombK
              have hd := (hX_cont.mono (Icc_subset_Icc le_rfl hb'b)).sub hY_ab'
              refine ((hd.norm.pow 3).inv₀ fun t ht => ?_).smul (M := ℝ) hd
              have hpos := (hnonhit_geom l hl t ht).2.2.2
              exact pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le (by positivity) (hnonhit_geom l hl t ht).2.2.1))
            have hK2 : ContinuousOn (fun t => coulombK (Xs t - S.Y l t ω)) (Icc a b') := by
              unfold coulombK
              have hd := (hXs_Jg_cont.mono (Icc_subset_Icc hka_le hkb_ge)).sub hY_ab'
              refine ((hd.norm.pow 3).inv₀ fun t ht => ?_).smul (M := ℝ) hd
              exact pow_ne_zero 3 (ne_of_gt (hnonhit_geom l hl t ht).2.2.2)
            have hY_Jg : ContinuousOn (fun t => S.Y l t ω) Jg := (S.continuousOn_Y l ω).mono hJg_sub_T
            have hU_Jg : ContinuousOn (fun t => S.U l t ω) Jg := (S.continuousOn_U l ω).mono hJg_sub_T
            have hd_star_ge : ∀ t, R r ≤ probeD (R r) Xs' (fun u => S.U l u ω) t := by
              intro t; unfold probeD probeB
              exact (le_div_iff₀ (lt_min one_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hRpos) (le_max_left _ _)))).mpr
                (by nlinarith [min_le_left (1 : ℝ) (max (Real.sqrt (R r)) ‖Xs' t - S.U l t ω‖)])
            have hmeas_Jg : MeasurableSet (Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤
                  probeR Xs (fun u => S.Y l u ω) t}) := by
              have hr_e := (continuousOn_probeR hXs_Jg_cont hY_Jg).measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
              have hd_e := (continuousOn_probeD hRpos hXs'_Jg_cont hU_Jg).measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
              have heq : Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤ probeR Xs (fun u => S.Y l u ω) t} =
                  Jg ∩ {t | Jg.piecewise (probeD (R r) Xs' (fun u => S.U l u ω)) (fun _ => 0) t ≤
                    Jg.piecewise (probeR Xs (fun u => S.Y l u ω)) (fun _ => 0) t} := by
                ext t; by_cases ht : t ∈ Jg <;> simp [ht]
              rw [heq]; exact measurableSet_Icc.inter (measurableSet_le hd_e hr_e)
            have hint_Jg : IntegrableOn (fun t => (probeR Xs (fun u => S.Y l u ω) t ^ 3)⁻¹)
                (Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤ probeR Xs (fun u => S.Y l u ω) t}) volume := by
              have hcont : ContinuousOn (fun t => (probeR Xs (fun u => S.Y l u ω) t ^ 3)⁻¹)
                  (Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤ probeR Xs (fun u => S.Y l u ω) t}) :=
                (((continuousOn_probeR hXs_Jg_cont hY_Jg).mono Set.inter_subset_left).pow 3).inv₀ fun t ht =>
                  pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le hRpos ((hd_star_ge t).trans ht.2)))
              refine IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top)
                (hcont.aestronglyMeasurable hmeas_Jg) ((R r ^ 3)⁻¹) ?_
              filter_upwards [ae_restrict_mem hmeas_Jg] with t ht
              rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) 3))]
              exact inv_anti₀ (pow_pos hRpos 3) (pow_le_pow_left₀ hRpos.le ((hd_star_ge t).trans ht.2) 3)
            unfold probeFieldIntegral probeSingularIntegral probeRawIntegral
            rw [hdomX, hdomXs, ← integral_sub (hK1.integrableOn_compact isCompact_Icc) (hK2.integrableOn_compact isCompact_Icc)]
            calc ‖∫ t in Icc a b', (coulombK (TG.x i t - S.Y l t ω) - coulombK (Xs t - S.Y l t ω)) ∂volume‖
                ≤ ∫ t in Icc a b', ‖coulombK (TG.x i t - S.Y l t ω) - coulombK (Xs t - S.Y l t ω)‖ ∂volume :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ t in Icc a b', (4 * R r * (probeR Xs (fun u => S.Y l u ω) t ^ 3)⁻¹) ∂volume := by
                  refine setIntegral_mono_on ((hK1.sub hK2).integrableOn_compact isCompact_Icc).norm
                    ((hint_Jg.mono_set hdomXs_Jg).const_mul (4 * R r)) measurableSet_Icc fun t ht => ?_
                  have hpos := (hnonhit_geom l hl t ht).2.2.2
                  have hge := (hnonhit_geom l hl t ht).2.2.1
                  have hsec := probe_norm_coulombK_sub_le_of_ge (ρ := probeR Xs (fun u => S.Y l u ω) t / 2)
                    (by positivity) hge (half_le_self hpos.le)
                  have hsub_eq : (TG.x i t - S.Y l t ω) - (Xs t - S.Y l t ω) = TG.x i t - Xs t := by abel
                  rw [hsub_eq] at hsec
                  have ht_s' : t ∈ Icc 0 s' := ⟨ha0.trans ht.1, ht.2.trans hb's'⟩
                  calc ‖coulombK (TG.x i t - S.Y l t ω) - coulombK (Xs t - S.Y l t ω)‖
                      ≤ (4 / (probeR Xs (fun u => S.Y l u ω) t / 2) ^ 3) * (R r / 10) :=
                        hsec.trans (mul_le_mul_of_nonneg_left (hqx_i t ht_s') (by positivity))
                    _ = (32 / 10) * R r * (probeR Xs (fun u => S.Y l u ω) t ^ 3)⁻¹ := by
                        field_simp [ne_of_gt hpos]; ring
                    _ ≤ 4 * R r * (probeR Xs (fun u => S.Y l u ω) t ^ 3)⁻¹ := by
                        have : 0 ≤ R r * (probeR Xs (fun u => S.Y l u ω) t ^ 3)⁻¹ := by positivity
                        nlinarith
              _ = 4 * R r * ∫ t in Icc a b', (probeR Xs (fun u => S.Y l u ω) t ^ 3)⁻¹ ∂volume :=
                  integral_const_mul _ _
              _ ≤ 4 * R r * ∫ t in Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤
                    probeR Xs (fun u => S.Y l u ω) t}, (probeR Xs (fun u => S.Y l u ω) t ^ 3)⁻¹ ∂volume :=
                  mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_Jg
                    (Filter.Eventually.of_forall fun t => inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) 3))
                    (Filter.Eventually.of_forall hdomXs_Jg)) (by positivity)
          have h1 : ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4),
              ‖probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') -
                probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')‖ ≤
              4 * R r * ∑ l : Fin N, probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 3 := by
            rw [Finset.mul_sum]
            calc ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4), _
                ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4),
                    (4 * R r * probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 3) :=
                  Finset.sum_le_sum fun l hl => hterm l (Finset.mem_filter.mp hl).2
              _ ≤ ∑ l : Fin N, (4 * R r * probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 3) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ => by
                    unfold probeSingularIntegral probeRawIntegral
                    exact mul_nonneg (by positivity) (integral_nonneg fun t => inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) 3))
          calc (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4), _
              ≤ 4 * R r * ((N : ℝ)⁻¹ * ∑ l : Fin N,
                  probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 3) := by
                have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNpos.le); linarith
            _ ≤ 4 * R r * (Cconc * probeLog N * probeH N) := mul_le_mul_of_nonneg_left hgoodI.1.2.2.1 (by positivity)
            _ = 4 * Cconc * R r * probeLog N * probeH N := by ring
        linarith
      -- Assemble the prefix + tail signed field bound!
      have hpref_F :
          ‖(N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) -
            ∫ t in Icc a b', B.E t (TG.x i t) ∂volume‖ ≤
          (32 * Cconc * Cs + 5 * Cconc + B.L0 + 1) * R r * probeLog N * probeH N := by
        let vF : R3 := (N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) -
          (N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b'))
        let vE : R3 := (∫ t in Icc a b', B.E t (TG.x i t) ∂volume) - (∫ t in Icc a b', B.E t (Xs t) ∂volume)
        let vS : R3 := ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) -
            ∫ t in Icc a b', B.E t (Xs t) ∂volume) -
          ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg) -
            ∫ t in Jg, B.E t (Xs t) ∂volume)
        let vG : R3 := (N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg) -
          ∫ t in Jg, B.E t (Xs t) ∂volume
        have hdecomp :
            ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) -
              ∫ t in Icc a b', B.E t (TG.x i t) ∂volume) = ((vF - vE) + vS) + vG := by
          dsimp only [vF, vE, vS, vG]; abel
        rw [hdecomp]
        have ht1 : ‖((vF - vE) + vS) + vG‖ ≤ ‖(vF - vE) + vS‖ + ‖vG‖ := norm_add_le _ _
        have ht2 : ‖(vF - vE) + vS‖ ≤ ‖vF - vE‖ + ‖vS‖ := norm_add_le _ _
        have ht3 : ‖vF - vE‖ ≤ ‖vF‖ + ‖vE‖ := norm_sub_le _ _
        have hvF : ‖vF‖ ≤ (32 * Cconc * Cs + 4 * Cconc) * R r * probeLog N * probeH N := hF_diff
        have hvE : ‖vE‖ ≤ B.L0 * R r * probeLog N * probeH N := hE_diff
        have hvS : ‖vS‖ ≤ R r * probeLog N * probeH N := hsliver_Xs
        have hvG : ‖vG‖ ≤ Cconc * R r * probeLog N * probeH N := hgoodI.1.2.2.2
        linarith
      have hC_ge : 32 * Cconc * Cs + 5 * Cconc + B.L0 + 2 ≤ Cwin :=
        (by linarith : 32 * Cconc * Cs + 5 * Cconc + B.L0 + 2 ≤ 32 * Cconc * Cs + 5 * Cconc + B.L0 + 3).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      rw [htot_split]
      have htot_tri := norm_add_le
        ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) -
          ∫ t in Icc a b', B.E t (TG.x i t) ∂volume)
        ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc b' b)) -
          ∫ t in Icc b' b, B.E t (TG.x i t) ∂volume)
      have hsum_bd : (32 * Cconc * Cs + 5 * Cconc + B.L0 + 1) * R r * probeLog N * probeH N +
            R r * probeLog N * probeH N ≤ Cwin * R r * probeLog N * probeH N := by
        have hmul := mul_le_mul_of_nonneg_right hC_ge (by positivity : 0 ≤ R r * probeLog N * probeH N)
        linarith
      linarith

/-- **Proposition `p:test`** (Section 1.3): complete, sorry-free proof.
Fix a Vlasov--Poisson background `B`, a maximal test-group size `k_star` and `0 < γ < 1/20`.
There exist `C > 0` and `N0` such that for every `N ≥ N0`, every sample of `N` independent
initial phase points, every `m ≤ N` and every deterministic list of `m` scales
`N^(-1/2+γ) ≤ R_i ≤ N^(-1/2+2γ)`, there is a measurable event `E` with
`P(E) ≥ 1 - exp(-N^γ)` on which all bounds of `probeGood` hold simultaneously. -/
theorem proposition_1_3 (B : VlasovBackground) (k_star : ℕ) (γ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 20) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω),
      ∀ (m : ℕ), m ≤ N → ∀ (R : Fin m → ℝ),
        (∀ r : Fin m, (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) ≤ R r ∧
          R r ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ)) →
        ∃ E : Set Ω, MeasurableSet E ∧
          S.P.real E ≥ 1 - Real.exp (-((N : ℝ) ^ γ)) ∧
          ∀ ω ∈ E, probeGood S k_star C m R ω := by
  obtain ⟨Csingle, hCsingle_pos, hsingle⟩ := probeSingleBounds_of_isProbeMember B k_star
  obtain ⟨Cnet, Ccard, Cconc, cconc, hCnet, hCcard, hCconc, hcconc, N0step, hstep3⟩ :=
    probe_step3 (B := B) (k_star := k_star) (γ := γ) hγ0 hγ1
  obtain ⟨Cwin, hCwin_pos, Nwin, hwinN⟩ :=
    probe_window_transfer B k_star γ hγ0 hγ1 Cnet Ccard Cconc hCnet hCcard hCconc
  let C : ℝ := max Cwin Csingle
  have hCpos : 0 < C := lt_of_lt_of_le hCwin_pos (le_max_left _ _)
  have hCwin_le : Cwin ≤ C := le_max_left _ _
  have hCsingle_le : Csingle ≤ C := le_max_right _ _
  refine ⟨C, hCpos, max (max N0step Nwin) 256, ?_⟩
  intro N hN Ω _ S m hm R hR
  have hNstep : N0step ≤ N := by omega
  have hNwin : Nwin ≤ N := by omega
  have hN256 : 256 ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hL0 : 0 ≤ probeLog N := by
    simpa [probeLog] using Real.log_nonneg hNge1
  have hh0 : 0 ≤ probeH N := (probeH_pos (by omega : 1 < N)).le
  have hN0 : 0 ≤ (N : ℝ) := hNpos.le
  obtain ⟨PN, E, hmeas, hprob, hgood⟩ := hstep3 N hNstep S m hm R hR
  refine ⟨E, hmeas, hprob, ?_⟩
  intro ω hω
  obtain ⟨hgoodNets, hsupport⟩ := hgood ω hω
  intro r s hs0 hsT k TG i hIs
  have hRrpos : 0 < R r :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) (hR r).1
  have hRrle1 : R r ≤ 1 := by
    have hle : R r ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) := (hR r).2
    have hexp : (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) ≤ (N : ℝ) ^ (0 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hNge1
      linarith [hγ1]
    simpa using hle.trans hexp
  have hRrlow : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R r := by
    have hle : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) := by
      apply Real.rpow_le_rpow_of_exponent_le hNge1
      linarith [hγ0]
    exact hle.trans (hR r).1
  have hRr0 : 0 ≤ R r := hRrpos.le
  have hSingleC : probeSingleBounds (TG.x i) (TG.v i)
      (fun j t => S.Y j t ω) (fun j t => S.U j t ω) (R r) s C := by
    by_cases hs : 0 < s
    · have hSingleConc := hsingle hN256 S ω (R r) s hRrpos hRrle1 hs hsT hRrlow
        (k := k) (TG := TG) (i := i) hIs
      exact probeSingleBounds_mono (R := R r) (C := Csingle) (C' := C)
        hRr0 hL0 hCsingle_le hSingleConc
    · have hs0eq : s = 0 := le_antisymm (le_of_not_gt hs) hs0
      subst hs0eq
      exact probeSingleBounds_zero (C := C) hCpos.le hRrpos hL0
  have hWindowConc := hwinN N hNwin hN3 S m hm R hR PN ω hgoodNets hsupport
    r s hs0 hsT TG i hIs
  have hWindowC := probeWindowBounds_mono (B := B) (N := N)
    (X := TG.x i) (X' := TG.v i) (Y := fun j t => S.Y j t ω) (U := fun j t => S.U j t ω)
    (R := R r) (s := s) (C := Cwin) (C' := C)
    hN0 hRr0 hL0 hh0 hCwin_le hWindowConc
  exact ⟨hSingleC, hWindowC⟩

end Section1
end CoulombR3

