import Mathlib.Probability.Independence.Integration
import CoulombR3.Section1.RadialIntegral
import CoulombR3.Section2.Paths

/-!
# Section 2.2: the remaining comparisons in Proposition `p:fan`

`Paths.lean` has the exceptional-tree contradiction and the length-`d` counting
exponent. This file closes the rest of the argument in `s:paths`.

* **Grid.** Rounding time down by `N^{-20}` moves a bounded phase by at most `N^{-18}`.
* **Presence.** A weight whose second moment of `r q` is at most `C L³ /(A₀ N)`
  drops below `N^{-α₀}` if `r q` stays above `b₀ = N^{-1/2 + 2 γ₀}`.
* **Hit.** At a time with `r q ≤ b₀`, the replacement characteristics satisfy
  `|Z - Z̃| ≤ 4 b / B`.
* **Scales.** A short interval at scale `Q` has phase-space mass `O(b³)`, a long
  interval of length `a = p/Q` contributes at least `b^{-2}` to `𝒲`, and the
  dyadic sum over `Q ≥ √b` is `O(b^{5/2})`.
* **Conclusion.** Summing lengths `2 ≤ d ≤ 300` produces an `N^{-1/8}` expectation.
  An independent `m`-tuple with `m = 8 (C₄ + 2) + 1`, summed over `N^{C₄}` endpoint
  pairs, has expectation at most `N^{-2}`. Markov's inequality makes the failure
  probability at most `N^{-2}`. On the complementary event the number of internally
  disjoint present paths is at most `m₀ + m`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace CoulombR3
namespace Section2

/-! ### Scales `b₀` and `b` -/

/-- `b₀ = N^{-1/2 + 2 γ₀}`. -/
noncomputable def fanInner (N : ℝ) : ℝ := N ^ (-(1 / 2 : ℝ) + 2 * gamma0)

lemma fanInner_pos {N : ℝ} (hN : 0 < N) : 0 < fanInner N := by
  unfold fanInner
  exact Real.rpow_pos_of_pos hN _

lemma alpha0_div : alpha0 = gamma0 / 200000 := by
  unfold alpha0 beta0
  rw [div_div]
  congr 1
  norm_num

lemma alpha0_lt_gamma0 : alpha0 < gamma0 := by
  rw [alpha0_div]
  have hγ : 0 < gamma0 := gamma0_pos
  linarith

lemma fanInner_sq_mul (N : ℝ) (hN : 0 < N) :
    N * fanInner N ^ 2 = N ^ (4 * gamma0) := by
  unfold fanInner
  calc
    N * (N ^ (-(1 / 2 : ℝ) + 2 * gamma0)) ^ 2
        = N ^ (1 : ℝ) * (N ^ (-(1 / 2 : ℝ) + 2 * gamma0)) ^ (2 : ℝ) := by
          congr 1
          · exact (Real.rpow_one N).symm
          · exact (Real.rpow_natCast _ 2).symm
    _ = N ^ (1 : ℝ) * N ^ ((-(1 / 2 : ℝ) + 2 * gamma0) * 2) := by
          rw [← Real.rpow_mul hN.le]
    _ = N ^ ((1 : ℝ) + (-(1 / 2 : ℝ) + 2 * gamma0) * 2) := by
          rw [← Real.rpow_add hN]
    _ = N ^ (4 * gamma0) := by ring_nf

lemma fanScale_le_one {N : ℝ} (hN : 1 ≤ N) : fanScale N ≤ 1 := by
  unfold fanScale
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hexp : -(1 / 2 : ℝ) + 3 * gamma0 ≤ 0 := by
    have hγ : gamma0 ≤ 1 / 6 := by
      unfold gamma0
      norm_num
    linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos hN hexp

/-! ### Grid error and the second moment of `r q` -/

/-- A phase of speed at most `N²` changes by at most `N^{-18}` across one grid step
`N^{-20}`. -/
theorem fan_grid_phase {N S : ℝ} (hN : 1 ≤ N) (_hS : 0 ≤ S) (hS' : S ≤ N ^ (2 : ℝ)) :
    S * N ^ (-(20 : ℝ)) ≤ N ^ (-(18 : ℝ)) := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  calc
    S * N ^ (-(20 : ℝ)) ≤ N ^ (2 : ℝ) * N ^ (-(20 : ℝ)) :=
      mul_le_mul_of_nonneg_right hS' (Real.rpow_nonneg hN0.le _)
    _ = N ^ (-(18 : ℝ)) := by rw [← Real.rpow_add hN0]; ring_nf

/-- One dyadic shell of the `W` term, integrated for time `O(p/Q)`, costs `L² / N`
before dividing by `A₀ L`. -/
theorem fan_shell_cost {L N p Q : ℝ} (hN : 0 < N) (hp : 0 < p) (hQ : 0 < Q) :
    (L ^ 2 * Q / (N * p)) * (p / Q) = L ^ 2 / N := by
  field_simp [hN.ne', hp.ne', hQ.ne']

/-- Initial, averaged, and shell contributions, after dividing by `A₀ L`, are at most
`(2 + C) L³ / (A₀ N)` once `T / ℓ ≤ L` and `L ≥ 1`. -/
theorem fan_second_moment {A0 L T ℓ N C : ℝ}
    (hA : 0 < A0) (hL : 1 ≤ L) (hN : 0 < N) (_hℓ : 0 < ℓ)
    (_hT : 0 ≤ T) (hTL : T / ℓ ≤ L) (hC : 0 ≤ C) :
    (1 / (A0 * L)) * ((1 + T / ℓ) / N + C * L ^ 4 / N) ≤
      (2 + C) * L ^ 3 / (A0 * N) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hnum : 1 + T / ℓ + C * L ^ 4 ≤ 1 + L + C * L ^ 4 := by linarith
  have hsplit : (1 + L + C * L ^ 4) / (A0 * L * N) =
      (1 + L) / (A0 * L * N) + C * L ^ 3 / (A0 * N) := by
    field_simp [hA.ne', hL0.ne', hN.ne']
  have hcoe : (1 + L) / L ≤ 2 * L ^ 3 := by
    have h1 : (1 + L) / L = 1 / L + 1 := by field_simp [hL0.ne']
    have hL3 : (1 : ℝ) ≤ L ^ 3 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hL 3
    have hinv : 1 / L ≤ 1 := by
      rw [div_le_one hL0]
      exact hL
    rw [h1]
    nlinarith
  have havg : (1 + L) / (A0 * L * N) ≤ 2 * L ^ 3 / (A0 * N) := by
    have hrew : (1 + L) / (A0 * L * N) = ((1 + L) / L) / (A0 * N) := by
      field_simp [hA.ne', hL0.ne', hN.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right hcoe (mul_pos hA hN).le
  have hleft : (1 + T / ℓ + C * L ^ 4) / (A0 * L * N) ≤
      (1 + L + C * L ^ 4) / (A0 * L * N) :=
    div_le_div_of_nonneg_right hnum (mul_pos (mul_pos hA hL0) hN).le
  have hid : (1 / (A0 * L)) * ((1 + T / ℓ) / N + C * L ^ 4 / N) =
      (1 + T / ℓ + C * L ^ 4) / (A0 * L * N) := by
    field_simp [hA.ne', hL0.ne', hN.ne']
  rw [hid]
  calc
    (1 + T / ℓ + C * L ^ 4) / (A0 * L * N)
        ≤ (1 + L + C * L ^ 4) / (A0 * L * N) := hleft
    _ = (1 + L) / (A0 * L * N) + C * L ^ 3 / (A0 * N) := hsplit
    _ ≤ 2 * L ^ 3 / (A0 * N) + C * L ^ 3 / (A0 * N) := add_le_add havg le_rfl
    _ = (2 + C) * L ^ 3 / (A0 * N) := by
      field_simp [hA.ne', hN.ne']

/-- If `r q ≥ b₀` throughout the weight, the weight is at most its second moment
divided by `b₀²`. -/
theorem fan_weight_from_moment {w M b0 : ℝ} (hb0 : 0 < b0) (hw : w * b0 ^ 2 ≤ M) :
    w ≤ M / b0 ^ 2 := by
  rw [le_div_iff₀ (pow_pos hb0 2)]
  exact hw

/-- For large `N`, a logarithmic factor is at most `N^{γ₀}`. -/
theorem eventually_log_le_fanInner_power :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N → Real.log N ≤ N ^ gamma0 := by
  have hε : 0 < gamma0 / 2 := by linarith [gamma0_pos]
  have hconst : 0 ≤ 1 / (gamma0 / 2) := by positivity
  obtain ⟨A, hA, hEv⟩ :=
    eventually_const_mul_rpow_le (μ := 0) (ν := gamma0 / 2) (C := 1 / (gamma0 / 2))
      hε hconst
  refine ⟨max 3 A, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro N hN
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num) hN3
  have hAle : A ≤ N := le_trans (le_max_right _ _) hN
  have hlog : Real.log N ≤ N ^ (gamma0 / 2) / (gamma0 / 2) :=
    Real.log_le_rpow_div hN0.le hε
  have hpow : 1 / (gamma0 / 2) ≤ N ^ (gamma0 / 2) := by
    have h := hEv N hAle
    simpa using h
  have hhalf : N ^ (gamma0 / 2) * N ^ (gamma0 / 2) = N ^ gamma0 := by
    rw [← Real.rpow_add hN0]
    ring_nf
  calc
    Real.log N ≤ N ^ (gamma0 / 2) / (gamma0 / 2) := hlog
    _ = N ^ (gamma0 / 2) * (1 / (gamma0 / 2)) := by ring
    _ ≤ N ^ (gamma0 / 2) * N ^ (gamma0 / 2) :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hN0.le _)
    _ = N ^ gamma0 := hhalf

/-- The second-moment budget divided by `b₀²` is strictly smaller than the presence
threshold `N^{-α₀}`, for every `L ≤ N^{γ₀}` and all large `N`. -/
theorem eventually_fan_present_below (A0 C : ℝ) (hA0 : 0 < A0) (hC : 0 ≤ C) :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N → ∀ L : ℝ, 0 ≤ L → L ≤ N ^ gamma0 →
      (2 + C) * L ^ 3 / (A0 * N * fanInner N ^ 2) < N ^ (-alpha0) := by
  have hgap : 0 < gamma0 - alpha0 := by linarith [alpha0_lt_gamma0]
  have hconst : 0 ≤ (2 + C) / A0 := by positivity
  obtain ⟨A, hA, hEv⟩ :=
    eventually_const_mul_rpow_le (μ := 0) (ν := gamma0 - alpha0)
      (C := (2 + C) / A0 + 1) (by linarith) (by linarith)
  refine ⟨max 1 A, le_max_left _ _, ?_⟩
  intro N hN L hL hLγ
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hAle : A ≤ N := le_trans (le_max_right _ _) hN
  have hgrow : (2 + C) / A0 + 1 ≤ N ^ (gamma0 - alpha0) := by
    simpa using hEv N hAle
  have hstrict : (2 + C) / A0 < N ^ (gamma0 - alpha0) := by linarith
  have hinner : N * fanInner N ^ 2 = N ^ (4 * gamma0) := fanInner_sq_mul N hN0
  have hLpow : L ^ 3 ≤ N ^ (3 * gamma0) := by
    have hbase : L ≤ N ^ gamma0 := hLγ
    have hcube : L ^ 3 ≤ (N ^ gamma0) ^ 3 :=
      pow_le_pow_left₀ hL hbase 3
    have hrew : (N ^ gamma0) ^ 3 = N ^ (3 * gamma0) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      congr 1
      ring
    exact hcube.trans_eq hrew
  have hcoeff : 0 ≤ (2 + C) / A0 := hconst
  have hmain : (2 + C) / A0 * L ^ 3 * N ^ (-(4 * gamma0)) ≤
      (2 + C) / A0 * N ^ (-gamma0) := by
    have hnonneg : 0 ≤ N ^ (-(4 * gamma0)) := Real.rpow_nonneg hN0.le _
    calc
      (2 + C) / A0 * L ^ 3 * N ^ (-(4 * gamma0))
          ≤ (2 + C) / A0 * N ^ (3 * gamma0) * N ^ (-(4 * gamma0)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hLpow hcoeff) hnonneg
      _ = (2 + C) / A0 * N ^ (-gamma0) := by
            have hassoc : (2 + C) / A0 * N ^ (3 * gamma0) * N ^ (-(4 * gamma0)) =
                (2 + C) / A0 * (N ^ (3 * gamma0) * N ^ (-(4 * gamma0))) := by ring
            rw [hassoc, ← Real.rpow_add hN0]
            exact congrArg (fun e => (2 + C) / A0 * N ^ e) (by ring)
  have htail : (2 + C) / A0 * N ^ (-gamma0) < N ^ (-alpha0) := by
    have hpos : 0 < N ^ (-gamma0) := Real.rpow_pos_of_pos hN0 _
    calc
      (2 + C) / A0 * N ^ (-gamma0)
          < N ^ (gamma0 - alpha0) * N ^ (-gamma0) :=
            mul_lt_mul_of_pos_right hstrict hpos
      _ = N ^ (-alpha0) := by
            rw [← Real.rpow_add hN0]
            exact congrArg (fun e => N ^ e) (by ring)
  have hrewrite : (2 + C) * L ^ 3 / (A0 * N * fanInner N ^ 2) =
      (2 + C) / A0 * L ^ 3 * N ^ (-(4 * gamma0)) := by
    have hden : N * fanInner N ^ 2 ≠ 0 := by
      have : 0 < N * fanInner N ^ 2 := by
        rw [hinner]
        exact Real.rpow_pos_of_pos hN0 _
      exact ne_of_gt this
    calc
      (2 + C) * L ^ 3 / (A0 * N * fanInner N ^ 2)
          = (2 + C) * L ^ 3 / (A0 * (N * fanInner N ^ 2)) := by ring
      _ = (2 + C) / A0 * L ^ 3 * (N * fanInner N ^ 2)⁻¹ := by
            rw [div_eq_mul_inv]
            ring
      _ = (2 + C) / A0 * L ^ 3 * (N ^ (4 * gamma0))⁻¹ := by rw [hinner]
      _ = (2 + C) / A0 * L ^ 3 * N ^ (-(4 * gamma0)) := by
            rw [← Real.rpow_neg hN0.le]
  exact (hrewrite.trans_le hmain).trans_lt htail

/-- A present edge, `w ≥ N^{-α₀}`, must meet `r q ≤ b₀`. Otherwise the second-moment
budget forces the weight below the presence threshold. -/
theorem fan_present_forces_close (A0 C : ℝ) (hA0 : 0 < A0) (hC : 0 ≤ C) :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ N L w : ℝ, N0 ≤ N → 0 ≤ L → L ≤ N ^ gamma0 →
      w * fanInner N ^ 2 ≤ (2 + C) * L ^ 3 / (A0 * N) →
      N ^ (-alpha0) ≤ w → False := by
  obtain ⟨N0, hN0, hEv⟩ := eventually_fan_present_below A0 C hA0 hC
  refine ⟨N0, hN0, ?_⟩
  intro N L w hN hL hLγ hmoment hpresent
  have hN1 : 1 ≤ N := le_trans hN0 hN
  have hN0' : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hb0 : 0 < fanInner N := fanInner_pos hN0'
  have hw : w ≤ (2 + C) * L ^ 3 / (A0 * N) / fanInner N ^ 2 :=
    fan_weight_from_moment hb0 hmoment
  have hdiv : (2 + C) * L ^ 3 / (A0 * N) / fanInner N ^ 2 =
      (2 + C) * L ^ 3 / (A0 * N * fanInner N ^ 2) := by
    ring
  have hlt := hEv N hN L hL hLγ
  exact not_lt.mpr hpresent (hw.trans_eq hdiv |>.trans_lt hlt)

/-! ### The hit `|Z - Z̃| ≤ 4 b / B` -/

/-- At a witness of `r q ≤ b₀`, with phase error at most `b/4` and `b₀ ≤ b/4`,
the replacement separation is at most `4 b / B`. -/
theorem fan_hit_separation {r q b b0 v sep K : ℝ}
    (hb : 0 < b) (hb1 : b ≤ 1) (hq : 0 < q) (_hq1 : q ≤ 1)
    (_hr0 : 0 ≤ r) (hrq : r ≤ q) (hrb : r * q ≤ b0) (hb0 : 0 ≤ b0)
    (_hv0 : 0 ≤ v) (hvel : v ≤ q + K * b0)
    (hsep : sep ≤ r + K * b0) (hK : 0 ≤ K)
    (hb0b : b0 ≤ b / 4) (hδb : K * b0 ≤ b / 4) :
    sep ≤ 4 * b / min 1 (max (Real.sqrt b) v) := by
  set s := Real.sqrt b
  have hs0 : 0 < s := Real.sqrt_pos.mpr hb
  have hs1 : s ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hb1
  have hs2 : s ^ 2 = b := Real.sq_sqrt hb.le
  have hbs : b ≤ s := by nlinarith
  set δ := K * b0
  have hδ : δ ≤ b / 4 := hδb
  have hδ0 : 0 ≤ δ := mul_nonneg hK hb0
  have hδs : δ ≤ s / 2 := by linarith
  set B := min 1 (max s v)
  have hBs : s ≤ B := by
    exact le_min hs1 (le_max_left _ _)
  have hBpos : 0 < B := lt_of_lt_of_le hs0 hBs
  rw [le_div_iff₀ hBpos]
  by_cases hqle : q ≤ s
  · have hsepu : sep ≤ 3 * s / 2 := by nlinarith [hsep, hrq, hqle]
    have hvu : v ≤ 3 * s / 2 := by nlinarith [hvel, hqle]
    have hBu : B ≤ 3 * s / 2 := by
      have hmax : max s v ≤ 3 * s / 2 := max_le (by linarith) hvu
      exact le_trans (min_le_right _ _) hmax
    nlinarith [hsepu, hBu, hs2]
  · have hqgt : s < q := lt_of_not_ge hqle
    have hr : r ≤ b0 / q := by
      rw [le_div_iff₀ hq]
      exact hrb
    have hsepu : sep ≤ b0 / q + δ := by linarith [hsep]
    have hvu : v ≤ 3 * q / 2 := by linarith [hvel, hqgt]
    have hBu : B ≤ 3 * q / 2 := by
      have hmax : max s v ≤ 3 * q / 2 := max_le (by linarith) hvu
      exact le_trans (min_le_right _ _) hmax
    have hB1 : B ≤ 1 := min_le_left _ _
    have hBnn : 0 ≤ B := hBpos.le
    have h1 : b0 * (B / q) ≤ 3 * b / 8 := by
      have hdiv : B / q ≤ 3 / 2 := by
        rw [div_le_iff₀ hq]
        nlinarith [hBu]
      nlinarith [hb0b, hdiv]
    have h2 : δ * B ≤ b / 4 := by nlinarith [hδ, hB1]
    have hprod : sep * B ≤ b0 * (B / q) + δ * B := by
      have hmul := mul_le_mul_of_nonneg_right hsepu hBnn
      calc
        sep * B ≤ (b0 / q + δ) * B := hmul
        _ = b0 * (B / q) + δ * B := by field_simp [hq.ne']
    linarith

/-- The scale relations `b₀ ≤ b/4` and `K b₀ ≤ b/4` hold for large `N`. -/
theorem eventually_fan_hit_small (K : ℝ) (_hK : 0 ≤ K) :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N →
      fanInner N ≤ fanScale N / 4 ∧ K * fanInner N ≤ fanScale N / 4 := by
  have hC : 0 ≤ max (4 * K) 4 := by positivity
  obtain ⟨A, hA, hEv⟩ :=
    eventually_const_mul_rpow_le (μ := (0 : ℝ)) (ν := gamma0) (C := max (4 * K) 4)
      gamma0_pos hC
  refine ⟨max 1 A, le_max_left _ _, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hAle : A ≤ N := le_trans (le_max_right _ _) hN
  have hpow : max (4 * K) 4 ≤ N ^ gamma0 := by simpa using hEv N hAle
  have h4 : 4 ≤ N ^ gamma0 := le_trans (le_max_right _ _) hpow
  have hK4 : 4 * K ≤ N ^ gamma0 := le_trans (le_max_left _ _) hpow
  have hscale : 0 < fanScale N := by
    unfold fanScale
    exact Real.rpow_pos_of_pos hN0 _
  have hratio : fanInner N = fanScale N * N ^ (-gamma0) := by
    unfold fanInner fanScale
    rw [← Real.rpow_add hN0]
    exact congrArg (fun e => N ^ e) (by ring)
  have hneg : N ^ (-gamma0) = (N ^ gamma0)⁻¹ := Real.rpow_neg hN0.le gamma0
  have hinner : 4 * fanInner N ≤ fanScale N := by
    rw [hratio, hneg]
    have hinv : 4 * (N ^ gamma0)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hN0 _)]
      exact h4
    calc
      4 * (fanScale N * (N ^ gamma0)⁻¹) = fanScale N * (4 * (N ^ gamma0)⁻¹) := by ring
      _ ≤ fanScale N * 1 :=
        mul_le_mul_of_nonneg_left hinv hscale.le
      _ = fanScale N := mul_one _
  have hKinner : 4 * K * fanInner N ≤ fanScale N := by
    rw [hratio, hneg]
    have hinv : 4 * K * (N ^ gamma0)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hN0 _)]
      exact hK4
    calc
      4 * K * (fanScale N * (N ^ gamma0)⁻¹) = fanScale N * (4 * K * (N ^ gamma0)⁻¹) := by ring
      _ ≤ fanScale N * 1 :=
        mul_le_mul_of_nonneg_left hinv hscale.le
      _ = fanScale N := mul_one _
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    linarith [hinner]
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    linarith [hKinner]

/-! ### Hit scales -/

/-- The phase-space volume factor of a hit at scales `p`, `Q` with `p Q = b`. -/
theorem fan_hit_volume {b p Q : ℝ} (hpQ : p * Q = b) : p ^ 3 * Q ^ 3 = b ^ 3 := by
  calc
    p ^ 3 * Q ^ 3 = (p * Q) ^ 3 := by ring
    _ = b ^ 3 := by rw [hpQ]

/-- A product of two closed balls of radii `p` and `Q` has real volume
`unitBallVolumeR3² p³ Q³`. -/
theorem fan_phase_ball (x v : EuclideanSpace ℝ (Fin 3)) {p Q : ℝ} (hp : 0 ≤ p) (hQ : 0 ≤ Q) :
    MeasureTheory.volume.real (Metric.closedBall x p) *
        MeasureTheory.volume.real (Metric.closedBall v Q) =
      Section1.unitBallVolumeR3 ^ 2 * p ^ 3 * Q ^ 3 := by
  rw [Section1.volume_real_closedBall_R3 x hp, Section1.volume_real_closedBall_R3 v hQ]
  ring

/-- On an interval of length `a = p/Q`, the hit integrand contributes `b^{-2}`. -/
theorem fan_long_interval {b Q : ℝ} (hb : 0 < b) (hQ : 0 < Q) :
    (b / Q / Q) / ((b / Q) ^ 3 * Q) = (b ^ 2)⁻¹ := by
  have hp : b / Q ≠ 0 := div_ne_zero hb.ne' hQ.ne'
  have hpQ : (b / Q) * Q = b := by field_simp [hQ.ne']
  calc
    (b / Q / Q) / ((b / Q) ^ 3 * Q) = 1 / ((b / Q) ^ 2 * Q ^ 2) := by
      field_simp [hp, hQ.ne']
    _ = 1 / (((b / Q) * Q) ^ 2) := by ring_nf
    _ = 1 / b ^ 2 := by rw [hpQ]
    _ = (b ^ 2)⁻¹ := by ring

/-- At most `2/Q` deterministic intervals of length `Q` cover a time interval of
length at most `1`, when `Q ≤ 1`. -/
theorem fan_interval_count {Q T : ℝ} (hQ : 0 < Q) (hQ1 : Q ≤ 1) (_hT : 0 ≤ T) (hT1 : T ≤ 1) :
    T / Q + 1 ≤ 2 / Q := by
  have hTQ : T / Q ≤ 1 / Q := div_le_div_of_nonneg_right hT1 hQ.le
  have hone : 1 ≤ 1 / Q := by
    rw [one_le_div hQ]
    exact hQ1
  calc
    T / Q + 1 ≤ 1 / Q + 1 := by linarith
    _ ≤ 1 / Q + 1 / Q := by linarith
    _ = 2 / Q := by ring

/-- Summing the short-interval masses over those intervals costs `O(b³ / Q)`. -/
theorem fan_short_union {b Q n c : ℝ} (hb : 0 < b) (hQ : 0 < Q) (hc : 0 ≤ c)
    (_hn : 0 ≤ n) (hcount : n ≤ 2 / Q) :
    n * (c * b ^ 3) ≤ 2 * c * b ^ 3 / Q := by
  have hb3 : 0 ≤ b ^ 3 := by positivity
  calc
    n * (c * b ^ 3) ≤ (2 / Q) * (c * b ^ 3) :=
      mul_le_mul_of_nonneg_right hcount (mul_nonneg hc hb3)
    _ = 2 * c * b ^ 3 / Q := by field_simp [hQ.ne']

lemma fan_geom_two (n : ℕ) :
    ∑ k ∈ Finset.range n, ((1 : ℝ) / 2) ^ k = 2 * (1 - (1 / 2 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) * (1 / 2 : ℝ) ^ n := by
      rw [pow_succ]
      ring
    linarith

/-- The dyadic sum `∑_{k < n} b³ / (√b · 2ᵏ)` is at most `2 b^{5/2}`. -/
theorem fan_dyadic_untested {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∑ k ∈ Finset.range n, b ^ 3 / (Real.sqrt b * (2 : ℝ) ^ k) ≤
      2 * b ^ (5 / 2 : ℝ) := by
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hterm : ∀ k, b ^ 3 / (Real.sqrt b * (2 : ℝ) ^ k) =
      b ^ (5 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k) := by
    intro k
    have h2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsqrt : Real.sqrt b ≠ 0 := ne_of_gt hs
    have hbpow : b ^ 3 / Real.sqrt b = b ^ (5 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hb.le,
        show b ^ 3 = b ^ (3 : ℝ) from (Real.rpow_natCast b 3).symm]
      have hexp : (3 : ℝ) + -(1 / 2) = 5 / 2 := by ring
      rw [← Real.rpow_add hb, hexp]
    have hinvAll : ∀ j : ℕ, ((2 : ℝ) ^ j)⁻¹ = (1 / 2 : ℝ) ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, mul_inv, ih, pow_succ, inv_eq_one_div]
    have hinv : ((2 : ℝ) ^ k)⁻¹ = (1 / 2 : ℝ) ^ k := hinvAll k
    calc
      b ^ 3 / (Real.sqrt b * (2 : ℝ) ^ k)
          = (b ^ 3 / Real.sqrt b) * ((2 : ℝ) ^ k)⁻¹ := by
            field_simp [hsqrt, h2]
      _ = b ^ (5 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by rw [hbpow, hinv]
  have hsum : ∑ k ∈ Finset.range n, b ^ 3 / (Real.sqrt b * (2 : ℝ) ^ k) =
      b ^ (5 / 2 : ℝ) * ∑ k ∈ Finset.range n, ((1 : ℝ) / 2) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact hterm k
  rw [hsum, fan_geom_two]
  have hrest : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  have hgeom : 2 * (1 - (1 / 2 : ℝ) ^ n) ≤ 2 := by linarith
  have hbnn : 0 ≤ b ^ (5 / 2 : ℝ) := Real.rpow_nonneg hb.le _
  exact (mul_le_mul_of_nonneg_left hgeom hbnn).trans_eq (mul_comm _ _)

/-! ### Disjoint paths and the failure probability -/

/-- Summing the `299` lengths from `2` to `300` turns an `N^{-1/7}` bound into
`N^{-1/8}` for large `N`. -/
theorem eventually_fan_length_sum :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N →
      (299 : ℝ) * N ^ (-(1 / 7 : ℝ)) ≤ N ^ (-(1 / 8 : ℝ)) :=
  eventually_const_mul_rpow_le (μ := -(1 / 7 : ℝ)) (ν := -(1 / 8 : ℝ)) (C := 299)
    (by norm_num) (by norm_num)

/-- The number of paths in the Step 4 tuple: `m = 8 (C₄ + 2) + 1`. -/
def fanCount (C4 : ℕ) : ℕ := 8 * (C4 + 2) + 1

/-- `M₀ = m₀ + m`. -/
def fanM0 (C4 : ℕ) : ℕ := m0 + fanCount C4

theorem fan_tuple_probability (C4 : ℕ) (N : ℝ) (hN : 1 ≤ N) :
    N ^ (C4 : ℝ) * (N ^ (-(1 / 8 : ℝ))) ^ fanCount C4 ≤ N ^ (-(2 : ℝ)) :=
  fan_tuple_union_bound C4 (fanCount C4) (by simp [fanCount]) N hN

/-- At most `m₀ - 1` exceptional paths and fewer than `fanCount C4` ordinary paths
give at most `fanM0 C4` internally disjoint present paths. -/
theorem fan_paths_le (C4 mEx mOrd : ℕ) (hEx : mEx ≤ m0 - 1) (hOrd : mOrd < fanCount C4) :
    mEx + mOrd ≤ fanM0 C4 := by
  unfold fanM0
  have hm0 : 1 ≤ m0 := one_le_m0
  have hc : 1 ≤ fanCount C4 := by
    unfold fanCount
    omega
  omega

/-- Independent nonnegative summands have tuple expectation at most `ε` to the
number of factors. -/
theorem fan_tuple_expectation {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} {ε : ℝ}
    (hX : iIndepFun X P) (mX : ∀ i, AEStronglyMeasurable (X i) P)
    (hnn : ∀ i, ∀ ω, 0 ≤ X i ω) (_hε : 0 ≤ ε)
    (hE : ∀ i, ∫ ω, X i ω ∂P ≤ ε) :
    ∫ ω, ∏ i, X i ω ∂P ≤ ε ^ Fintype.card ι := by
  have hprod : ∫ ω, ∏ i, X i ω ∂P = ∏ i, ∫ ω, X i ω ∂P :=
    hX.integral_fun_prod_eq_prod_integral mX
  have hnonneg : ∀ i, 0 ≤ ∫ ω, X i ω ∂P := fun i => integral_nonneg (hnn i)
  rw [hprod]
  have hle : ∏ i, ∫ ω, X i ω ∂P ≤ ∏ i : ι, ε :=
    Finset.prod_le_prod₀ (fun i _ => hnonneg i) fun i _ => hE i
  have hconst : ∏ i : ι, ε = ε ^ Fintype.card ι := by
    rw [Finset.prod_const, Finset.card_univ]
  exact hle.trans_eq hconst

/-- If the expected number of bad endpoint pairs is at most the Step 4 union bound,
the probability of at least one bad pair is at most `N^{-2}`. -/
theorem fan_bad_probability (C4 : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ} (hN : 1 ≤ N) {X : Ω → ℝ}
    (hnn : ∀ ω, 0 ≤ X ω) (hint : Integrable X P)
    (hE : ∫ ω, X ω ∂P ≤ N ^ (C4 : ℝ) * (N ^ (-(1 / 8 : ℝ))) ^ fanCount C4) :
    P.real {ω | 1 ≤ X ω} ≤ N ^ (-(2 : ℝ)) := by
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all P hnn) hint (1 : ℝ)
  have hunion := fan_tuple_probability C4 N hN
  have hprob : P.real {ω | 1 ≤ X ω} ≤ ∫ ω, X ω ∂P := by
    simpa using hmark
  exact hprob.trans (hE.trans hunion)

end Section2
end CoulombR3
