import CoulombR3.Section2.FanProof
import CoulombR3.Section2.FanBXZ
import CoulombR3.Section2.FanEndpoints

/-!
# Proposition `p:fan`

The exceptional-path bound, the shell and endpoint budgets, and `l:path` are already
proved. This file closes the counting exponent used for the ordinary paths and the
one-characteristic hitting estimate that feeds it.

`u = N^{-1/50}` is the velocity cutoff of the original counting argument.
A length-`d ≤ 300` list then has expectation at most `N^{-1/60}`, the sum over lengths
is at most `N^{-1/80}`, and `m = 80 (C₄ + 2) + 1` disjoint copies, summed over
`N^{C₄}` endpoint pairs, fail with probability at most `N^{-2}`.
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section2

open Section1

set_option autoImplicit false

/-! ### The velocity cutoff `u = N^{-1/50}` -/

lemma fan_slow_exponent_gap :
    6 * gamma0 * 299 - (1 / 50 : ℝ) < -(1 / 60 : ℝ) ∧
      6 * gamma0 * 299 + (-(1 / 2 : ℝ) + 3 * gamma0 + (6 / 50 : ℝ)) <
        -(1 / 60 : ℝ) := by
  rw [show gamma0 = (10 : ℝ) ^ (-(7 : ℤ)) from rfl]
  norm_num

/-- One length `d ∈ [2, 300]` contributes at most `N^{-1/60}` lists once the
per-list factor is `u + b u^{-6}`. -/
theorem fan_count_small (C : ℝ) (hC : 0 ≤ C) (d : ℕ) (_hd2 : 2 ≤ d) (hd300 : d ≤ 300) :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N →
      C * (N * fanScale N ^ 2) ^ (d - 1) *
          (N ^ (-(1 / 50 : ℝ)) + fanScale N * N ^ (6 / 50 : ℝ)) ≤
        N ^ (-(1 / 60 : ℝ)) := by
  have hgap := fan_slow_exponent_gap
  let μ1 : ℝ := 6 * gamma0 * 299 - (1 / 50 : ℝ)
  let μ2 : ℝ := 6 * gamma0 * 299 + (-(1 / 2 : ℝ) + 3 * gamma0 + (6 / 50 : ℝ))
  have hμ1 : μ1 < -(1 / 60 : ℝ) := by simpa [μ1] using hgap.1
  have hμ2 : μ2 < -(1 / 60 : ℝ) := by simpa [μ2] using hgap.2
  have h2C : 0 ≤ 2 * C := by linarith
  obtain ⟨A1, _, hEv1⟩ := eventually_const_mul_rpow_le (C := 2 * C) hμ1 h2C
  obtain ⟨A2, _, hEv2⟩ := eventually_const_mul_rpow_le (C := 2 * C) hμ2 h2C
  refine ⟨max 1 (max A1 A2), le_max_left _ _, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hA1 : A1 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hA2 : A2 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hsq : (N * fanScale N ^ 2) ^ (d - 1) ≤ N ^ (6 * gamma0 * (299 : ℝ)) := by
    rw [fanScale_sq_mul N hNpos]
    have hd1 : (d - 1 : ℕ) ≤ 299 := by omega
    have hpow : (N ^ (6 * gamma0)) ^ (d - 1) = N ^ (6 * gamma0 * ((d - 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    have hexp : 6 * gamma0 * ((d - 1 : ℕ) : ℝ) ≤ 6 * gamma0 * 299 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hd1) (mul_nonneg (by norm_num) gamma0_pos.le)
    rw [hpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
  have hfirst : (N * fanScale N ^ 2) ^ (d - 1) * N ^ (-(1 / 50 : ℝ)) ≤ N ^ μ1 := by
    calc (N * fanScale N ^ 2) ^ (d - 1) * N ^ (-(1 / 50 : ℝ))
        ≤ N ^ (6 * gamma0 * 299) * N ^ (-(1 / 50 : ℝ)) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hNpos.le _)
      _ = N ^ (6 * gamma0 * 299 + (-(1 / 50 : ℝ))) := by rw [← Real.rpow_add hNpos]
      _ = N ^ μ1 := by congr 1
  have hscale : fanScale N * N ^ (6 / 50 : ℝ) =
      N ^ (-(1 / 2 : ℝ) + 3 * gamma0 + 6 / 50) := by
    unfold fanScale
    rw [← Real.rpow_add hNpos]
  have hsecond : (N * fanScale N ^ 2) ^ (d - 1) * (fanScale N * N ^ (6 / 50 : ℝ)) ≤
      N ^ μ2 := by
    rw [hscale]
    calc (N * fanScale N ^ 2) ^ (d - 1) *
          N ^ (-(1 / 2 : ℝ) + 3 * gamma0 + 6 / 50)
        ≤ N ^ (6 * gamma0 * 299) * N ^ (-(1 / 2 : ℝ) + 3 * gamma0 + 6 / 50) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hNpos.le _)
      _ = N ^ (6 * gamma0 * 299 + (-(1 / 2 : ℝ) + 3 * gamma0 + 6 / 50)) := by
          rw [← Real.rpow_add hNpos]
      _ = N ^ μ2 := by congr 1
  have h1 : C * (N * fanScale N ^ 2) ^ (d - 1) * N ^ (-(1 / 50 : ℝ)) ≤
      (1 / 2) * N ^ (-(1 / 60 : ℝ)) := by
    have hle : (2 * C) * N ^ μ1 ≤ N ^ (-(1 / 60 : ℝ)) := hEv1 N hA1
    calc C * (N * fanScale N ^ 2) ^ (d - 1) * N ^ (-(1 / 50 : ℝ))
        = C * ((N * fanScale N ^ 2) ^ (d - 1) * N ^ (-(1 / 50 : ℝ))) := by ring
      _ ≤ C * N ^ μ1 := mul_le_mul_of_nonneg_left hfirst hC
      _ = (1 / 2) * ((2 * C) * N ^ μ1) := by ring
      _ ≤ (1 / 2) * N ^ (-(1 / 60 : ℝ)) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
  have h2 : C * (N * fanScale N ^ 2) ^ (d - 1) * (fanScale N * N ^ (6 / 50 : ℝ)) ≤
      (1 / 2) * N ^ (-(1 / 60 : ℝ)) := by
    have hle : (2 * C) * N ^ μ2 ≤ N ^ (-(1 / 60 : ℝ)) := hEv2 N hA2
    calc C * (N * fanScale N ^ 2) ^ (d - 1) * (fanScale N * N ^ (6 / 50 : ℝ))
        = C * ((N * fanScale N ^ 2) ^ (d - 1) * (fanScale N * N ^ (6 / 50 : ℝ))) := by
          ring
      _ ≤ C * N ^ μ2 := mul_le_mul_of_nonneg_left hsecond hC
      _ = (1 / 2) * ((2 * C) * N ^ μ2) := by ring
      _ ≤ (1 / 2) * N ^ (-(1 / 60 : ℝ)) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
  have hsplit : C * (N * fanScale N ^ 2) ^ (d - 1) *
        (N ^ (-(1 / 50 : ℝ)) + fanScale N * N ^ (6 / 50 : ℝ)) =
      C * (N * fanScale N ^ 2) ^ (d - 1) * N ^ (-(1 / 50 : ℝ)) +
        C * (N * fanScale N ^ 2) ^ (d - 1) * (fanScale N * N ^ (6 / 50 : ℝ)) := by
    ring
  rw [hsplit]
  linarith [h1, h2]

/-- Summing the `299` lengths from `2` to `300` turns `N^{-1/60}` into `N^{-1/80}`. -/
theorem eventually_fan_length_sum_slow :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N →
      (299 : ℝ) * N ^ (-(1 / 60 : ℝ)) ≤ N ^ (-(1 / 80 : ℝ)) :=
  eventually_const_mul_rpow_le (μ := -(1 / 60 : ℝ)) (ν := -(1 / 80 : ℝ)) (C := 299)
    (by norm_num) (by norm_num)

/-- `m = 80 (C₄ + 2) + 1` disjoint copies beat `N^{C₄}` endpoint pairs. -/
def fanCount80 (C4 : ℕ) : ℕ := 80 * (C4 + 2) + 1

/-- `M₀ = m₀ + m` for this counting exponent. -/
def fanM0_80 (C4 : ℕ) : ℕ := m0 + fanCount80 C4

theorem fan_tuple_union_bound_80 (C4 m : ℕ) (hm : 80 * (C4 + 2) + 1 ≤ m)
    (N : ℝ) (hN : 1 ≤ N) :
    N ^ (C4 : ℝ) * (N ^ (-(1 / 80 : ℝ))) ^ m ≤ N ^ (-(2 : ℝ)) := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
  refine Real.rpow_le_rpow_of_exponent_le hN ?_
  have hmR : (80 * (C4 + 2) + 1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

theorem fan_paths_le_80 (C4 mEx mOrd : ℕ) (hEx : mEx ≤ m0 - 1) (hOrd : mOrd < fanCount80 C4) :
    mEx + mOrd ≤ fanM0_80 C4 := by
  unfold fanM0_80
  have hm0 : 1 ≤ m0 := one_le_m0
  have hc : 1 ≤ fanCount80 C4 := by
    unfold fanCount80
    omega
  omega

/-- At most `m₀ - 1` exceptional paths and fewer than `fanCount80` ordinary paths. -/
theorem fan_bad_probability_80 (C4 : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ} (hN : 1 ≤ N) {X : Ω → ℝ}
    (hnn : ∀ ω, 0 ≤ X ω) (hint : Integrable X P)
    (hE : ∫ ω, X ω ∂P ≤ N ^ (C4 : ℝ) * (N ^ (-(1 / 80 : ℝ))) ^ fanCount80 C4) :
    P.real {ω | 1 ≤ X ω} ≤ N ^ (-(2 : ℝ)) := by
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all P hnn) hint (1 : ℝ)
  have hunion := fan_tuple_union_bound_80 C4 (fanCount80 C4) (by simp [fanCount80]) N hN
  have hprob : P.real {ω | 1 ≤ X ω} ≤ ∫ ω, X ω ∂P := by
    simpa using hmark
  exact hprob.trans (hE.trans hunion)

/-! ### One characteristic against a fixed Lipschitz probe -/

lemma ceil_div_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Nat.ceil (1 / δ) : ℝ) + 1 ≤ 3 / δ := by
  have hx : 1 ≤ 1 / δ := by
    rw [one_le_div hδ]
    exact hδ1
  have hceil : (Nat.ceil (1 / δ) : ℝ) < 1 / δ + 1 :=
    Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / δ)
  have hstep : (Nat.ceil (1 / δ) : ℝ) + 1 ≤ 1 / δ + 2 := by linarith
  have h2 : 1 / δ + 2 ≤ 3 / δ := by
    have htwo : 2 ≤ 2 / δ := by
      rw [le_div_iff₀ hδ]
      nlinarith
    have hsum : 1 / δ + 2 / δ = 3 / δ := by
      field_simp [hδ.ne']
      norm_num
    linarith
  exact hstep.trans h2

/-- Speed of one characteristic on the support of `f 0`. -/
lemma fan_char_speed (B : VlasovBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (ω : Ω) (j : Fin N)
    (hsupp : ‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T) :
    ‖S.U j t ω‖ ≤ B.C0 + B.Emax := by
  have hU := S.U_sub j ω ht
  have hnorm : ‖S.U j t ω - (S.Z j ω).2‖ ≤ B.Emax * t := by
    rw [hU]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := B.Emax)
      (f := fun u => B.E u (S.Y j u ω)) (fun u hu => by
        have hu' : u ∈ Icc (0 : ℝ) B.T := by
          rw [uIoc_of_le ht.1] at hu
          exact ⟨hu.1.le, le_trans hu.2 ht.2⟩
        exact B.hE_bound u hu' _)
    simpa [abs_of_nonneg ht.1] using hint
  have hz : ‖(S.Z j ω).2‖ ≤ B.C0 := by linarith [norm_nonneg (S.Z j ω).1]
  have htri : ‖S.U j t ω‖ ≤ ‖(S.Z j ω).2‖ + ‖S.U j t ω - (S.Z j ω).2‖ := by
    have h := norm_add_le (S.Z j ω).2 (S.U j t ω - (S.Z j ω).2)
    have heq : (S.Z j ω).2 + (S.U j t ω - (S.Z j ω).2) = S.U j t ω := by abel
    rw [heq] at h
    exact h
  have ht1 : t ≤ 1 := ht.2.trans B.hT_le_one
  have hE : 0 ≤ B.Emax := B.hEmax
  nlinarith

/-- Position and velocity increments of one characteristic on the support of `f 0`. -/
lemma fan_char_lip (B : VlasovBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (ω : Ω) (j : Fin N)
    (hsupp : ‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) B.T) (ht₂ : t₂ ∈ Icc (0 : ℝ) B.T) (hle : t₁ ≤ t₂) :
    ‖S.Y j t₂ ω - S.Y j t₁ ω‖ ≤ (B.C0 + B.Emax) * (t₂ - t₁) ∧
      ‖S.U j t₂ ω - S.U j t₁ ω‖ ≤ B.Emax * (t₂ - t₁) := by
  have hcontE : ContinuousOn (fun u => B.E u (S.Y j u ω)) (Icc (0 : ℝ) B.T) :=
    B.hE_cont.comp (continuousOn_id.prodMk (S.continuousOn_Y j ω)) (fun u hu => ⟨hu, trivial⟩)
  have hcontU : ContinuousOn (fun u => S.U j u ω) (Icc (0 : ℝ) B.T) := S.continuousOn_U j ω
  have hU_diff : S.U j t₂ ω - S.U j t₁ ω = ∫ u in t₁..t₂, B.E u (S.Y j u ω) := by
    have h1 := S.U_sub j ω ht₁
    have h2 := S.U_sub j ω ht₂
    have ha : IntervalIntegrable (fun u => B.E u (S.Y j u ω)) volume 0 t₁ :=
      (hcontE.mono (Icc_subset_Icc_right ht₁.2)).intervalIntegrable_of_Icc ht₁.1
    have hab : IntervalIntegrable (fun u => B.E u (S.Y j u ω)) volume t₁ t₂ :=
      (hcontE.mono (Icc_subset_Icc ht₁.1 ht₂.2)).intervalIntegrable_of_Icc hle
    have h3 := eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals ha hab)
    rw [h3, ← h1, ← h2]
    abel
  have hU_bound : ‖S.U j t₂ ω - S.U j t₁ ω‖ ≤ B.Emax * (t₂ - t₁) := by
    rw [hU_diff]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂) (C := B.Emax)
      (f := fun u => B.E u (S.Y j u ω)) (fun u hu => by
        have hu' : u ∈ Icc (0 : ℝ) B.T := by
          rw [uIoc_of_le hle] at hu
          exact ⟨le_trans ht₁.1 hu.1.le, le_trans hu.2 ht₂.2⟩
        exact B.hE_bound u hu' _)
    simpa [abs_of_nonneg (sub_nonneg.mpr hle)] using hint
  have hY_diff : S.Y j t₂ ω - S.Y j t₁ ω = ∫ u in t₁..t₂, S.U j u ω := by
    have h1 := S.Y_sub j ω ht₁
    have h2 := S.Y_sub j ω ht₂
    have ha : IntervalIntegrable (fun u => S.U j u ω) volume 0 t₁ :=
      (hcontU.mono (Icc_subset_Icc_right ht₁.2)).intervalIntegrable_of_Icc ht₁.1
    have hab : IntervalIntegrable (fun u => S.U j u ω) volume t₁ t₂ :=
      (hcontU.mono (Icc_subset_Icc ht₁.1 ht₂.2)).intervalIntegrable_of_Icc hle
    have h3 := eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals ha hab)
    rw [h3, ← h1, ← h2]
    abel
  have hY_bound : ‖S.Y j t₂ ω - S.Y j t₁ ω‖ ≤ (B.C0 + B.Emax) * (t₂ - t₁) := by
    rw [hY_diff]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂)
      (C := B.C0 + B.Emax) (f := fun u => S.U j u ω) (fun u hu => by
        have hu' : u ∈ Icc (0 : ℝ) B.T := by
          rw [uIoc_of_le hle] at hu
          exact ⟨le_trans ht₁.1 hu.1.le, le_trans hu.2 ht₂.2⟩
        exact fan_char_speed B S ω j hsupp hu')
    simpa [abs_of_nonneg (sub_nonneg.mpr hle)] using hint
  exact ⟨hY_bound, hU_bound⟩

/-- A finite grid of phase balls has probability at most the sum of the ball bounds. -/
theorem fan_grid_probe_prob (B : VlasovBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (j : Fin N) (X X' : ℝ → R3)
    {n : ℕ} (t : Fin n → ℝ) {rpos rvel : ℝ}
    (ht : ∀ k, t k ∈ Icc (0 : ℝ) B.T) (hrpos : 0 ≤ rpos) (hrvel : 0 ≤ rvel) :
    S.P.real (⋃ k : Fin n, {ω | probeR X (fun u => S.Y j u ω) (t k) ≤ rpos ∧
        ‖X' (t k) - S.U j (t k) ω‖ ≤ rvel}) ≤
      (n : ℝ) * (B.Cf * ((4 * Real.pi / 3) ^ 2) * rpos ^ 3 * rvel ^ 3) := by
  let F : Fin n → Set Ω := fun k =>
    {ω | probeR X (fun u => S.Y j u ω) (t k) ≤ rpos ∧
      ‖X' (t k) - S.U j (t k) ω‖ ≤ rvel}
  have hF : ∀ k, S.P.real (F k) ≤
      B.Cf * ((4 * Real.pi / 3) ^ 2) * rpos ^ 3 * rvel ^ 3 :=
    fun k => fan_left_endpoint_prob B S j X X' (ht k) hrpos hrvel
  have hunion := measureReal_iUnion_fintype_le (μ := S.P) F
  have hsum : ∑ k, S.P.real (F k) ≤
      ∑ k : Fin n, B.Cf * ((4 * Real.pi / 3) ^ 2) * rpos ^ 3 * rvel ^ 3 :=
    Finset.sum_le_sum fun k _ => hF k
  have hconst : ∑ k : Fin n, B.Cf * ((4 * Real.pi / 3) ^ 2) * rpos ^ 3 * rvel ^ 3 =
      (n : ℝ) * (B.Cf * ((4 * Real.pi / 3) ^ 2) * rpos ^ 3 * rvel ^ 3) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact hunion.trans (hsum.trans_eq hconst)

/-- Step `δ = min(Q, p / Lip)` produces at most `3/δ` grid times, and the resulting
ball probability is `O(b³/Q + Lip · b² Q)` when `p Q = b`. -/
theorem fan_scale_grid_prob (B : VlasovBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (j : Fin N) (X X' : ℝ → R3)
    {p Q Lip M Bscale : ℝ} (hp : 0 < p) (hQ : 0 < Q) (hQ1 : Q ≤ 1) (_hp1 : p ≤ 1)
    (hLip : 1 ≤ Lip) (hM : 0 ≤ M) (hpQ : p * Q = Bscale) :
    let δ := min Q (p / Lip)
    let n := Nat.ceil (1 / δ) + 1
    let t : Fin n → ℝ := fun k => min ((k : ℝ) * δ) B.T
    S.P.real (⋃ k, {ω | probeR X (fun u => S.Y j u ω) (t k) ≤ 2 * p ∧
        ‖X' (t k) - S.U j (t k) ω‖ ≤ M * Q}) ≤
      3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) *
        (Bscale ^ 3 / Q + Lip * Bscale ^ 2 * Q) := by
  intro δ n t
  have hLippos : 0 < Lip := lt_of_lt_of_le zero_lt_one hLip
  have hδpos : 0 < δ := lt_min hQ (div_pos hp hLippos)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans hQ1
  have hn : (n : ℝ) ≤ 3 / δ := by
    simpa [n] using ceil_div_le hδpos hδ1
  have ht : ∀ k, t k ∈ Icc (0 : ℝ) B.T := by
    intro k
    refine ⟨?_, min_le_right _ _⟩
    exact le_min (mul_nonneg (Nat.cast_nonneg _) hδpos.le) B.hT.le
  have hrpos : 0 ≤ 2 * p := by linarith
  have hrvel : 0 ≤ M * Q := mul_nonneg hM hQ.le
  have hprob := fan_grid_probe_prob B S j X X' t ht hrpos hrvel
  have hinv : 1 / δ ≤ 1 / Q + Lip / p := by
    rcases le_total Q (p / Lip) with hle | hge
    · have hδeq : δ = Q := min_eq_left hle
      rw [hδeq]
      exact le_add_of_nonneg_right (div_nonneg hLippos.le hp.le)
    · have hδeq : δ = p / Lip := min_eq_right hge
      rw [hδeq]
      have hflip : 1 / (p / Lip) = Lip / p := by field_simp [hp.ne', hLippos.ne']
      rw [hflip]
      exact le_add_of_nonneg_left (div_nonneg zero_le_one hQ.le)
  have hcube : (2 * p) ^ 3 * (M * Q) ^ 3 = 8 * M ^ 3 * Bscale ^ 3 := by
    have hpow : (2 * p) ^ 3 = 8 * p ^ 3 := by ring
    have hMQ : (M * Q) ^ 3 = M ^ 3 * Q ^ 3 := by ring
    have hb : p ^ 3 * Q ^ 3 = Bscale ^ 3 := by
      calc p ^ 3 * Q ^ 3 = (p * Q) ^ 3 := by ring
        _ = Bscale ^ 3 := by rw [hpQ]
    rw [hpow, hMQ]
    calc 8 * p ^ 3 * (M ^ 3 * Q ^ 3) = 8 * M ^ 3 * (p ^ 3 * Q ^ 3) := by ring
      _ = 8 * M ^ 3 * Bscale ^ 3 := by rw [hb]
  have hfactor : (n : ℝ) * (B.Cf * ((4 * Real.pi / 3) ^ 2) * (2 * p) ^ 3 * (M * Q) ^ 3) ≤
      3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) *
        (Bscale ^ 3 / Q + Lip * Bscale ^ 2 * Q) := by
    have hK : 0 ≤ B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3 := by
      have hπ : 0 ≤ (4 * Real.pi / 3) ^ 2 := sq_nonneg _
      have hM3 : 0 ≤ M ^ 3 := pow_nonneg hM 3
      exact mul_nonneg (mul_nonneg (mul_nonneg B.hCf.le hπ) (by norm_num)) hM3
    have hBnn : 0 ≤ Bscale ^ 3 := by
      have hB : 0 ≤ Bscale := by
        rw [← hpQ]
        exact mul_nonneg hp.le hQ.le
      exact pow_nonneg hB 3
    have hcoeff : (n : ℝ) * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) ≤
        (3 / δ) * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) :=
      mul_le_mul_of_nonneg_right hn hK
    have h3 : (0 : ℝ) ≤ 3 := by norm_num
    have hstep : 3 / δ ≤ 3 * (1 / Q + Lip / p) := by
      calc 3 / δ = 3 * (1 / δ) := by ring
        _ ≤ 3 * (1 / Q + Lip / p) := mul_le_mul_of_nonneg_left hinv h3
    have hδcoeff : (3 / δ) * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) ≤
        (3 * (1 / Q + Lip / p)) * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) :=
      mul_le_mul_of_nonneg_right hstep hK
    have hdiv : Bscale ^ 3 / p = Bscale ^ 2 * Q := by
      have hB : Bscale = p * Q := hpQ.symm
      rw [hB]
      field_simp [hp.ne']
    calc (n : ℝ) * (B.Cf * ((4 * Real.pi / 3) ^ 2) * (2 * p) ^ 3 * (M * Q) ^ 3)
        = (n : ℝ) * (B.Cf * ((4 * Real.pi / 3) ^ 2) * ((2 * p) ^ 3 * (M * Q) ^ 3)) := by ring
      _ = (n : ℝ) * (B.Cf * ((4 * Real.pi / 3) ^ 2) * (8 * M ^ 3 * Bscale ^ 3)) := by rw [hcube]
      _ = (n : ℝ) * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) * Bscale ^ 3 := by ring
      _ ≤ (3 / δ) * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) * Bscale ^ 3 :=
          mul_le_mul_of_nonneg_right hcoeff hBnn
      _ ≤ (3 * (1 / Q + Lip / p)) * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) *
            Bscale ^ 3 := mul_le_mul_of_nonneg_right hδcoeff hBnn
      _ = 3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) *
            ((1 / Q) * Bscale ^ 3 + (Lip / p) * Bscale ^ 3) := by ring
      _ = 3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) *
            (Bscale ^ 3 / Q + Lip * (Bscale ^ 3 / p)) := by ring
      _ = 3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) *
            (Bscale ^ 3 / Q + Lip * (Bscale ^ 2 * Q)) := by rw [hdiv]
      _ = 3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) *
            (Bscale ^ 3 / Q + Lip * Bscale ^ 2 * Q) := by ring
  exact hprob.trans hfactor

/-! ### Dyadic sum from `√b` up to a velocity cutoff -/

lemma fan_geom_pow_two (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 : ℝ) ^ k = (2 : ℝ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

lemma fan_rpow_five_halves {b : ℝ} (hb : 0 < b) :
    b ^ (5 / 2 : ℝ) = b ^ 2 * Real.sqrt b := by
  rw [Real.sqrt_eq_rpow, show (b ^ 2 : ℝ) = b ^ (2 : ℝ) from (Real.rpow_natCast b 2).symm,
    ← Real.rpow_add hb]
  congr 1
  ring

/-- `∑_{k < n} √b · 2ᵏ ≤ 2u` once every included scale is at most `u`. -/
lemma fan_dyadic_Q_sum {b u : ℝ} (_hb : 0 < b) (_hu : 0 < u) (_hsqrt : Real.sqrt b ≤ u)
    (n : ℕ) (hn : ∀ k, k < n → Real.sqrt b * (2 : ℝ) ^ k ≤ u) :
    ∑ k ∈ Finset.range n, Real.sqrt b * (2 : ℝ) ^ k ≤ 2 * u := by
  rcases n.eq_zero_or_pos with rfl | hn0
  · simp
    linarith
  · have hlast : Real.sqrt b * (2 : ℝ) ^ (n - 1) ≤ u := hn (n - 1) (Nat.sub_one_lt_of_lt hn0)
    have hsum := fan_geom_pow_two n
    have hmul : ∑ k ∈ Finset.range n, Real.sqrt b * (2 : ℝ) ^ k =
        Real.sqrt b * ((2 : ℝ) ^ n - 1) := by
      rw [← Finset.mul_sum, hsum]
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ n =>
        rw [Nat.succ_sub_one, pow_succ]
        ring
    have hs : 0 ≤ Real.sqrt b := Real.sqrt_nonneg _
    have hstep : Real.sqrt b * ((2 : ℝ) ^ n - 1) ≤ Real.sqrt b * (2 : ℝ) ^ n := by
      refine mul_le_mul_of_nonneg_left ?_ hs
      have h2n : 0 ≤ (2 : ℝ) ^ n := pow_nonneg (by norm_num) _
      linarith
    calc ∑ k ∈ Finset.range n, Real.sqrt b * (2 : ℝ) ^ k
        = Real.sqrt b * ((2 : ℝ) ^ n - 1) := hmul
      _ ≤ Real.sqrt b * (2 : ℝ) ^ n := hstep
      _ = 2 * (Real.sqrt b * (2 : ℝ) ^ (n - 1)) := by rw [hpow]; ring
      _ ≤ 2 * u := mul_le_mul_of_nonneg_left hlast (by norm_num)

/-- `b^{5/2} ≤ b² u` once `√b ≤ u`. -/
lemma fan_five_halves_le_cutoff {b u : ℝ} (hb : 0 < b) (hsqrt : Real.sqrt b ≤ u) :
    b ^ (5 / 2 : ℝ) ≤ b ^ 2 * u := by
  rw [fan_rpow_five_halves hb]
  exact mul_le_mul_of_nonneg_left hsqrt (pow_nonneg hb.le 2)

/-- Summing `b³/Q + Lip · b² Q` over the dyadic scales `Q ≤ u` costs `(2 + 2 Lip) b² u`. -/
lemma fan_scale_mass_sum {b u Lip : ℝ} (hb : 0 < b) (hu : 0 < u) (hLip : 0 ≤ Lip)
    (hsqrt : Real.sqrt b ≤ u) (n : ℕ)
    (hn : ∀ k, k < n → Real.sqrt b * (2 : ℝ) ^ k ≤ u) :
    ∑ k ∈ Finset.range n,
        (b ^ 3 / (Real.sqrt b * (2 : ℝ) ^ k) +
          Lip * b ^ 2 * (Real.sqrt b * (2 : ℝ) ^ k)) ≤
      (2 + 2 * Lip) * b ^ 2 * u := by
  have hsplit : ∑ k ∈ Finset.range n,
        (b ^ 3 / (Real.sqrt b * (2 : ℝ) ^ k) +
          Lip * b ^ 2 * (Real.sqrt b * (2 : ℝ) ^ k)) =
      ∑ k ∈ Finset.range n, b ^ 3 / (Real.sqrt b * (2 : ℝ) ^ k) +
        ∑ k ∈ Finset.range n, Lip * b ^ 2 * (Real.sqrt b * (2 : ℝ) ^ k) := by
    exact Finset.sum_add_distrib
  have hhead := fan_dyadic_untested hb n
  have htail : ∑ k ∈ Finset.range n, Lip * b ^ 2 * (Real.sqrt b * (2 : ℝ) ^ k) =
      Lip * b ^ 2 * ∑ k ∈ Finset.range n, Real.sqrt b * (2 : ℝ) ^ k := by
    rw [Finset.mul_sum]
  have hQ := fan_dyadic_Q_sum hb hu hsqrt n hn
  have hb2 : 0 ≤ b ^ 2 := pow_nonneg hb.le 2
  have hLipb : 0 ≤ Lip * b ^ 2 := mul_nonneg hLip hb2
  have htail_le : ∑ k ∈ Finset.range n, Lip * b ^ 2 * (Real.sqrt b * (2 : ℝ) ^ k) ≤
      Lip * b ^ 2 * (2 * u) := by
    rw [htail]
    exact mul_le_mul_of_nonneg_left hQ hLipb
  have hfive := fan_five_halves_le_cutoff hb hsqrt
  have hhead_le : ∑ k ∈ Finset.range n, b ^ 3 / (Real.sqrt b * (2 : ℝ) ^ k) ≤
      2 * b ^ 2 * u := by
    calc ∑ k ∈ Finset.range n, b ^ 3 / (Real.sqrt b * (2 : ℝ) ^ k)
        ≤ 2 * b ^ (5 / 2 : ℝ) := hhead
      _ ≤ 2 * (b ^ 2 * u) := mul_le_mul_of_nonneg_left hfive (by norm_num)
      _ = 2 * b ^ 2 * u := by ring
  rw [hsplit]
  calc ∑ k ∈ Finset.range n, b ^ 3 / (Real.sqrt b * (2 : ℝ) ^ k) +
        ∑ k ∈ Finset.range n, Lip * b ^ 2 * (Real.sqrt b * (2 : ℝ) ^ k)
      ≤ 2 * b ^ 2 * u + Lip * b ^ 2 * (2 * u) := add_le_add hhead_le htail_le
    _ = (2 + 2 * Lip) * b ^ 2 * u := by ring

/-- Every index below `⌊log₂(u/√b)⌋ + 1` has scale `√b · 2ᵏ ≤ u`. -/
lemma fan_dyadic_in_range {b u : ℝ} (hb : 0 < b) (hsqrt : Real.sqrt b ≤ u)
    {k n : ℕ} (hn : n = Nat.floor (Real.logb 2 (u / Real.sqrt b)) + 1) (hk : k < n) :
    Real.sqrt b * (2 : ℝ) ^ k ≤ u := by
  have hspos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hrpos : 0 < u / Real.sqrt b := div_pos (lt_of_lt_of_le hspos hsqrt) hspos
  have hr : 1 ≤ u / Real.sqrt b := (one_le_div hspos).mpr hsqrt
  have hlog : 0 ≤ Real.log (u / Real.sqrt b) := Real.log_nonneg hr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : 0 ≤ Real.logb 2 (u / Real.sqrt b) := by
    rw [Real.logb]
    exact div_nonneg hlog hlog2.le
  have hkR : (k : ℝ) ≤ Real.logb 2 (u / Real.sqrt b) := by
    have hk' : k ≤ Nat.floor (Real.logb 2 (u / Real.sqrt b)) := by omega
    calc (k : ℝ) ≤ (Nat.floor (Real.logb 2 (u / Real.sqrt b)) : ℝ) := by exact_mod_cast hk'
      _ ≤ Real.logb 2 (u / Real.sqrt b) := Nat.floor_le hlogb
  have h2k : (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 (u / Real.sqrt b) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hkR
  have hlogeq : (2 : ℝ) ^ Real.logb 2 (u / Real.sqrt b) = u / Real.sqrt b :=
    Real.rpow_logb (by norm_num) (by norm_num) hrpos
  have hpow : (2 : ℝ) ^ k ≤ u / Real.sqrt b := by
    rw [← Real.rpow_natCast]
    exact h2k.trans_eq hlogeq
  calc Real.sqrt b * (2 : ℝ) ^ k ≤ Real.sqrt b * (u / Real.sqrt b) :=
        mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
    _ = u := by field_simp [hspos.ne']

/-- `√(fanScale N) = N^{-1/4 + (3/2) γ₀} ≤ N^{-1/50}` for `N ≥ 1`. -/
lemma fan_sqrt_scale_le_cutoff {N : ℝ} (hN : 1 ≤ N) :
    Real.sqrt (fanScale N) ≤ N ^ (-(1 / 50 : ℝ)) := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  unfold fanScale
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
  have hexp : (-(1 / 2 : ℝ) + 3 * gamma0) * (1 / 2) ≤ -(1 / 50 : ℝ) := by
    rw [show gamma0 = (10 : ℝ) ^ (-(7 : ℤ)) from rfl]
    norm_num
  exact Real.rpow_le_rpow_of_exponent_le hN hexp

/-- The grid cover at scales `p` and `Q`, with step `min(Q, p / Lip)`. -/
noncomputable def fanGridCover {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (j : Fin N) (X X' : ℝ → R3)
    (p Q Lip M : ℝ) : Set Ω :=
  let δ := min Q (p / Lip)
  let n := Nat.ceil (1 / δ) + 1
  let t : Fin n → ℝ := fun k => min ((k : ℝ) * δ) B.T
  ⋃ k, {ω | probeR X (fun u => S.Y j u ω) (t k) ≤ 2 * p ∧
    ‖X' (t k) - S.U j (t k) ω‖ ≤ M * Q}

theorem fan_grid_cover_prob (B : VlasovBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (j : Fin N) (X X' : ℝ → R3)
    {p Q Lip M Bscale : ℝ} (hp : 0 < p) (hQ : 0 < Q) (hQ1 : Q ≤ 1) (hp1 : p ≤ 1)
    (hLip : 1 ≤ Lip) (hM : 0 ≤ M) (hpQ : p * Q = Bscale) :
    S.P.real (fanGridCover S j X X' p Q Lip M) ≤
      3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) *
        (Bscale ^ 3 / Q + Lip * Bscale ^ 2 * Q) := by
  simpa [fanGridCover] using
    fan_scale_grid_prob B S j X X' hp hQ hQ1 hp1 hLip hM hpQ

/-- Union of the grid covers on the dyadic velocities `√b · 2ᵏ ≤ u`. -/
noncomputable def fanDyadicCover {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (j : Fin N) (X X' : ℝ → R3)
    (b u Lip M : ℝ) : Set Ω :=
  let n := Nat.floor (Real.logb 2 (u / Real.sqrt b)) + 1
  ⋃ k : Fin n, fanGridCover S j X X'
    (b / (Real.sqrt b * (2 : ℝ) ^ (k : ℕ))) (Real.sqrt b * (2 : ℝ) ^ (k : ℕ)) Lip M

/-- A fresh characteristic meets a fixed probe at some dyadic scale `Q ≤ u`,
with `p Q = b`, with probability `O(b² u)`. The same bound with `u = 1` is `O(b²)`. -/
theorem fan_dyadic_cover_prob (B : VlasovBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (j : Fin N) (X X' : ℝ → R3)
    {b u Lip M : ℝ} (hb : 0 < b) (hu : 0 < u) (hu1 : u ≤ 1) (hb1 : b ≤ 1)
    (hsqrt : Real.sqrt b ≤ u) (hLip : 1 ≤ Lip) (hM : 0 ≤ M) :
    S.P.real (fanDyadicCover S j X X' b u Lip M) ≤
      3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) *
        (2 + 2 * Lip) * b ^ 2 * u := by
  let n := Nat.floor (Real.logb 2 (u / Real.sqrt b)) + 1
  let Q : ℕ → ℝ := fun k => Real.sqrt b * (2 : ℝ) ^ k
  let cover : Fin n → Set Ω := fun k =>
    fanGridCover S j X X' (b / Q k) (Q k) Lip M
  have hsqrt_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hQpos : ∀ k, 0 < Q k := fun k =>
    mul_pos hsqrt_pos (pow_pos (by norm_num) _)
  have hQin : ∀ k : Fin n, Q k ≤ u := fun k =>
    fan_dyadic_in_range hb hsqrt (n := n) rfl k.isLt
  have hQ1 : ∀ k : Fin n, Q k ≤ 1 := fun k => (hQin k).trans hu1
  have hb_le_sqrt : b ≤ Real.sqrt b := by
    have hsq : b ^ 2 ≤ b := by nlinarith [hb.le, hb1]
    conv_lhs => rw [← Real.sqrt_sq hb.le]
    exact Real.sqrt_le_sqrt hsq
  have hbp : ∀ k : Fin n, b ≤ Q k := fun k => by
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℕ) := one_le_pow₀ (by norm_num)
    have hQge : Real.sqrt b ≤ Q k := by
      unfold Q
      exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hone
    exact hb_le_sqrt.trans hQge
  have hp : ∀ k : Fin n, 0 < b / Q k := fun k => div_pos hb (hQpos k)
  have hp1 : ∀ k : Fin n, b / Q k ≤ 1 := fun k => (div_le_one (hQpos k)).mpr (hbp k)
  have hpQ : ∀ k : Fin n, (b / Q k) * Q k = b := fun k => by
    field_simp [(hQpos k).ne']
  have hone : ∀ k : Fin n,
      S.P.real (cover k) ≤
        3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) *
          (b ^ 3 / Q k + Lip * b ^ 2 * Q k) := by
    intro k
    have hbound := fan_grid_cover_prob B S j X X' (hp k) (hQpos k) (hQ1 k) (hp1 k)
      hLip hM (hpQ k)
    simpa [cover, Q] using hbound
  have hunion := measureReal_iUnion_fintype_le (μ := S.P) cover
  have hK : 0 ≤ 3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) := by
    have hπ : 0 ≤ (4 * Real.pi / 3) ^ 2 := sq_nonneg _
    have hM3 : 0 ≤ M ^ 3 := pow_nonneg hM 3
    have h8 : (0 : ℝ) ≤ 8 := by norm_num
    have h3 : (0 : ℝ) ≤ 3 := by norm_num
    exact mul_nonneg h3 (mul_nonneg (mul_nonneg (mul_nonneg B.hCf.le hπ) h8) hM3)
  have hsum_le : ∑ k : Fin n, S.P.real (cover k) ≤
      ∑ k : Fin n, 3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) *
        (b ^ 3 / Q k + Lip * b ^ 2 * Q k) :=
    Finset.sum_le_sum fun k _ => hone k
  have hfactor : ∑ k : Fin n, 3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) *
        (b ^ 3 / Q k + Lip * b ^ 2 * Q k) =
      (3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3)) *
        ∑ k : Fin n, (b ^ 3 / Q k + Lip * b ^ 2 * Q k) := by
    rw [Finset.mul_sum]
  have hre : ∑ k : Fin n, (b ^ 3 / Q k + Lip * b ^ 2 * Q k) =
      ∑ k ∈ Finset.range n, (b ^ 3 / Q k + Lip * b ^ 2 * Q k) := by
    simpa [Q] using Fin.sum_univ_eq_sum_range
      (fun k => b ^ 3 / (Real.sqrt b * (2 : ℝ) ^ k) +
        Lip * b ^ 2 * (Real.sqrt b * (2 : ℝ) ^ k)) n
  have hmass := fan_scale_mass_sum hb hu (le_trans zero_le_one hLip) hsqrt n
    (fun k hk => fan_dyadic_in_range hb hsqrt (n := n) rfl hk)
  have hmass' : ∑ k : Fin n, (b ^ 3 / Q k + Lip * b ^ 2 * Q k) ≤
      (2 + 2 * Lip) * b ^ 2 * u := by
    rw [hre]
    simpa [Q] using hmass
  have hscaled : (3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3)) *
        ∑ k : Fin n, (b ^ 3 / Q k + Lip * b ^ 2 * Q k) ≤
      (3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3)) *
        ((2 + 2 * Lip) * b ^ 2 * u) :=
    mul_le_mul_of_nonneg_left hmass' hK
  have hassoc : (3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3)) *
        ((2 + 2 * Lip) * b ^ 2 * u) =
      3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) *
        (2 + 2 * Lip) * b ^ 2 * u := by ring
  have hcover : fanDyadicCover S j X X' b u Lip M = ⋃ k : Fin n, cover k := by
    simp [fanDyadicCover, cover, n, Q]
  rw [hcover]
  exact hunion.trans (hsum_le.trans ((hfactor.symm ▸ hscaled).trans_eq hassoc))

/-- At the paper scales `b = fanScale N` and `u = N^{-1/50}`, the dyadic cover has
probability `O(b² u)`. -/
theorem fan_slow_characteristic_prob (B : VlasovBackground) {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (S : CharacteristicSample B N Ω) (j : Fin N) (X X' : ℝ → R3)
    {Lip M : ℝ} (hLip : 1 ≤ Lip) (hM : 0 ≤ M) (hN : 1 ≤ N) :
    let b := fanScale (N : ℝ)
    let u := (N : ℝ) ^ (-(1 / 50 : ℝ))
    S.P.real (fanDyadicCover S j X X' b u Lip M) ≤
      3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) *
        (2 + 2 * Lip) * b ^ 2 * u := by
  intro b u
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hb : 0 < b := by
    unfold b fanScale
    exact Real.rpow_pos_of_pos hNpos _
  have hu : 0 < u := Real.rpow_pos_of_pos hNpos _
  have hu1 : u ≤ 1 := by
    unfold u
    exact Real.rpow_le_one_of_one_le_of_nonpos hNr (by norm_num)
  have hb1 : b ≤ 1 := fanScale_le_one hNr
  have hsqrt : Real.sqrt b ≤ u := by
    simpa [b, u] using fan_sqrt_scale_le_cutoff hNr
  exact fan_dyadic_cover_prob B S j X X' hb hu hu1 hb1 hsqrt hLip hM

/-! ### The same cover, read on phase space -/

/-- Grid ball in the initial phase space of one characteristic. -/
def fanPhaseBall (B : VlasovBackground) (X X' : ℝ → R3) (t rpos rvel : ℝ) : Set PhasePoint :=
  {z | ‖X t - (B.Φ t z).1‖ ≤ rpos ∧ ‖X' t - (B.Φ t z).2‖ ≤ rvel}

lemma fanPhaseBall_measurable (B : VlasovBackground) (X X' : ℝ → R3) (t rpos rvel : ℝ) :
    MeasurableSet (fanPhaseBall B X X' t rpos rvel) := by
  have hpos : Measurable fun z : PhasePoint => ‖X t - (B.Φ t z).1‖ :=
    continuous_norm.measurable.comp (measurable_const.sub (measurable_fst.comp (B.hΦ_meas t)))
  have hvel : Measurable fun z : PhasePoint => ‖X' t - (B.Φ t z).2‖ :=
    continuous_norm.measurable.comp (measurable_const.sub (measurable_snd.comp (B.hΦ_meas t)))
  have hset : fanPhaseBall B X X' t rpos rvel =
      {z | ‖X t - (B.Φ t z).1‖ ≤ rpos} ∩ {z | ‖X' t - (B.Φ t z).2‖ ≤ rvel} := by
    ext z
    simp [fanPhaseBall]
  rw [hset]
  exact (measurableSet_le hpos measurable_const).inter (measurableSet_le hvel measurable_const)

/-- The grid cover as a set of initial phase points. -/
noncomputable def fanPhaseGrid (B : VlasovBackground) (X X' : ℝ → R3) (p Q Lip M : ℝ) :
    Set PhasePoint :=
  let δ := min Q (p / Lip)
  let n := Nat.ceil (1 / δ) + 1
  let t : Fin n → ℝ := fun k => min ((k : ℝ) * δ) B.T
  ⋃ k, fanPhaseBall B X X' (t k) (2 * p) (M * Q)

lemma fanPhaseGrid_measurable (B : VlasovBackground) (X X' : ℝ → R3) (p Q Lip M : ℝ) :
    MeasurableSet (fanPhaseGrid B X X' p Q Lip M) := by
  unfold fanPhaseGrid
  exact MeasurableSet.iUnion fun k => fanPhaseBall_measurable B X X' _ _ _

lemma fanGridCover_preimage {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (j : Fin N) (X X' : ℝ → R3) (p Q Lip M : ℝ) :
    fanGridCover S j X X' p Q Lip M =
      (S.Z j) ⁻¹' fanPhaseGrid B X X' p Q Lip M := by
  ext ω
  simp [fanGridCover, fanPhaseGrid, fanPhaseBall, probeR, CharacteristicSample.Y,
    CharacteristicSample.U]

/-- The phase-space measure of one grid equals the probability for any sample coordinate. -/
theorem fan_phase_grid_prob (B : VlasovBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (j : Fin N) (X X' : ℝ → R3)
    {p Q Lip M Bscale : ℝ} (hp : 0 < p) (hQ : 0 < Q) (hQ1 : Q ≤ 1) (hp1 : p ≤ 1)
    (hLip : 1 ≤ Lip) (hM : 0 ≤ M) (hpQ : p * Q = Bscale) :
    (phaseDensity (B.f 0)).real (fanPhaseGrid B X X' p Q Lip M) ≤
      3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) *
        (Bscale ^ 3 / Q + Lip * Bscale ^ 2 * Q) := by
  have hmeas := fanPhaseGrid_measurable B X X' p Q Lip M
  have hmap := Measure.map_apply (μ := S.P) (S.hZ_meas j) hmeas
  rw [S.hZ_law j] at hmap
  have hpre := fanGridCover_preimage S j X X' p Q Lip M
  have hreal : (phaseDensity (B.f 0)).real (fanPhaseGrid B X X' p Q Lip M) =
      S.P.real (fanGridCover S j X X' p Q Lip M) := by
    rw [Measure.real, Measure.real, hpre, hmap]
  rw [hreal]
  exact fan_grid_cover_prob B S j X X' hp hQ hQ1 hp1 hLip hM hpQ

/-- Dyadic union in the initial phase space. -/
noncomputable def fanPhaseDyadic (B : VlasovBackground) (X X' : ℝ → R3) (b u Lip M : ℝ) :
    Set PhasePoint :=
  let n := Nat.floor (Real.logb 2 (u / Real.sqrt b)) + 1
  ⋃ k : Fin n, fanPhaseGrid B X X'
    (b / (Real.sqrt b * (2 : ℝ) ^ (k : ℕ))) (Real.sqrt b * (2 : ℝ) ^ (k : ℕ)) Lip M

lemma fanPhaseDyadic_measurable (B : VlasovBackground) (X X' : ℝ → R3) (b u Lip M : ℝ) :
    MeasurableSet (fanPhaseDyadic B X X' b u Lip M) := by
  unfold fanPhaseDyadic
  exact MeasurableSet.iUnion fun _ => fanPhaseGrid_measurable _ _ _ _ _ _ _

lemma fanDyadicCover_preimage {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (j : Fin N) (X X' : ℝ → R3) (b u Lip M : ℝ) :
    fanDyadicCover S j X X' b u Lip M =
      (S.Z j) ⁻¹' fanPhaseDyadic B X X' b u Lip M := by
  ext ω
  simp [fanDyadicCover, fanPhaseDyadic, fanGridCover_preimage]

/-- A fresh initial condition meets the probe on the dyadic cover with phase measure `O(b² u)`. -/
theorem fan_phase_dyadic_prob (B : VlasovBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (j : Fin N) (X X' : ℝ → R3)
    {b u Lip M : ℝ} (hb : 0 < b) (hu : 0 < u) (hu1 : u ≤ 1) (hb1 : b ≤ 1)
    (hsqrt : Real.sqrt b ≤ u) (hLip : 1 ≤ Lip) (hM : 0 ≤ M) :
    (phaseDensity (B.f 0)).real (fanPhaseDyadic B X X' b u Lip M) ≤
      3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) *
        (2 + 2 * Lip) * b ^ 2 * u := by
  have hmeas := fanPhaseDyadic_measurable B X X' b u Lip M
  have hmap := Measure.map_apply (μ := S.P) (S.hZ_meas j) hmeas
  rw [S.hZ_law j] at hmap
  have hpre := fanDyadicCover_preimage S j X X' b u Lip M
  have hreal : (phaseDensity (B.f 0)).real (fanPhaseDyadic B X X' b u Lip M) =
      S.P.real (fanDyadicCover S j X X' b u Lip M) := by
    rw [Measure.real, Measure.real, hpre, hmap]
  rw [hreal]
  exact fan_dyadic_cover_prob B S j X X' hb hu hu1 hb1 hsqrt hLip hM

/-! ### A Lipschitz hit sits on the grid -/

/-- On the support, a hit of radius `p` and velocity `Q` is seen by the left grid point
at radius `2p` and velocity `M Q`. -/
theorem fan_hit_mem_grid (B : VlasovBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (ω : Ω) (j : Fin N) (X X' : ℝ → R3)
    {p Q LipX LipV Lip M : ℝ} (hp : 0 < p) (hQ : 0 < Q) (_hQ1 : Q ≤ 1) (_hp1 : p ≤ 1)
    (hLip : 1 ≤ Lip) (_hLipX : 0 ≤ LipX) (hLipV : 0 ≤ LipV)
    (hpos : LipX + (B.C0 + B.Emax) ≤ Lip) (hvel : 1 + LipV + B.Emax ≤ M)
    (hX : ∀ t₁ ∈ Icc (0 : ℝ) B.T, ∀ t₂ ∈ Icc (0 : ℝ) B.T,
      ‖X t₂ - X t₁‖ ≤ LipX * |t₂ - t₁|)
    (hX' : ∀ t₁ ∈ Icc (0 : ℝ) B.T, ∀ t₂ ∈ Icc (0 : ℝ) B.T,
      ‖X' t₂ - X' t₁‖ ≤ LipV * |t₂ - t₁|)
    (hsupp : ‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T)
    (hr : probeR X (fun u => S.Y j u ω) t ≤ p)
    (hv : ‖X' t - S.U j t ω‖ ≤ Q) :
    ω ∈ fanGridCover S j X X' p Q Lip M := by
  let δ := min Q (p / Lip)
  let n := Nat.ceil (1 / δ) + 1
  have hLippos : 0 < Lip := lt_of_lt_of_le zero_lt_one hLip
  have hδpos : 0 < δ := lt_min hQ (div_pos hp hLippos)
  have hδQ : δ ≤ Q := min_le_left _ _
  have hδp : δ ≤ p / Lip := min_le_right _ _
  let k0 : ℕ := Nat.floor (t / δ)
  have hk0_le : (k0 : ℝ) ≤ t / δ := Nat.floor_le (div_nonneg ht.1 hδpos.le)
  have ht0_le : (k0 : ℝ) * δ ≤ t := by
    have hmul := mul_le_mul_of_nonneg_right hk0_le hδpos.le
    have hcancel : t / δ * δ = t := by field_simp [hδpos.ne']
    linarith
  have hdist : t - (k0 : ℝ) * δ ≤ δ := by
    have hlt : t / δ < (k0 : ℝ) + 1 := Nat.lt_floor_add_one (t / δ)
    have hmul := mul_lt_mul_of_pos_right hlt hδpos
    have hcancel : t / δ * δ = t := by field_simp [hδpos.ne']
    have hright : ((k0 : ℝ) + 1) * δ = (k0 : ℝ) * δ + δ := by ring
    linarith
  have ht0_mem : (k0 : ℝ) * δ ∈ Icc (0 : ℝ) B.T := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hδpos.le, ?_⟩
    exact ht0_le.trans ht.2
  have hkn : k0 < n := by
    have hratio : t / δ ≤ 1 / δ :=
      div_le_div_of_nonneg_right (ht.2.trans B.hT_le_one) hδpos.le
    have hceil : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
    have hcast : (k0 : ℝ) ≤ (Nat.ceil (1 / δ) : ℝ) := by linarith
    have hk0 : k0 ≤ Nat.ceil (1 / δ) := by exact_mod_cast hcast
    dsimp [n]
    omega
  let t0 : ℝ := (k0 : ℝ) * δ
  have hY := (fan_char_lip B S ω j hsupp ht0_mem ht ht0_le).1
  have hU := (fan_char_lip B S ω j hsupp ht0_mem ht ht0_le).2
  have habs : |t - t0| = t - t0 := abs_of_nonneg (sub_nonneg.mpr ht0_le)
  have hXdiff : ‖X t0 - X t‖ ≤ LipX * (t - t0) := by
    have h := hX t ht t0 ht0_mem
    have habs' : |t0 - t| = t - t0 := by rw [abs_sub_comm, habs]
    simpa [t0, habs'] using h
  have hX'diff : ‖X' t0 - X' t‖ ≤ LipV * (t - t0) := by
    have h := hX' t ht t0 ht0_mem
    have habs' : |t0 - t| = t - t0 := by rw [abs_sub_comm, habs]
    simpa [t0, habs'] using h
  have hpos_le : ‖X t0 - S.Y j t0 ω‖ ≤ 2 * p := by
    have hid : X t0 - S.Y j t0 ω =
        (X t0 - X t) + (X t - S.Y j t ω) + (S.Y j t ω - S.Y j t0 ω) := by abel
    rw [hid]
    have h1 := norm_add_le ((X t0 - X t) + (X t - S.Y j t ω)) (S.Y j t ω - S.Y j t0 ω)
    have h2 := norm_add_le (X t0 - X t) (X t - S.Y j t ω)
    have hYdiff : ‖S.Y j t ω - S.Y j t0 ω‖ ≤ (B.C0 + B.Emax) * (t - t0) := by
      simpa [t0] using hY
    have hLipδ : Lip * (t - t0) ≤ p := by
      have hmul := mul_le_mul_of_nonneg_left hδp hLippos.le
      have hcancel : Lip * (p / Lip) = p := by field_simp [hLippos.ne']
      have hstep : Lip * (t - t0) ≤ Lip * δ :=
        mul_le_mul_of_nonneg_left hdist hLippos.le
      linarith
    have hrate : (LipX + (B.C0 + B.Emax)) * (t - t0) ≤ Lip * (t - t0) :=
      mul_le_mul_of_nonneg_right hpos (sub_nonneg.mpr ht0_le)
    have hr0 : ‖X t - S.Y j t ω‖ ≤ p := by simpa [probeR] using hr
    linarith
  have hvel_le : ‖X' t0 - S.U j t0 ω‖ ≤ M * Q := by
    have hid : X' t0 - S.U j t0 ω =
        (X' t0 - X' t) + (X' t - S.U j t ω) + (S.U j t ω - S.U j t0 ω) := by abel
    rw [hid]
    have h1 := norm_add_le ((X' t0 - X' t) + (X' t - S.U j t ω)) (S.U j t ω - S.U j t0 ω)
    have h2 := norm_add_le (X' t0 - X' t) (X' t - S.U j t ω)
    have hUdiff : ‖S.U j t ω - S.U j t0 ω‖ ≤ B.Emax * (t - t0) := by
      simpa [t0] using hU
    have hstep : (LipV + B.Emax) * (t - t0) + Q ≤ M * Q := by
      have hdistQ : t - t0 ≤ Q := hdist.trans hδQ
      have hdrift := mul_le_mul_of_nonneg_left hdistQ (add_nonneg hLipV B.hEmax)
      have hMQ : (1 + LipV + B.Emax) * Q ≤ M * Q :=
        mul_le_mul_of_nonneg_right hvel hQ.le
      have hsum : (LipV + B.Emax) * Q + Q = (1 + LipV + B.Emax) * Q := by ring
      linarith
    linarith
  have hpoint : S.Z j ω ∈ fanPhaseBall B X X' t0 (2 * p) (M * Q) := by
    refine ⟨?_, ?_⟩
    · simpa [fanPhaseBall, t0, CharacteristicSample.Y] using hpos_le
    · simpa [fanPhaseBall, t0, CharacteristicSample.U] using hvel_le
  rw [fanGridCover_preimage]
  refine Set.mem_preimage.mpr ?_
  unfold fanPhaseGrid
  refine Set.mem_iUnion.mpr ⟨⟨k0, hkn⟩, ?_⟩
  have htgrid : min ((k0 : ℝ) * min Q (p / Lip)) B.T = t0 := by
    rw [show (k0 : ℝ) * min Q (p / Lip) = (k0 : ℝ) * δ by rfl]
    exact min_eq_left ht0_mem.2
  simp only [fanPhaseBall, htgrid]
  exact hpoint

/-! ### One more independent characteristic multiplies the probability by its slice bound -/

/-- Integrating out the last coordinate of a finite product of identical laws multiplies the
measure by the uniform slice bound. `prefix` is any measurable set containing every configuration
that extends into `E`. -/
theorem fan_last_coordinate
    {n : ℕ} (μ : Measure PhasePoint) [IsProbabilityMeasure μ]
    {E : Set (Fin (n + 1) → PhasePoint)} (hE : MeasurableSet E)
    (prefixSet : Set (Fin n → PhasePoint)) (hprefix : MeasurableSet prefixSet)
    {c B : ℝ} (hc : 0 ≤ c)
    (hslice : ∀ ξ : Fin n → PhasePoint,
      μ.real {w | Fin.insertNth (Fin.last n) w ξ ∈ E} ≤ c)
    (hsub : ∀ ξ : Fin n → PhasePoint, ∀ w,
      Fin.insertNth (Fin.last n) w ξ ∈ E → ξ ∈ prefixSet)
    (hB : (Measure.pi (fun _ : Fin n => μ)).real prefixSet ≤ B) :
    (Measure.pi (fun _ : Fin (n + 1) => μ)).real E ≤ c * B := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => PhasePoint) (Fin.last n)
  have hembed : MeasurableEmbedding e := e.measurableEmbedding
  have himg : MeasurableSet (e '' E) := hembed.measurableSet_image.mpr hE
  have hpres := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n)
  have hset : (Measure.pi (fun _ : Fin (n + 1) => μ)) E =
      ((μ.prod (Measure.pi (fun _ : Fin n => μ))) (e '' E)) := by
    rw [← hpres.map_eq, Measure.map_apply e.measurable himg, Set.preimage_image_eq E e.injective]
  let π : Measure (Fin n → PhasePoint) := Measure.pi (fun _ => μ)
  have hslice_set : ∀ ξ, {w | (w, ξ) ∈ e '' E} = {w | Fin.insertNth (Fin.last n) w ξ ∈ E} := by
    intro ξ
    ext w
    constructor
    · rintro ⟨f, hf, hfe⟩
      have hf' : f = Fin.insertNth (Fin.last n) w ξ := by
        apply congrArg e.symm at hfe
        simpa [e] using hfe
      simpa [hf'] using hf
    · intro hw
      refine ⟨Fin.insertNth (Fin.last n) w ξ, hw, ?_⟩
      simp [e]
  have hprod := Measure.prod_apply_symm (μ := μ) (ν := π) himg
  have hzero : ∀ ξ, ξ ∉ prefixSet → μ {w | Fin.insertNth (Fin.last n) w ξ ∈ E} = 0 := by
    intro ξ hξ
    have hempty : {w | Fin.insertNth (Fin.last n) w ξ ∈ E} = ∅ := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hw
      exact hξ (hsub ξ w hw)
    simp only [hempty, measure_empty]
  have hslice_le : ∀ ξ, μ {w | Fin.insertNth (Fin.last n) w ξ ∈ E} ≤
      ENNReal.ofReal c * prefixSet.indicator (fun _ => (1 : ENNReal)) ξ := by
    intro ξ
    by_cases hξ : ξ ∈ prefixSet
    · rw [Set.indicator_of_mem hξ]
      simp only [Pi.one_apply, mul_one]
      have htop : μ {w | Fin.insertNth (Fin.last n) w ξ ∈ E} ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal htop]
      exact ENNReal.ofReal_le_ofReal (hslice ξ)
    · rw [Set.indicator_of_notMem hξ, mul_zero, hzero ξ hξ]
  have hint : ∫⁻ ξ, μ {w | (w, ξ) ∈ e '' E} ∂π ≤
      ENNReal.ofReal c * π prefixSet := by
    simp_rw [hslice_set]
    refine (lintegral_mono hslice_le).trans ?_
    rw [lintegral_const_mul (ENNReal.ofReal c) (measurable_const.indicator hprefix),
      lintegral_indicator hprefix]
    simp
  have hmul : (μ.prod π) (e '' E) ≤ ENNReal.ofReal c * π prefixSet := by
    rw [hprod]
    exact hint
  have hreal : ((μ.prod π) (e '' E)).toReal ≤ c * π.real prefixSet := by
    have htop : ENNReal.ofReal c * π prefixSet ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    calc ((μ.prod π) (e '' E)).toReal
        ≤ (ENNReal.ofReal c * π prefixSet).toReal := ENNReal.toReal_mono htop hmul
      _ = (ENNReal.ofReal c).toReal * (π prefixSet).toReal := ENNReal.toReal_mul
      _ = c * π.real prefixSet := by rw [ENNReal.toReal_ofReal hc, Measure.real]
  have hAB : c * π.real prefixSet ≤ c * B := mul_le_mul_of_nonneg_left hB hc
  calc (Measure.pi (fun _ : Fin (n + 1) => μ)).real E
      = ((μ.prod π) (e '' E)).toReal := by rw [Measure.real, hset]
    _ ≤ c * π.real prefixSet := hreal
    _ ≤ c * B := hAB

/-! ### A chain of grid hits, one slow edge and the rest unrestricted -/

/-- Position probe for the particle being added to a chain. The first particle is tested
against the fixed paths `X, X'`; every later particle is tested against the characteristic
of the previous phase point. -/
noncomputable def fanChainProbePos (B : VlasovBackground) (X : ℝ → R3)
    {k : ℕ} (ξ : Fin k → PhasePoint) : ℝ → R3 :=
  if hk : k = 0 then X else
    fun t => (B.Φ t (ξ ⟨k - 1, Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos⟩)).1

/-- Velocity probe paired with `fanChainProbePos`. -/
noncomputable def fanChainProbeVel (B : VlasovBackground) (X' : ℝ → R3)
    {k : ℕ} (ξ : Fin k → PhasePoint) : ℝ → R3 :=
  if hk : k = 0 then X' else
    fun t => (B.Φ t (ξ ⟨k - 1, Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos⟩)).2

/-- `k` free phase points. The first lies in the slow dyadic cover of `(X, X')`, and each
later point lies in the full dyadic cover of the preceding characteristic. -/
noncomputable def fanChainSet (B : VlasovBackground) (X X' : ℝ → R3)
    (b u Lip M : ℝ) : (k : ℕ) → Set (Fin k → PhasePoint)
  | 0 => Set.univ
  | k + 1 =>
      {f | (fun i : Fin k => f i.castSucc) ∈ fanChainSet B X X' b u Lip M k ∧
        f (Fin.last k) ∈ fanPhaseDyadic B
          (fanChainProbePos B X (fun i : Fin k => f i.castSucc))
          (fanChainProbeVel B X' (fun i : Fin k => f i.castSucc))
          b (if k = 0 then u else 1) Lip M}

/-- Constant in front of `b² u` for one dyadic cover. -/
noncomputable def fanGridConst (B : VlasovBackground) (Lip M : ℝ) : ℝ :=
  3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) * (2 + 2 * Lip)

lemma fan_flow_pair_ball_measurable (B : VlasovBackground) (t rpos rvel : ℝ) :
    MeasurableSet {p : PhasePoint × PhasePoint |
      ‖(B.Φ t p.1).1 - (B.Φ t p.2).1‖ ≤ rpos ∧
        ‖(B.Φ t p.1).2 - (B.Φ t p.2).2‖ ≤ rvel} := by
  have hpos : Measurable fun p : PhasePoint × PhasePoint =>
      ‖(B.Φ t p.1).1 - (B.Φ t p.2).1‖ :=
    continuous_norm.measurable.comp
      ((measurable_fst.comp ((B.hΦ_meas t).comp measurable_fst)).sub
        (measurable_fst.comp ((B.hΦ_meas t).comp measurable_snd)))
  have hvel : Measurable fun p : PhasePoint × PhasePoint =>
      ‖(B.Φ t p.1).2 - (B.Φ t p.2).2‖ :=
    continuous_norm.measurable.comp
      ((measurable_snd.comp ((B.hΦ_meas t).comp measurable_fst)).sub
        (measurable_snd.comp ((B.hΦ_meas t).comp measurable_snd)))
  exact (measurableSet_le hpos measurable_const).inter (measurableSet_le hvel measurable_const)

lemma fan_flow_pair_dyadic_measurable (B : VlasovBackground) (b u Lip M : ℝ) :
    MeasurableSet {p : PhasePoint × PhasePoint |
      p.2 ∈ fanPhaseDyadic B (fun t => (B.Φ t p.1).1) (fun t => (B.Φ t p.1).2) b u Lip M} := by
  classical
  let n := Nat.floor (Real.logb 2 (u / Real.sqrt b)) + 1
  let Qn : ℕ → ℝ := fun k => Real.sqrt b * (2 : ℝ) ^ k
  have hgrid : ∀ k : Fin n, MeasurableSet {p : PhasePoint × PhasePoint |
      p.2 ∈ fanPhaseGrid B (fun t => (B.Φ t p.1).1) (fun t => (B.Φ t p.1).2)
        (b / Qn k) (Qn k) Lip M} := by
    intro k
    let pscale : ℝ := b / Qn k
    let Q : ℝ := Qn k
    let δ : ℝ := min Q (pscale / Lip)
    let m := Nat.ceil (1 / δ) + 1
    let t : Fin m → ℝ := fun i => min ((i : ℝ) * δ) B.T
    have hball : ∀ i : Fin m, MeasurableSet {p : PhasePoint × PhasePoint |
        p.2 ∈ fanPhaseBall B (fun s => (B.Φ s p.1).1) (fun s => (B.Φ s p.1).2)
          (t i) (2 * pscale) (M * Q)} := by
      intro i
      simpa [fanPhaseBall] using
        fan_flow_pair_ball_measurable B (t i) (2 * pscale) (M * Q)
    have heq : {p : PhasePoint × PhasePoint |
        p.2 ∈ fanPhaseGrid B (fun s => (B.Φ s p.1).1) (fun s => (B.Φ s p.1).2)
          pscale Q Lip M} =
        ⋃ i : Fin m, {p : PhasePoint × PhasePoint |
          p.2 ∈ fanPhaseBall B (fun s => (B.Φ s p.1).1) (fun s => (B.Φ s p.1).2)
            (t i) (2 * pscale) (M * Q)} := by
      ext p
      simp [fanPhaseGrid, pscale, Q, δ, m, t]
    rw [heq]
    exact MeasurableSet.iUnion hball
  have heq : {p : PhasePoint × PhasePoint |
      p.2 ∈ fanPhaseDyadic B (fun t => (B.Φ t p.1).1) (fun t => (B.Φ t p.1).2) b u Lip M} =
      ⋃ k : Fin n, {p : PhasePoint × PhasePoint |
        p.2 ∈ fanPhaseGrid B (fun t => (B.Φ t p.1).1) (fun t => (B.Φ t p.1).2)
          (b / Qn k) (Qn k) Lip M} := by
    ext p
    simp [fanPhaseDyadic, n, Qn]
  rw [heq]
  exact MeasurableSet.iUnion hgrid

lemma fanChainSet_measurable (B : VlasovBackground) (X X' : ℝ → R3) (b u Lip M : ℝ) :
    ∀ k, MeasurableSet (fanChainSet B X X' b u Lip M k) := by
  intro k
  induction k with
  | zero =>
    simp [fanChainSet]
  | succ k ih =>
    let prefixSet : Set (Fin (k + 1) → PhasePoint) :=
      {f | (fun i : Fin k => f i.castSucc) ∈ fanChainSet B X X' b u Lip M k}
    let lastSet : Set (Fin (k + 1) → PhasePoint) :=
      {f | f (Fin.last k) ∈ fanPhaseDyadic B
        (fanChainProbePos B X (fun i : Fin k => f i.castSucc))
        (fanChainProbeVel B X' (fun i : Fin k => f i.castSucc))
        b (if k = 0 then u else 1) Lip M}
    have hprefix : MeasurableSet prefixSet := by
      have hmap : Measurable (fun f : Fin (k + 1) → PhasePoint =>
          fun i : Fin k => f i.castSucc) :=
        Measurable.of_eval fun i => measurable_pi_apply i.castSucc
      exact MeasurableSet.preimage ih hmap
    have hlast : MeasurableSet lastSet := by
      by_cases hk : k = 0
      · subst hk
        have hdy := fanPhaseDyadic_measurable B X X' b u Lip M
        have hmap : Measurable (fun f : Fin 1 → PhasePoint => f (Fin.last 0)) :=
          measurable_pi_apply _
        have heq : lastSet = (fun f : Fin 1 → PhasePoint => f (Fin.last 0)) ⁻¹'
            fanPhaseDyadic B X X' b u Lip M := by
          ext f
          simp [lastSet, fanChainProbePos, fanChainProbeVel]
        rw [heq]
        exact hdy.preimage hmap
      · have hpair := fan_flow_pair_dyadic_measurable B b (1 : ℝ) Lip M
        have hkpos : 0 < k := Nat.pos_of_ne_zero hk
        have hklt : k - 1 < k := Nat.sub_lt hkpos Nat.one_pos
        have hmap : Measurable (fun f : Fin (k + 1) → PhasePoint =>
            (f ⟨k - 1, hklt.trans k.lt_succ_self⟩, f (Fin.last k))) :=
          (measurable_pi_apply _).prodMk (measurable_pi_apply _)
        have heq : lastSet = (fun f : Fin (k + 1) → PhasePoint =>
            (f ⟨k - 1, hklt.trans k.lt_succ_self⟩, f (Fin.last k))) ⁻¹'
            {p : PhasePoint × PhasePoint | p.2 ∈ fanPhaseDyadic B
              (fun t => (B.Φ t p.1).1) (fun t => (B.Φ t p.1).2) b 1 Lip M} := by
          ext f
          simp only [lastSet, Set.mem_setOf_eq, Set.mem_preimage, hk, if_false]
          simp [fanChainProbePos, fanChainProbeVel, hk]
        rw [heq]
        exact hpair.preimage hmap
    have heq : fanChainSet B X X' b u Lip M (k + 1) = prefixSet ∩ lastSet := by
      ext f
      simp [fanChainSet, prefixSet, lastSet]
    rw [heq]
    exact hprefix.inter hlast

lemma fanGridConst_nonneg (B : VlasovBackground) {Lip M : ℝ} (hLip : 0 ≤ Lip) (hM : 0 ≤ M) :
    0 ≤ fanGridConst B Lip M := by
  unfold fanGridConst
  have hπ : 0 ≤ (4 * Real.pi / 3) ^ 2 := sq_nonneg _
  have hM3 : 0 ≤ M ^ 3 := pow_nonneg hM 3
  have h8 : (0 : ℝ) ≤ 8 := by norm_num
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have h2 : 0 ≤ 2 + 2 * Lip := by linarith
  exact mul_nonneg (mul_nonneg h3 (mul_nonneg (mul_nonneg (mul_nonneg B.hCf.le hπ) h8) hM3)) h2

theorem fan_chain_phase_le (B : VlasovBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (j : Fin N) (X X' : ℝ → R3)
    {b u Lip M : ℝ} (hb : 0 < b) (hu : 0 < u) (hu1 : u ≤ 1) (hb1 : b ≤ 1)
    (hsqrt : Real.sqrt b ≤ u) (hLip : 1 ≤ Lip) (hM : 0 ≤ M) (k : ℕ) :
    haveI : IsProbabilityMeasure (phaseDensity (B.f 0)) := B.hf_prob 0 ⟨le_rfl, B.hT.le⟩
    (Measure.pi (fun _ : Fin k => phaseDensity (B.f 0))).real
        (fanChainSet B X X' b u Lip M k) ≤
      if k = 0 then 1 else (fanGridConst B Lip M * b ^ 2) ^ k * u := by
  haveI : IsProbabilityMeasure (phaseDensity (B.f 0)) := B.hf_prob 0 ⟨le_rfl, B.hT.le⟩
  let μ : Measure PhasePoint := phaseDensity (B.f 0)
  let C : ℝ := fanGridConst B Lip M
  have hC : 0 ≤ C := fanGridConst_nonneg B (le_trans zero_le_one hLip) hM
  have hbu : 0 ≤ C * b ^ 2 := mul_nonneg hC (pow_nonneg hb.le 2)
  suffices hrec : ∀ k : ℕ,
      (Measure.pi (fun _ : Fin k => μ)).real (fanChainSet B X X' b u Lip M k) ≤
        if k = 0 then 1 else (C * b ^ 2) ^ k * u by
    simpa [μ, C] using hrec k
  intro k
  induction k with
  | zero =>
    simp only [fanChainSet, if_true]
    haveI : IsProbabilityMeasure (Measure.pi (fun _ : Fin 0 => μ)) := inferInstance
    simp [Measure.real, measure_univ]
  | succ k ih =>
    have hsqrt1 : Real.sqrt b ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hb1
    let cutoff : ℝ := if k = 0 then u else 1
    have hcut_pos : 0 < cutoff := by
      unfold cutoff
      split_ifs
      · exact hu
      · norm_num
    have hcut_le : cutoff ≤ 1 := by
      unfold cutoff
      split_ifs
      · exact hu1
      · exact le_rfl
    have hcut_sqrt : Real.sqrt b ≤ cutoff := by
      unfold cutoff
      split_ifs
      · exact hsqrt
      · exact hsqrt1
    have hslice_bound : ∀ ξ : Fin k → PhasePoint,
        μ.real {w | Fin.snoc ξ w ∈ fanChainSet B X X' b u Lip M (k + 1)} ≤
          C * b ^ 2 * cutoff := by
      intro ξ
      have hsub_set : {w | Fin.snoc ξ w ∈ fanChainSet B X X' b u Lip M (k + 1)} ⊆
          fanPhaseDyadic B (fanChainProbePos B X ξ) (fanChainProbeVel B X' ξ)
            b cutoff Lip M := by
        intro w hw
        simp only [fanChainSet, Set.mem_setOf_eq, Fin.snoc_castSucc, Fin.snoc_last] at hw
        simpa [cutoff, fanChainProbePos, fanChainProbeVel] using hw.2
      have hmeas_cover := fanPhaseDyadic_measurable B (fanChainProbePos B X ξ)
        (fanChainProbeVel B X' ξ) b cutoff Lip M
      have hle_cover := fan_phase_dyadic_prob B S j (fanChainProbePos B X ξ)
        (fanChainProbeVel B X' ξ) hb hcut_pos hcut_le hb1 hcut_sqrt hLip hM
      have hmono : μ.real {w | Fin.snoc ξ w ∈ fanChainSet B X X' b u Lip M (k + 1)} ≤
          μ.real (fanPhaseDyadic B (fanChainProbePos B X ξ) (fanChainProbeVel B X' ξ)
            b cutoff Lip M) := by
        have hsubset : μ {w | Fin.snoc ξ w ∈ fanChainSet B X X' b u Lip M (k + 1)} ≤
            μ (fanPhaseDyadic B (fanChainProbePos B X ξ) (fanChainProbeVel B X' ξ)
              b cutoff Lip M) :=
          measure_mono (μ := μ) hsub_set
        exact ENNReal.toReal_mono (measure_ne_top μ _) hsubset
      have hconst : C * b ^ 2 * cutoff =
          3 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * 8 * M ^ 3) * (2 + 2 * Lip) * b ^ 2 * cutoff := by
        unfold C fanGridConst
        ring
      rw [hconst]
      exact hmono.trans hle_cover
    have hEmeas := fanChainSet_measurable B X X' b u Lip M (k + 1)
    have hprefixMeas := fanChainSet_measurable B X X' b u Lip M k
    have hsub : ∀ ξ : Fin k → PhasePoint, ∀ w,
        Fin.insertNth (Fin.last k) w ξ ∈ fanChainSet B X X' b u Lip M (k + 1) →
          ξ ∈ fanChainSet B X X' b u Lip M k := by
      intro ξ w hw
      rw [Fin.insertNth_last'] at hw
      simpa [fanChainSet, Fin.snoc_castSucc] using hw.1
    have hslice_ins : ∀ ξ : Fin k → PhasePoint,
        μ.real {w | Fin.insertNth (Fin.last k) w ξ ∈ fanChainSet B X X' b u Lip M (k + 1)} ≤
          C * b ^ 2 * cutoff := by
      intro ξ
      simpa [Fin.insertNth_last'] using hslice_bound ξ
    have hBold : (Measure.pi (fun _ : Fin k => μ)).real (fanChainSet B X X' b u Lip M k) ≤
        if k = 0 then 1 else (C * b ^ 2) ^ k * u := ih
    have happ := fan_last_coordinate (n := k) (μ := μ) hEmeas
      (fanChainSet B X X' b u Lip M k) hprefixMeas
      (mul_nonneg (mul_nonneg hC (pow_nonneg hb.le 2)) hcut_pos.le)
      hslice_ins hsub hBold
    have hgoal : (C * b ^ 2 * cutoff) *
          (if k = 0 then 1 else (C * b ^ 2) ^ k * u) ≤
        (C * b ^ 2) ^ (k + 1) * u := by
      by_cases hk : k = 0
      · subst hk
        simp [cutoff]
      · have hcut : cutoff = 1 := by simp [cutoff, hk]
        simp [hcut, hk, pow_succ]
        exact le_of_eq (by ring)
    simpa [μ, if_neg (Nat.succ_ne_zero k)] using happ.trans hgoal

end Section2
end CoulombR3
