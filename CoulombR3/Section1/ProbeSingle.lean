import CoulombR3.Section1.ProbeSystem
import CoulombR3.Section1.Weights
import CoulombR3.Section1.Occupation

/-!
# Section 1.3: The deterministic single-characteristic bounds `(eq:single)`

This file proves the deterministic part of Proposition `p:test`:
for a test group `TG` at scale `R` and one characteristic `(Y,U)` satisfying the same
integral equations as the background flow,
\[
  \int_{[0,s]\cap\{r\ge d/2\}} r^{-2}\,dt \le C\log N/R,
  \qquad
  \int_{[0,s]\cap\{r\ge d/2\}} r^{-3}\,dt \le C\log N/R^2 ,
\]
where `r = ‖X-Y‖`, `b = min 1 (max √R ‖X'-U‖)`, `d = R/b`, and `X = TG.x i`.

The proof follows the paper: on a dyadic shell `Q/2 < b ≤ Q` the occupation-time
estimate applied to the probe together with the characteristic as a singleton class
gives a distribution bound `|{Q/2 < b ≤ Q, r ≤ p}| ≤ C p/Q`; the ordered-impulse
inequality with cutoff `d ≍ R/Q` then gives a shell bound whose dyadic sum is
`O(log N / R)` (respectively `O(log N / R^2)`).
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section1

/-! ### Elementary auxiliary lemmas -/

/-- A set covered by at most `C` closed intervals of length at most `len` has measure at most
`C * len`. -/
private lemma volume_le_of_coveredByIntervals {E : Set ℝ} {C : ℕ} {len : ℝ}
    (h : CoveredByIntervals E C len) :
    volume E ≤ ENNReal.ofReal ((C : ℝ) * len) := by
  rcases h with ⟨m, I, hm, hlen, hcov⟩
  by_cases hm0 : m = 0
  · subst hm0
    have hE : E = ∅ := by
      apply Set.eq_empty_of_subset_empty
      simpa using hcov
    simp [hE]
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    have hlen_nn : 0 ≤ len := by
      have := (hlen ⟨0, hmpos⟩).2
      exact le_trans (sub_nonneg.mpr (hlen ⟨0, hmpos⟩).1) this
    have h1 : volume E ≤ volume (⋃ r : Fin m, Icc (I r).1 (I r).2) :=
      measure_mono hcov
    have h2 : volume (⋃ r : Fin m, Icc (I r).1 (I r).2) ≤
        ∑ r : Fin m, volume (Icc (I r).1 (I r).2) :=
      measure_iUnion_fintype_le volume _
    have h3 : ∑ r : Fin m, volume (Icc (I r).1 (I r).2) ≤
        ∑ _r : Fin m, ENNReal.ofReal len := by
      apply Finset.sum_le_sum
      intro r _
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal (hlen r).2
    have h4 : (∑ _r : Fin m, ENNReal.ofReal len) =
        ENNReal.ofReal ((m : ℝ) * len) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast]
      rw [← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
    have h5 : ENNReal.ofReal ((m : ℝ) * len) ≤ ENNReal.ofReal ((C : ℝ) * len) := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast hm
      · exact hlen_nn
    exact h1.trans (h2.trans (h3.trans (h4.trans_le h5)))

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

/-- On a shell where `b > Q/2` with `Q > 2√R`, the velocity difference is at least `Q/2`. -/
private lemma half_le_norm_of_probeB_gt {R Q : ℝ}
    (hQ : 2 * Real.sqrt R < Q) {X' U : ℝ → R3} {t : ℝ}
    (h : Q / 2 < probeB R X' U t) :
    Q / 2 ≤ ‖X' t - U t‖ := by
  unfold probeB at h
  have hsqrt : Real.sqrt R < Q / 2 := by linarith
  by_contra hlt
  push Not at hlt
  have hmax : max (Real.sqrt R) ‖X' t - U t‖ ≤ Q / 2 := max_le hsqrt.le hlt.le
  have hmin : min 1 (max (Real.sqrt R) ‖X' t - U t‖) ≤ max (Real.sqrt R) ‖X' t - U t‖ :=
    min_le_right _ _
  linarith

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

/-- For `N ≥ 256`, `R ≥ N^{-1/2}` implies `4 ≤ N R √R`. -/
private lemma four_le_NmulRsqrt {N R : ℝ} (hN : (256 : ℝ) ≤ N)
    (hR0 : 0 < R) (hR : N ^ (-(1 / 2 : ℝ)) ≤ R) :
    4 ≤ N * R * Real.sqrt R := by
  have hNpos : 0 < N := by linarith
  have hsqrt_ge : N ^ (-(1 / 4 : ℝ)) ≤ Real.sqrt R := by
    have h2 : N ^ (-(1 / 4 : ℝ)) = Real.sqrt (N ^ (-(1 / 2 : ℝ))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
      norm_num
    rw [h2]
    exact Real.sqrt_le_sqrt hR
  have hprod : N ^ (-(1 / 2 : ℝ)) * N ^ (-(1 / 4 : ℝ)) ≤ R * Real.sqrt R :=
    mul_le_mul hR hsqrt_ge (Real.rpow_nonneg hNpos.le _) hR0.le
  have hfirst : N * N ^ (-(1 / 2 : ℝ)) = N ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_add hNpos (1 : ℝ) (-(1 / 2 : ℝ))
    rw [show (1 : ℝ) + -(1 / 2) = (1 / 2) by norm_num] at h
    simpa [Real.rpow_one] using h.symm
  have hsecond : N ^ (1 / 2 : ℝ) * N ^ (-(1 / 4 : ℝ)) = N ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_add hNpos (1 / 2 : ℝ) (-(1 / 4 : ℝ))
    rw [show (1 / 2 : ℝ) + -(1 / 4) = (1 / 4) by norm_num] at h
    exact h.symm
  have hNprod : N * (N ^ (-(1 / 2 : ℝ)) * N ^ (-(1 / 4 : ℝ))) = N ^ (1 / 4 : ℝ) := by
    rw [← mul_assoc, hfirst, hsecond]
  have hNprod_le : N * (N ^ (-(1 / 2 : ℝ)) * N ^ (-(1 / 4 : ℝ))) ≤
      N * (R * Real.sqrt R) :=
    mul_le_mul_of_nonneg_left hprod hNpos.le
  have hNmul : N * (R * Real.sqrt R) = N * R * Real.sqrt R := by ring
  rw [hNmul] at hNprod_le
  rw [hNprod] at hNprod_le
  have h4 : (4 : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
    have hNpow : (4 : ℝ) ^ 4 ≤ N := by
      norm_num
      exact_mod_cast hN
    have hrpow : (N ^ (1 / 4 : ℝ)) ^ 4 = N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      norm_num
    have hpow_le : (4 : ℝ) ^ 4 ≤ (N ^ (1 / 4 : ℝ)) ^ 4 := by rwa [hrpow]
    have hnonneg1 : (0 : ℝ) ≤ 4 := by norm_num
    have hnonneg2 : (0 : ℝ) ≤ N ^ (1 / 4 : ℝ) := Real.rpow_nonneg hNpos.le _
    exact (pow_le_pow_iff_left₀ hnonneg1 hnonneg2 (by norm_num : (4 : ℕ) ≠ 0)).mp hpow_le
  exact h4.trans hNprod_le


/-! ### The core deterministic estimate -/

set_option maxHeartbeats 1600000 in
/-- Core deterministic bound.  The combined group `S` is obtained either from
`TestGroup.appendCharacteristic` (arbitrary characteristic) or from
`TestGroup.probeWithCharacteristic` (a characteristic of a `CharacteristicSample`). -/
private lemma probe_single_bounds_core
    (k_star : ℕ) (L₀ G : ℝ) (hL₀ : 0 ≤ L₀) (hG : 0 ≤ G)
    (C_occ : ℕ)
    (hC_occ : ∀ (k' : ℕ), k' ≤ k_star + 1 →
      ∀ (S' : GroupSystem k') (p Q' : ℝ),
        S'.L₀ = L₀ → S'.t₁ - S'.t₀ ≤ 1 →
        (1 / 2 : ℝ) * S'.N ^ (-(1 / 3 : ℝ)) ≤ Q' →
        (1 / 2 : ℝ) / (S'.N * Q' ^ 2) ≤ p →
        (∀ l, ∀ t ∈ S'.J, ‖S'.g l t‖ ≤ G * S'.N ^ (-(1 / 3 : ℝ))) →
        (∀ l, ∫ t in S'.t₀..S'.t₁, ‖S'.B l t‖ ≤ 0 * Q') →
        ∀ l₁ l₂ : Fin k', l₁ ≠ l₂ →
          CoveredByIntervals (S'.visitSet p Q' l₁ l₂) C_occ (p / Q'))
    {k : ℕ} (hk : k ≤ k_star) (TG : TestGroup k) (i : Fin k)
    (hL₀TG : TG.L₀ = L₀) (hGTG : TG.G = G)
    {s R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hTGs : TG.t₁ = s)
    (hRlo : TG.N ^ (-(1 / 3 : ℝ)) ≤ Real.sqrt R)
    (hNR : 4 ≤ TG.N * R * Real.sqrt R)
    (Y U : ℝ → R3)
    (S : GroupSystem (k + 1))
    (hSt0 : S.t₀ = 0) (hSt1 : S.t₁ = s)
    (hSN : S.N = TG.N)
    (hSL0 : S.L₀ = L₀)
    (hSx_old : S.x i.castSucc = TG.x i)
    (hSx_last : S.x (Fin.last k) = Y)
    (hSv_old : S.v i.castSucc = TG.v i)
    (hSv_last : S.v (Fin.last k) = U)
    (hSg : ∀ l, ∀ t ∈ S.J, ‖S.g l t‖ ≤ G * S.N ^ (-(1 / 3 : ℝ)))
    (hSBzero : ∀ l t, S.B l t = 0) :
    probeRawIntegral (TG.x i) Y
        (probeSingleDomain (TG.x i) (TG.v i) Y U R s) 2 ≤
          (32 * max 8 (2 * (C_occ : ℝ))) * Real.log TG.N / R ∧
      probeRawIntegral (TG.x i) Y
        (probeSingleDomain (TG.x i) (TG.v i) Y U R s) 3 ≤
          (32 * max 8 (2 * (C_occ : ℝ))) * Real.log TG.N / R ^ 2 := by
  classical
  let X : ℝ → R3 := TG.x i
  let X' : ℝ → R3 := TG.v i
  let b : ℝ → ℝ := probeB R X' U
  let r : ℝ → ℝ := probeR X Y
  have hSJ : S.J = Icc 0 s := by simp [GroupSystem.J, hSt0, hSt1]
  have hX_cont : ContinuousOn X (Icc 0 s) := by
    simpa [X, TG.ht₀, hTGs] using TG.hx_cont i
  have hX'_cont : ContinuousOn X' (Icc 0 s) := by
    simpa [X', TG.ht₀, hTGs] using TG.hv_cont i
  have hY_cont : ContinuousOn Y (Icc 0 s) := by
    have h := S.hx_cont (Fin.last k)
    rw [hSt0, hSt1] at h
    rwa [hSx_last] at h
  have hU_cont : ContinuousOn U (Icc 0 s) := by
    have h := S.hv_cont (Fin.last k)
    rw [hSt0, hSt1] at h
    rwa [hSv_last] at h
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
  let Cdist : ℝ := max 8 (2 * (C_occ : ℝ))
  have hCdist_nn : 0 ≤ Cdist := le_trans (by norm_num) (le_max_left 8 _)
  have hCdist_ge8 : (8 : ℝ) ≤ Cdist := le_max_left _ _
  have hCdist_ge_occ : 2 * (C_occ : ℝ) ≤ Cdist := le_max_right _ _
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
        have hlen : S.t₁ - S.t₀ ≤ 1 := by rw [hSt1, hSt0]; linarith
        have hQa : (1 / 2 : ℝ) * S.N ^ (-(1 / 3 : ℝ)) ≤ Qn n / 2 := by
          have hNlb : S.N ^ (-(1 / 3 : ℝ)) ≤ Qn n / 2 := by
            rw [hSN]
            exact hRlo.trans (le_of_lt (by linarith [hQbig] : Real.sqrt R < Qn n / 2))
          have hNnn : 0 ≤ S.N ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg S.hN.le _
          nlinarith
        have hNRQ : 4 ≤ TG.N * R * Qn n := by
          have hQge : Real.sqrt R ≤ Qn n := le_of_lt (by linarith [hQbig])
          have h := mul_le_mul_of_nonneg_left hQge (mul_nonneg TG.hN.le hR0.le)
          linarith
        have hp_occ : (1 / 2 : ℝ) / (S.N * (Qn n / 2) ^ 2) ≤ p := by
          have hNpos : 0 < S.N := S.hN
          have h2 : (2 : ℝ) / (TG.N * Qn n ^ 2) ≤ R / (2 * Qn n) := by
            rw [div_le_div_iff₀ (mul_pos TG.hN (pow_pos hQpos 2))
              (by positivity : (0 : ℝ) < 2 * Qn n)]
            nlinarith [hNRQ, hQpos]
          have hcalc : (1 / 2 : ℝ) / (S.N * (Qn n / 2) ^ 2) =
              (2 : ℝ) / (S.N * Qn n ^ 2) := by
            field_simp [ne_of_gt hNpos, ne_of_gt hQpos]
          rw [hcalc, hSN]
          exact h2.trans hp_small
        have hSB : ∀ l : Fin (k + 1),
            ∫ t in S.t₀..S.t₁, ‖S.B l t‖ ≤ 0 * (Qn n / 2) := by
          intro l
          have hzero : (fun t : ℝ => ‖S.B l t‖) = fun _ => 0 := by
            funext t
            simp [hSBzero l t]
          rw [hzero]
          simp
        have hne : (i.castSucc : Fin (k + 1)) ≠ Fin.last k := by simp
        have hcover := hC_occ (k + 1) (by omega) S p (Qn n / 2) hSL0 hlen hQa hp_occ
          hSg hSB i.castSucc (Fin.last k) hne
        have hvisit_subset :
            (Icc 0 s ∩ {t : ℝ | Qn n / 2 < be t ∧ be t ≤ Qn n} ∩ {t : ℝ | re t ≤ p}) ⊆
              S.visitSet p (Qn n / 2) i.castSucc (Fin.last k) := by
          intro t ht
          rcases ht with ⟨⟨htI, hbshell⟩, htp⟩
          have htS : t ∈ S.J := by rw [hSJ]; exact htI
          have hbe := hbe_eq t htI
          have hre := hre_eq t htI
          have hrt : r t ≤ p := by simpa [hre] using htp
          have hb_gt : Qn n / 2 < b t := by simpa [hbe] using hbshell.1
          have hvel : Qn n / 2 ≤ ‖X' t - U t‖ := half_le_norm_of_probeB_gt hQbig hb_gt
          refine ⟨htS, ?_, ?_⟩
          · have hx1 : S.x i.castSucc t = X t := by rw [hSx_old]
            have hx2 : S.x (Fin.last k) t = Y t := by rw [hSx_last]
            simpa [GroupSystem.r, X, r, probeR, hx1, hx2] using hrt
          · left
            have hv1 : S.v i.castSucc t = X' t := by rw [hSv_old]
            have hv2 : S.v (Fin.last k) t = U t := by rw [hSv_last]
            simpa [X', hv1, hv2] using hvel
        have hvol_dur :
            volume (Icc 0 s ∩ {t : ℝ | Qn n / 2 < be t ∧ be t ≤ Qn n} ∩ {t : ℝ | re t ≤ p}) ≤
              ENNReal.ofReal (Cdist * p / Qn n) := by
          calc volume (Icc 0 s ∩ {t : ℝ | Qn n / 2 < be t ∧ be t ≤ Qn n} ∩ {t : ℝ | re t ≤ p})
              ≤ volume (S.visitSet p (Qn n / 2) i.castSucc (Fin.last k)) :=
                measure_mono hvisit_subset
            _ ≤ ENNReal.ofReal ((C_occ : ℝ) * (p / (Qn n / 2))) :=
                volume_le_of_coveredByIntervals hcover
            _ = ENNReal.ofReal (2 * (C_occ : ℝ) * p / Qn n) := by
                congr 1
                field_simp [ne_of_gt hQpos]
            _ ≤ ENNReal.ofReal (Cdist * p / Qn n) := by
                apply ENNReal.ofReal_le_ofReal
                apply div_le_div_of_nonneg_right ?_ hQpos.le
                exact mul_le_mul_of_nonneg_right hCdist_ge_occ hp.le
        exact (measure_mono hsub_dur).trans hvol_dur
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
  have hlogN_nn : 0 ≤ Real.log TG.N := by
    have hMc := shell_count_le_log TG.hN3 hR0 hR1 hRlo
    have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    nlinarith [hMc]
  have hlogN_ge1 : 1 ≤ Real.log TG.N := by
    have h3 : (3 : ℝ) ≤ TG.N := by exact_mod_cast TG.hN3
    calc (1 : ℝ) = Real.log (Real.exp 1) := by simp
      _ ≤ Real.log TG.N := (Real.log_lt_log (Real.exp_pos 1)
          (Real.exp_one_lt_three.trans_le h3)).le
  have hlint2 : (∫⁻ t in A, ENNReal.ofReal ((re t ^ 2)⁻¹)) ≤
      ENNReal.ofReal (32 * Cdist * Real.log TG.N / R) := by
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
      _ ≤ ENNReal.ofReal (32 * Cdist * Real.log TG.N / R) := by
          apply ENNReal.ofReal_le_ofReal
          have hMc := shell_count_le_log TG.hN3 hR0 hR1 hRlo
          have hmul : (((M + 1 : ℕ) : ℝ) * (8 * Cdist)) ≤
              32 * Cdist * Real.log TG.N := by
            have h1 := mul_le_mul_of_nonneg_right hMc
              (mul_nonneg (by norm_num) hCdist_nn : (0 : ℝ) ≤ 8 * Cdist)
            have h2 : (2 * Real.log TG.N) * (8 * Cdist) ≤
                32 * Cdist * Real.log TG.N := by
              have hnn : (0 : ℝ) ≤ 16 * Cdist * Real.log TG.N :=
                mul_nonneg (mul_nonneg (by norm_num) hCdist_nn) hlogN_nn
              calc (2 * Real.log TG.N) * (8 * Cdist)
                  = 16 * Cdist * Real.log TG.N := by ring
                _ ≤ 16 * Cdist * Real.log TG.N + 16 * Cdist * Real.log TG.N := by linarith
                _ = 32 * Cdist * Real.log TG.N := by ring
            exact h1.trans h2
          have hgoal : (((M + 1 : ℕ) : ℝ) * (8 * Cdist / R)) =
              ((((M + 1 : ℕ) : ℝ) * (8 * Cdist)) / R) := by ring
          rw [hgoal]
          exact div_le_div_of_nonneg_right hmul hR0.le
  have hlint3 : (∫⁻ t in A, ENNReal.ofReal ((re t ^ 3)⁻¹)) ≤
      ENNReal.ofReal (32 * Cdist * Real.log TG.N / R ^ 2) := by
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
      _ ≤ ENNReal.ofReal (32 * Cdist * Real.log TG.N / R ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : 32 * Cdist ≤ 32 * Cdist * Real.log TG.N := by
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
  have hRHSnn2 : (0 : ℝ) ≤ 32 * Cdist * Real.log TG.N / R :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCdist_nn) hlogN_nn) hR0.le
  have hRHSnn3 : (0 : ℝ) ≤ 32 * Cdist * Real.log TG.N / R ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCdist_nn) hlogN_nn)
      (by positivity : (0 : ℝ) ≤ R ^ 2)
  have hreal2 : (∫ t in A, (r t ^ 2)⁻¹) ≤ 32 * Cdist * Real.log TG.N / R :=
    (ENNReal.ofReal_le_ofReal_iff hRHSnn2).mp (hconv2.trans_le hlint2)
  have hreal3 : (∫ t in A, (r t ^ 3)⁻¹) ≤ 32 * Cdist * Real.log TG.N / R ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff hRHSnn3).mp (hconv3.trans_le hlint3)
  constructor
  · change (∫ t in A, (r t ^ 2)⁻¹) ≤
      (32 * max 8 (2 * (C_occ : ℝ))) * Real.log TG.N / R
    change (∫ t in A, (r t ^ 2)⁻¹) ≤ 32 * Cdist * Real.log TG.N / R
    exact hreal2
  · change (∫ t in A, (r t ^ 3)⁻¹) ≤
      (32 * max 8 (2 * (C_occ : ℝ))) * Real.log TG.N / R ^ 2
    change (∫ t in A, (r t ^ 3)⁻¹) ≤ 32 * Cdist * Real.log TG.N / R ^ 2
    exact hreal3


set_option maxHeartbeats 1200000 in
/-- **Deterministic shell duration bound** (the deterministic content of `(eq:duration)`).  For a
combined group `S` on an interval `J` of length at most `1` (for example the restriction of
`TestGroup.probeWithCharacteristic` to a short interval `J'`), and every `p ≥ R / (2 Q)`,
\[
  \left|\{t\in J : Q/2 < b(t) \le Q,\ r(t)\le p\}\right| \le C \frac p Q ,
  \qquad C = \max(8,\,2 C_{\mathrm{occ}}).
\]
In the regime `Q > 2√R` this is exactly `(eq:duration)` of the paper. -/
theorem probe_shell_duration
    (k_star : ℕ) (L₀ G : ℝ) (hL₀ : 0 ≤ L₀) (hG : 0 ≤ G)
    (C_occ : ℕ)
    (hC_occ : ∀ (k' : ℕ), k' ≤ k_star + 1 →
      ∀ (S' : GroupSystem k') (p Q' : ℝ),
        S'.L₀ = L₀ → S'.t₁ - S'.t₀ ≤ 1 →
        (1 / 2 : ℝ) * S'.N ^ (-(1 / 3 : ℝ)) ≤ Q' →
        (1 / 2 : ℝ) / (S'.N * Q' ^ 2) ≤ p →
        (∀ l, ∀ t ∈ S'.J, ‖S'.g l t‖ ≤ G * S'.N ^ (-(1 / 3 : ℝ))) →
        (∀ l, ∫ t in S'.t₀..S'.t₁, ‖S'.B l t‖ ≤ 0 * Q') →
        ∀ l₁ l₂ : Fin k', l₁ ≠ l₂ →
          CoveredByIntervals (S'.visitSet p Q' l₁ l₂) C_occ (p / Q'))
    {k : ℕ} (hk : k ≤ k_star) (TG : TestGroup k) (i : Fin k)
    (hL₀TG : TG.L₀ = L₀) (hGTG : TG.G = G)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hRlo : TG.N ^ (-(1 / 3 : ℝ)) ≤ Real.sqrt R)
    (hNR : 4 ≤ TG.N * R * Real.sqrt R)
    (Y U : ℝ → R3)
    (S : GroupSystem (k + 1))
    (hSlen : S.t₁ - S.t₀ ≤ 1)
    (hSN : S.N = TG.N)
    (hSL0 : S.L₀ = L₀)
    (hSx_old : S.x i.castSucc = TG.x i)
    (hSx_last : S.x (Fin.last k) = Y)
    (hSv_old : S.v i.castSucc = TG.v i)
    (hSv_last : S.v (Fin.last k) = U)
    (hSg : ∀ l, ∀ t ∈ S.J, ‖S.g l t‖ ≤ G * S.N ^ (-(1 / 3 : ℝ)))
    (hSBzero : ∀ l t, S.B l t = 0)
    {Q p : ℝ} (hQpos : 0 < Q) (hp : R / (2 * Q) ≤ p) :
    volume (S.J ∩ {t : ℝ | Q / 2 < probeB R (TG.v i) U t ∧
        probeB R (TG.v i) U t ≤ Q} ∩ {t : ℝ | probeR (TG.x i) Y t ≤ p}) ≤
      ENNReal.ofReal (max 8 (2 * (C_occ : ℝ)) * p / Q) := by
  classical
  have hp_pos : 0 < p := by
    have h0 : (0 : ℝ) < R / (2 * Q) := by positivity
    exact lt_of_lt_of_le h0 hp
  let X : ℝ → R3 := TG.x i
  let X' : ℝ → R3 := TG.v i
  let b : ℝ → ℝ := probeB R X' U
  let r : ℝ → ℝ := probeR X Y
  have hX_cont : ContinuousOn X S.J := by
    change ContinuousOn (TG.x i) S.J
    rw [← hSx_old]
    exact S.hx_cont i.castSucc
  have hX'_cont : ContinuousOn X' S.J := by
    change ContinuousOn (TG.v i) S.J
    rw [← hSv_old]
    exact S.hv_cont i.castSucc
  have hY_cont : ContinuousOn Y S.J := by
    rw [← hSx_last]
    exact S.hx_cont (Fin.last k)
  have hU_cont : ContinuousOn U S.J := by
    rw [← hSv_last]
    exact S.hv_cont (Fin.last k)
  have hb_cont : ContinuousOn b S.J := by
    unfold b probeB
    exact continuous_min.comp_continuousOn
      ((continuousOn_const (c := (1 : ℝ))).prodMk (continuous_max.comp_continuousOn
        ((continuousOn_const (c := Real.sqrt R)).prodMk ((hX'_cont.sub hU_cont).norm))))
  have hr_cont : ContinuousOn r S.J := by
    unfold r probeR
    exact (hX_cont.sub hY_cont).norm
  let be : ℝ → ℝ := S.J.piecewise b (fun _ => 0)
  let re : ℝ → ℝ := S.J.piecewise r (fun _ => 0)
  have hbe_meas : Measurable be := by
    have h := ContinuousOn.measurable_piecewise (s := S.J) (f := b)
      (g := fun _ : ℝ => (0 : ℝ)) hb_cont continuousOn_const (show MeasurableSet S.J from by rw [GroupSystem.J]; exact measurableSet_Icc)
    simpa [be, Set.piecewise] using h
  have hre_meas : Measurable re := by
    have h := ContinuousOn.measurable_piecewise (s := S.J) (f := r)
      (g := fun _ : ℝ => (0 : ℝ)) hr_cont continuousOn_const (show MeasurableSet S.J from by rw [GroupSystem.J]; exact measurableSet_Icc)
    simpa [re, Set.piecewise] using h
  have hbe_eq : ∀ t ∈ S.J, be t = b t := fun t ht => by simp [be, ht]
  have hre_eq : ∀ t ∈ S.J, re t = r t := fun t ht => by simp [re, ht]
  let Cdist : ℝ := max 8 (2 * (C_occ : ℝ))
  have hCdist_nn : 0 ≤ Cdist := le_trans (by norm_num) (le_max_left 8 _)
  have hCdist_ge8 : (8 : ℝ) ≤ Cdist := le_max_left _ _
  have hCdist_ge_occ : 2 * (C_occ : ℝ) ≤ Cdist := le_max_right _ _
  let Dur : Set ℝ := S.J ∩ {t : ℝ | Q / 2 < be t ∧ be t ≤ Q} ∩ {t : ℝ | re t ≤ p}
  have hDur_meas : MeasurableSet Dur := by
    have h1 : MeasurableSet {t : ℝ | Q / 2 < be t ∧ be t ≤ Q} :=
      (measurableSet_lt measurable_const hbe_meas).inter
        (measurableSet_le hbe_meas measurable_const)
    have h2 : MeasurableSet {t : ℝ | re t ≤ p} :=
      measurableSet_le hre_meas measurable_const
    exact ((show MeasurableSet S.J from by rw [GroupSystem.J]; exact measurableSet_Icc).inter h1).inter h2
  have hvol : volume Dur ≤ ENNReal.ofReal (Cdist * p / Q) := by
    by_cases hQsmall : Q ≤ 2 * Real.sqrt R
    · have hSJ_vol : volume S.J ≤ ENNReal.ofReal 1 := by
        change volume (Icc S.t₀ S.t₁) ≤ _
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_le_ofReal hSlen
      have hsub : Dur ⊆ S.J := fun t ht => ht.1.1
      have hvol_le : volume Dur ≤ ENNReal.ofReal 1 :=
        (measure_mono hsub).trans hSJ_vol
      have hQ2_le' : Q ^ 2 ≤ 4 * R := by
        calc Q ^ 2 ≤ (2 * Real.sqrt R) ^ 2 :=
              pow_le_pow_left₀ hQpos.le hQsmall 2
          _ = 4 * R := by rw [mul_pow, Real.sq_sqrt hR0.le]; ring
      have hpQ_ge : (1 / 8 : ℝ) ≤ p / Q := by
        have h1 : R / (2 * Q * Q) ≤ p / Q := by
          have hstep := div_le_div_of_nonneg_right hp hQpos.le
          have heq : R / (2 * Q) / Q = R / (2 * Q * Q) := by field_simp
          rwa [heq] at hstep
        have h2 : (1 / 8 : ℝ) ≤ R / (2 * Q * Q) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Q * Q)]
          nlinarith
        exact h2.trans h1
      have hCge' : (1 : ℝ) ≤ Cdist * p / Q := by
        have h1 : (8 : ℝ) * (p / Q) ≥ 8 * (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left hpQ_ge (by norm_num)
        have h2 : Cdist * (p / Q) ≥ (8 : ℝ) * (p / Q) :=
          mul_le_mul_of_nonneg_right hCdist_ge8 (by positivity)
        have h3 : Cdist * p / Q = Cdist * (p / Q) := by ring
        nlinarith [h1, h2, h3]
      exact hvol_le.trans (ENNReal.ofReal_le_ofReal hCge')
    · have hQbig : 2 * Real.sqrt R < Q := lt_of_not_ge hQsmall
      have hQa : (1 / 2 : ℝ) * S.N ^ (-(1 / 3 : ℝ)) ≤ Q / 2 := by
        have hNlb : S.N ^ (-(1 / 3 : ℝ)) ≤ Q / 2 := by
          rw [hSN]
          exact hRlo.trans (le_of_lt (by linarith [hQbig] : Real.sqrt R < Q / 2))
        have hNnn : 0 ≤ S.N ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg S.hN.le _
        nlinarith
      have hNRQ : 4 ≤ TG.N * R * Q := by
        have hQge : Real.sqrt R ≤ Q := le_of_lt (by linarith [hQbig])
        have h := mul_le_mul_of_nonneg_left hQge (mul_nonneg TG.hN.le hR0.le)
        linarith
      have hp_occ : (1 / 2 : ℝ) / (S.N * (Q / 2) ^ 2) ≤ p := by
        have h2 : (2 : ℝ) / (TG.N * Q ^ 2) ≤ R / (2 * Q) := by
          rw [div_le_div_iff₀ (mul_pos TG.hN (pow_pos hQpos 2))
            (by positivity : (0 : ℝ) < 2 * Q)]
          nlinarith [hNRQ, hQpos]
        have hcalc : (1 / 2 : ℝ) / (S.N * (Q / 2) ^ 2) =
            (2 : ℝ) / (S.N * Q ^ 2) := by
          field_simp [ne_of_gt S.hN, ne_of_gt hQpos]
        rw [hcalc, hSN]
        exact h2.trans hp
      have hSB : ∀ l : Fin (k + 1),
          ∫ t in S.t₀..S.t₁, ‖S.B l t‖ ≤ 0 * (Q / 2) := by
        intro l
        have hzero : (fun t : ℝ => ‖S.B l t‖) = fun _ => 0 := by
          funext t
          simp [hSBzero l t]
        rw [hzero]
        simp
      have hne : (i.castSucc : Fin (k + 1)) ≠ Fin.last k := by simp
      have hcover := hC_occ (k + 1) (by omega) S p (Q / 2) hSL0 hSlen hQa hp_occ
        hSg hSB i.castSucc (Fin.last k) hne
      have hvisit_subset :
          (S.J ∩ {t : ℝ | Q / 2 < be t ∧ be t ≤ Q} ∩ {t : ℝ | re t ≤ p}) ⊆
            S.visitSet p (Q / 2) i.castSucc (Fin.last k) := by
        intro t ht
        rcases ht with ⟨⟨htJ, hbshell⟩, htp⟩
        have hbe := hbe_eq t htJ
        have hre := hre_eq t htJ
        have hrt : r t ≤ p := by simpa [hre] using htp
        have hb_gt : Q / 2 < b t := by simpa [hbe] using hbshell.1
        have hvel : Q / 2 ≤ ‖X' t - U t‖ := half_le_norm_of_probeB_gt hQbig hb_gt
        refine ⟨htJ, ?_, ?_⟩
        · have hx1 : S.x i.castSucc t = X t := by rw [hSx_old]
          have hx2 : S.x (Fin.last k) t = Y t := by rw [hSx_last]
          simpa [GroupSystem.r, X, r, probeR, hx1, hx2] using hrt
        · left
          have hv1 : S.v i.castSucc t = X' t := by rw [hSv_old]
          have hv2 : S.v (Fin.last k) t = U t := by rw [hSv_last]
          simpa [X', hv1, hv2] using hvel
      calc volume Dur
          ≤ volume (S.visitSet p (Q / 2) i.castSucc (Fin.last k)) :=
            measure_mono hvisit_subset
        _ ≤ ENNReal.ofReal ((C_occ : ℝ) * (p / (Q / 2))) :=
            volume_le_of_coveredByIntervals hcover
        _ = ENNReal.ofReal (2 * (C_occ : ℝ) * p / Q) := by
            congr 1
            field_simp [ne_of_gt hQpos]
        _ ≤ ENNReal.ofReal (Cdist * p / Q) := by
            apply ENNReal.ofReal_le_ofReal
            apply div_le_div_of_nonneg_right ?_ hQpos.le
            exact mul_le_mul_of_nonneg_right hCdist_ge_occ hp_pos.le
  have hDur_eq : Dur = S.J ∩ {t : ℝ | Q / 2 < b t ∧ b t ≤ Q} ∩
      {t : ℝ | r t ≤ p} := by
    ext t
    constructor
    · intro ht
      rcases ht with ⟨⟨htJ, hb⟩, hr⟩
      have hbe := hbe_eq t htJ
      have hre := hre_eq t htJ
      exact ⟨⟨htJ, by simpa [hbe] using hb⟩, by simpa [hre] using hr⟩
    · intro ht
      rcases ht with ⟨⟨htJ, hb⟩, hr⟩
      have hbe := hbe_eq t htJ
      have hre := hre_eq t htJ
      exact ⟨⟨htJ, by simpa [hbe] using hb⟩, by simpa [hre] using hr⟩
  rw [hDur_eq] at hvol
  simpa [X, X', b, r] using hvol


/-- Restriction form of `probe_shell_duration`: the same shell bound on an arbitrary closed
subinterval `[a,b] ⊆ J` (of length at most `1`), stated directly for `J' = [a,b]`. -/
theorem probe_shell_duration_restrict
    (k_star : ℕ) (L₀ G : ℝ) (hL₀ : 0 ≤ L₀) (hG : 0 ≤ G)
    (C_occ : ℕ)
    (hC_occ : ∀ (k' : ℕ), k' ≤ k_star + 1 →
      ∀ (S' : GroupSystem k') (p Q' : ℝ),
        S'.L₀ = L₀ → S'.t₁ - S'.t₀ ≤ 1 →
        (1 / 2 : ℝ) * S'.N ^ (-(1 / 3 : ℝ)) ≤ Q' →
        (1 / 2 : ℝ) / (S'.N * Q' ^ 2) ≤ p →
        (∀ l, ∀ t ∈ S'.J, ‖S'.g l t‖ ≤ G * S'.N ^ (-(1 / 3 : ℝ))) →
        (∀ l, ∫ t in S'.t₀..S'.t₁, ‖S'.B l t‖ ≤ 0 * Q') →
        ∀ l₁ l₂ : Fin k', l₁ ≠ l₂ →
          CoveredByIntervals (S'.visitSet p Q' l₁ l₂) C_occ (p / Q'))
    {k : ℕ} (hk : k ≤ k_star) (TG : TestGroup k) (i : Fin k)
    (hL₀TG : TG.L₀ = L₀) (hGTG : TG.G = G)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hRlo : TG.N ^ (-(1 / 3 : ℝ)) ≤ Real.sqrt R)
    (hNR : 4 ≤ TG.N * R * Real.sqrt R)
    (Y U : ℝ → R3)
    (S : GroupSystem (k + 1))
    (hSlen : S.t₁ - S.t₀ ≤ 1)
    (hSN : S.N = TG.N)
    (hSL0 : S.L₀ = L₀)
    (hSx_old : S.x i.castSucc = TG.x i)
    (hSx_last : S.x (Fin.last k) = Y)
    (hSv_old : S.v i.castSucc = TG.v i)
    (hSv_last : S.v (Fin.last k) = U)
    (hSg : ∀ l, ∀ t ∈ S.J, ‖S.g l t‖ ≤ G * S.N ^ (-(1 / 3 : ℝ)))
    (hSBzero : ∀ l t, S.B l t = 0)
    {a b : ℝ} (hab : a ≤ b) (ha : a ∈ S.J) (hb : b ∈ S.J) (hlen : b - a ≤ 1)
    {Q p : ℝ} (hQpos : 0 < Q) (hp : R / (2 * Q) ≤ p) :
    volume (Icc a b ∩ {t : ℝ | Q / 2 < probeB R (TG.v i) U t ∧
        probeB R (TG.v i) U t ≤ Q} ∩ {t : ℝ | probeR (TG.x i) Y t ≤ p}) ≤
      ENNReal.ofReal (max 8 (2 * (C_occ : ℝ)) * p / Q) := by
  let Srest := S.restrict a b hab ha hb
  have hSrest_J : Srest.J = Icc a b := rfl
  have hSrest_len : Srest.t₁ - Srest.t₀ ≤ 1 := by
    simpa [Srest, GroupSystem.restrict] using hlen
  have hSrest_N : Srest.N = TG.N := by
    simpa [Srest, GroupSystem.restrict] using hSN
  have hSrest_L0 : Srest.L₀ = L₀ := by
    simpa [Srest, GroupSystem.restrict] using hSL0
  have hSrest_xold : Srest.x i.castSucc = TG.x i := by
    simpa [Srest, GroupSystem.restrict] using hSx_old
  have hSrest_xlast : Srest.x (Fin.last k) = Y := by
    simpa [Srest, GroupSystem.restrict] using hSx_last
  have hSrest_vold : Srest.v i.castSucc = TG.v i := by
    simpa [Srest, GroupSystem.restrict] using hSv_old
  have hSrest_vlast : Srest.v (Fin.last k) = U := by
    simpa [Srest, GroupSystem.restrict] using hSv_last
  have hsub : Srest.J ⊆ S.J := by
    intro u hu
    rw [hSrest_J] at hu
    have ha' : S.t₀ ≤ a := ha.1
    have hb' : b ≤ S.t₁ := hb.2
    exact ⟨ha'.trans hu.1, hu.2.trans hb'⟩
  have hSrest_g : ∀ l, ∀ t ∈ Srest.J, ‖Srest.g l t‖ ≤ G * Srest.N ^ (-(1 / 3 : ℝ)) := by
    intro l t ht
    simpa [Srest, GroupSystem.restrict] using hSg l t (hsub ht)
  have hSrest_Bzero : ∀ l t, Srest.B l t = 0 := by
    intro l t
    simpa [Srest, GroupSystem.restrict] using hSBzero l t
  have hmain := probe_shell_duration k_star L₀ G hL₀ hG C_occ hC_occ hk TG i hL₀TG hGTG
    hR0 hR1 hRlo hNR Y U Srest hSrest_len hSrest_N hSrest_L0
    hSrest_xold hSrest_xlast hSrest_vold hSrest_vlast hSrest_g hSrest_Bzero hQpos hp
  simpa [hSrest_J] using hmain


/-- **Deterministic single-characteristic bound `(eq:single)`** for an arbitrary external
characteristic `(Y,U)` satisfying the same integral equations as the flow. -/
theorem probe_single_bounds_det
    (k_star : ℕ) (L₀ G : ℝ) (hL₀ : 0 ≤ L₀) (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {k : ℕ} (hk : k ≤ k_star) (TG : TestGroup k) (i : Fin k),
        TG.L₀ = L₀ → TG.G = G →
        ∀ (E : ℝ → R3 → R3),
          (∀ j t, TG.F j t = E t (TG.x j t)) →
          (∀ t x y, ‖E t x - E t y‖ ≤ L₀ * ‖x - y‖) →
        ∀ (Y U : ℝ → R3),
          ContinuousOn Y TG.J →
          ContinuousOn U TG.J →
          (∀ a ∈ TG.J, ∀ b ∈ TG.J, Y b - Y a = ∫ t in a..b, U t) →
          (∀ a ∈ TG.J, ∀ b ∈ TG.J, U b - U a = ∫ t in a..b, E t (Y t)) →
          ContinuousOn (fun t => E t (Y t)) TG.J →
        ∀ (R s : ℝ), 0 < R → R ≤ 1 → 0 < s → s ≤ 1 → TG.t₁ = s →
          TG.N ^ (-(1 / 3 : ℝ)) ≤ Real.sqrt R →
          4 ≤ TG.N * R * Real.sqrt R →
          probeRawIntegral (TG.x i) Y
              (probeSingleDomain (TG.x i) (TG.v i) Y U R s) 2 ≤
            C * Real.log TG.N / R ∧
          probeRawIntegral (TG.x i) Y
              (probeSingleDomain (TG.x i) (TG.v i) Y U R s) 3 ≤
            C * Real.log TG.N / R ^ 2 := by
  obtain ⟨C_occ, hC_occ⟩ :=
    proposition_1_1 (k_star + 1) L₀ G 0 (1 / 2) hL₀ hG le_rfl (by norm_num)
  refine ⟨32 * max 8 (2 * (C_occ : ℝ)), ?_, ?_⟩
  · have h8 : (0 : ℝ) < max 8 (2 * (C_occ : ℝ)) :=
      lt_of_lt_of_le (by norm_num) (le_max_left 8 _)
    exact mul_pos (by norm_num) h8
  intro k hk TG i hL₀TG hGTG E hF hE_lip Y U hY_cont hU_cont hY_int hU_int hFY_cont
    R s hR0 hR1 hs0 hs1 hTGs hRlo hNR
  let S := TG.appendCharacteristic E (fun j t _ => hF j t)
    (fun t x y => by rw [hL₀TG]; exact hE_lip t x y)
    Y U hY_cont hU_cont hY_int hU_int hFY_cont
  have hSJ : S.J = TG.J := by
    simp [S, GroupSystem.J, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]
  have hSt0 : S.t₀ = 0 := by
    simp [S, TestGroup.appendCharacteristic, GroupSystem.appendSingleton, TG.ht₀]
  have hSt1 : S.t₁ = s := by
    simp [S, TestGroup.appendCharacteristic, GroupSystem.appendSingleton, hTGs]
  have hSN : S.N = TG.N := by
    simp [S, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]
  have hSL0 : S.L₀ = L₀ := by
    simp [S, TestGroup.appendCharacteristic, GroupSystem.appendSingleton, hL₀TG]
  have hSx_old : S.x i.castSucc = TG.x i := by
    simp [S, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]
  have hSx_last : S.x (Fin.last k) = Y := by
    simp [S, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]
  have hSv_old : S.v i.castSucc = TG.v i := by
    simp [S, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]
  have hSv_last : S.v (Fin.last k) = U := by
    simp [S, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]
  have hSg : ∀ l, ∀ t ∈ S.J, ‖S.g l t‖ ≤ G * S.N ^ (-(1 / 3 : ℝ)) := by
    intro l t ht
    refine Fin.lastCases ?_ ?_ l
    · have hgl : S.g (Fin.last k) t = (0 : R3) := by
        simp [S, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]
      rw [hgl]
      have hnn : (0 : ℝ) ≤ G * S.N ^ (-(1 / 3 : ℝ)) :=
        mul_nonneg hG (Real.rpow_nonneg S.hN.le _)
      simpa using hnn
    · intro j
      have hg : S.g j.castSucc t = TG.g j t := by
        simp [S, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]
      have htT : t ∈ TG.J := by rwa [hSJ] at ht
      have hbound := TG.hg_bound j t htT
      rw [hg, hSN, ← hGTG]
      exact hbound
  have hSBzero : ∀ l t, S.B l t = 0 := by
    intro l t
    refine Fin.lastCases ?_ ?_ l
    · simp [S, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]
    · intro j
      have hB : S.B j.castSucc t = TG.B j t := by
        simp [S, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]
      rw [hB, TG.hB_zero]
  exact probe_single_bounds_core k_star L₀ G hL₀ hG C_occ hC_occ hk TG i hL₀TG hGTG
    hR0 hR1 hs0 hs1 hTGs hRlo hNR Y U S hSt0 hSt1 hSN hSL0 hSx_old hSx_last
    hSv_old hSv_last hSg hSBzero



/-- **Deterministic single-characteristic bound `(eq:single)` for a `CharacteristicSample`.**
The conclusion is exactly `probeSingleBounds`, uniformly for every sample point `j`. -/
theorem probeSingleBounds_of_isProbeMember
    (B : VlasovBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω) (ω : Ω)
        (R s : ℝ), 0 < R → R ≤ 1 → 0 < s → s ≤ B.T →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        ∀ {k : ℕ} (TG : TestGroup k) (i : Fin k),
          IsProbeMember B N k_star R s TG i →
          probeSingleBounds (TG.x i) (TG.v i)
            (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R s C := by
  obtain ⟨C_occ, hC_occ⟩ :=
    proposition_1_1 (k_star + 1) B.L0 1 0 (1 / 2) B.hL0 (by norm_num) le_rfl (by norm_num)
  refine ⟨32 * max 8 (2 * (C_occ : ℝ)), ?_, ?_⟩
  · have h8 : (0 : ℝ) < max 8 (2 * (C_occ : ℝ)) :=
      lt_of_lt_of_le (by norm_num) (le_max_left 8 _)
    exact mul_pos (by norm_num) h8
  intro N hN Ω _ S ω R s hR0 hR1 hs0 hsB hRlower
  intro k TG i hIs
  rcases hIs with ⟨hk, hNet⟩
  simp only [IsNetGroup] at hNet
  rcases hNet with ⟨hTN, hTt, hTL0, hTC0, hTEmax, hTG1, hTcls, hfield, hgpert⟩
  have hN3 : 3 ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hRloN : (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ Real.sqrt R := rlo_of_half_le hN1 hRlower
  have hNRN : 4 ≤ (N : ℝ) * R * Real.sqrt R :=
    four_le_NmulRsqrt (by exact_mod_cast hN) hR0 hRlower
  have hRlo : TG.N ^ (-(1 / 3 : ℝ)) ≤ Real.sqrt R := by
    rw [hTN]
    exact hRloN
  have hNR : 4 ≤ TG.N * R * Real.sqrt R := by
    rw [hTN]
    exact hNRN
  intro j
  let Yj : ℝ → R3 := fun t => S.Y j t ω
  let Uj : ℝ → R3 := fun t => S.U j t ω
  have hTle : TG.t₁ ≤ B.T := hTt.trans_le hsB
  have hs1 : s ≤ 1 := by
    rw [← hTt]
    exact TG.s_le_one
  let Scomb := TG.probeWithCharacteristic S ω j hTle (fun i' t _ => hfield i' t) hTL0
  have hScombJ : Scomb.J = TG.J := by
    simp [Scomb, GroupSystem.J, TestGroup.probeWithCharacteristic,
      TestGroup.appendCharacteristic, GroupSystem.appendSingleton]
  have hSt0 : Scomb.t₀ = 0 := by
    simp [Scomb, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
      GroupSystem.appendSingleton, TG.ht₀]
  have hSt1 : Scomb.t₁ = s := by
    simp [Scomb, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
      GroupSystem.appendSingleton, hTt]
  have hSN : Scomb.N = TG.N := by
    simp [Scomb, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
      GroupSystem.appendSingleton]
  have hSL0 : Scomb.L₀ = B.L0 := by
    simp [Scomb, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
      GroupSystem.appendSingleton, hTL0]
  have hSx_old : Scomb.x i.castSucc = TG.x i := by
    simp [Scomb, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
      GroupSystem.appendSingleton]
  have hSx_last : Scomb.x (Fin.last k) = Yj := by
    simp [Scomb, Yj, CharacteristicSample.Y, TestGroup.probeWithCharacteristic,
      TestGroup.appendCharacteristic, GroupSystem.appendSingleton]
  have hSv_old : Scomb.v i.castSucc = TG.v i := by
    simp [Scomb, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
      GroupSystem.appendSingleton]
  have hSv_last : Scomb.v (Fin.last k) = Uj := by
    simp [Scomb, Uj, CharacteristicSample.U, TestGroup.probeWithCharacteristic,
      TestGroup.appendCharacteristic, GroupSystem.appendSingleton]
  have hSg : ∀ l, ∀ t ∈ Scomb.J, ‖Scomb.g l t‖ ≤ 1 * Scomb.N ^ (-(1 / 3 : ℝ)) := by
    intro l t ht
    refine Fin.lastCases ?_ ?_ l
    · have hgl : Scomb.g (Fin.last k) t = (0 : R3) := by
        simp [Scomb, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
          GroupSystem.appendSingleton]
      rw [hgl]
      have hnn : (0 : ℝ) ≤ 1 * Scomb.N ^ (-(1 / 3 : ℝ)) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg Scomb.hN.le _)
      simpa using hnn
    · intro j'
      have hg : Scomb.g j'.castSucc t = TG.g j' t := by
        simp [Scomb, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
          GroupSystem.appendSingleton]
      have htT : t ∈ TG.J := by rwa [hScombJ] at ht
      have hbound := TG.hg_bound j' t htT
      rw [hg, hSN]
      simpa [hTG1] using hbound
  have hSBzero : ∀ l t, Scomb.B l t = 0 := by
    intro l t
    refine Fin.lastCases ?_ ?_ l
    · simp [Scomb, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
        GroupSystem.appendSingleton]
    · intro j'
      have hB : Scomb.B j'.castSucc t = TG.B j' t := by
        simp [Scomb, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
          GroupSystem.appendSingleton]
      rw [hB, TG.hB_zero]
  have hcore := probe_single_bounds_core k_star B.L0 1 B.hL0 (by norm_num) C_occ hC_occ
    hk TG i hTL0 hTG1 hR0 hR1 hs0 hs1 hTt hRlo hNR Yj Uj Scomb
    hSt0 hSt1 hSN hSL0 hSx_old hSx_last hSv_old hSv_last hSg hSBzero
  simpa [probeLog, hTN, Yj, Uj] using hcore



/-- **Shell duration bound in the sample setting.**  This is the intermediate deterministic
estimate `(eq:duration)` for a characteristic of a `CharacteristicSample`, on an arbitrary
closed subinterval `J' = [a,b] ⊆ [0,s]`.  It directly serves the hitting-probability estimate
`(eq:grid)`. -/
theorem probeShell_duration_of_isProbeMember
    (B : VlasovBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω) (ω : Ω)
        (R s : ℝ), 0 < R → R ≤ 1 → 0 < s → s ≤ B.T →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        ∀ {k : ℕ} (TG : TestGroup k) (i : Fin k),
          IsProbeMember B N k_star R s TG i →
          ∀ (j : Fin N) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ s →
          ∀ {Q p : ℝ}, 0 < Q → 2 * Real.sqrt R < Q → R / (2 * Q) ≤ p →
            volume (Icc a b ∩
                {t : ℝ | Q / 2 < probeB R (TG.v i) (fun u => S.U j u ω) t ∧
                  probeB R (TG.v i) (fun u => S.U j u ω) t ≤ Q} ∩
                {t : ℝ | probeR (TG.x i) (fun u => S.Y j u ω) t ≤ p}) ≤
              ENNReal.ofReal (C * p / Q) := by
  obtain ⟨C_occ, hC_occ⟩ :=
    proposition_1_1 (k_star + 1) B.L0 1 0 (1 / 2) B.hL0 (by norm_num) le_rfl (by norm_num)
  refine ⟨max 8 (2 * (C_occ : ℝ)), ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num) (le_max_left 8 _)
  intro N hN Ω _ S ω R s hR0 hR1 hs0 hsB hRlower
  intro k TG i hIs
  rcases hIs with ⟨hk, hNet⟩
  simp only [IsNetGroup] at hNet
  rcases hNet with ⟨hTN, hTt, hTL0, hTC0, hTEmax, hTG1, hTcls, hfield, hgpert⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hRloN : (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ Real.sqrt R := rlo_of_half_le hN1 hRlower
  have hNRN : 4 ≤ (N : ℝ) * R * Real.sqrt R :=
    four_le_NmulRsqrt (by exact_mod_cast hN) hR0 hRlower
  have hRlo : TG.N ^ (-(1 / 3 : ℝ)) ≤ Real.sqrt R := by
    rw [hTN]
    exact hRloN
  have hNR : 4 ≤ TG.N * R * Real.sqrt R := by
    rw [hTN]
    exact hNRN
  intro j a b h0a hab hbs
  intro Q p hQpos hQgt hp
  let Yj : ℝ → R3 := fun t => S.Y j t ω
  let Uj : ℝ → R3 := fun t => S.U j t ω
  have hTle : TG.t₁ ≤ B.T := hTt.trans_le hsB
  have hs1 : s ≤ 1 := by
    rw [← hTt]
    exact TG.s_le_one
  let Scomb := TG.probeWithCharacteristic S ω j hTle (fun i' t _ => hfield i' t) hTL0
  have hScombJ : Scomb.J = TG.J := by
    simp [Scomb, GroupSystem.J, TestGroup.probeWithCharacteristic,
      TestGroup.appendCharacteristic, GroupSystem.appendSingleton]
  have hScombJ' : Scomb.J = Icc 0 s := by
    rw [hScombJ]
    simp [GroupSystem.J, TG.ht₀, hTt]
  have hSt0 : Scomb.t₀ = 0 := by
    simp [Scomb, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
      GroupSystem.appendSingleton, TG.ht₀]
  have hSt1 : Scomb.t₁ = s := by
    simp [Scomb, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
      GroupSystem.appendSingleton, hTt]
  have hSN : Scomb.N = TG.N := by
    simp [Scomb, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
      GroupSystem.appendSingleton]
  have hSL0 : Scomb.L₀ = B.L0 := by
    simp [Scomb, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
      GroupSystem.appendSingleton, hTL0]
  have hSx_old : Scomb.x i.castSucc = TG.x i := by
    simp [Scomb, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
      GroupSystem.appendSingleton]
  have hSx_last : Scomb.x (Fin.last k) = Yj := by
    simp [Scomb, Yj, CharacteristicSample.Y, TestGroup.probeWithCharacteristic,
      TestGroup.appendCharacteristic, GroupSystem.appendSingleton]
  have hSv_old : Scomb.v i.castSucc = TG.v i := by
    simp [Scomb, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
      GroupSystem.appendSingleton]
  have hSv_last : Scomb.v (Fin.last k) = Uj := by
    simp [Scomb, Uj, CharacteristicSample.U, TestGroup.probeWithCharacteristic,
      TestGroup.appendCharacteristic, GroupSystem.appendSingleton]
  have hSg : ∀ l, ∀ t ∈ Scomb.J, ‖Scomb.g l t‖ ≤ 1 * Scomb.N ^ (-(1 / 3 : ℝ)) := by
    intro l t ht
    refine Fin.lastCases ?_ ?_ l
    · have hgl : Scomb.g (Fin.last k) t = (0 : R3) := by
        simp [Scomb, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
          GroupSystem.appendSingleton]
      rw [hgl]
      have hnn : (0 : ℝ) ≤ 1 * Scomb.N ^ (-(1 / 3 : ℝ)) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg Scomb.hN.le _)
      simpa using hnn
    · intro j'
      have hg : Scomb.g j'.castSucc t = TG.g j' t := by
        simp [Scomb, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
          GroupSystem.appendSingleton]
      have htT : t ∈ TG.J := by rwa [hScombJ] at ht
      have hbound := TG.hg_bound j' t htT
      rw [hg, hSN]
      simpa [hTG1] using hbound
  have hSBzero : ∀ l t, Scomb.B l t = 0 := by
    intro l t
    refine Fin.lastCases ?_ ?_ l
    · simp [Scomb, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
        GroupSystem.appendSingleton]
    · intro j'
      have hB : Scomb.B j'.castSucc t = TG.B j' t := by
        simp [Scomb, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
          GroupSystem.appendSingleton]
      rw [hB, TG.hB_zero]
  have hSlen : Scomb.t₁ - Scomb.t₀ ≤ 1 := by
    rw [hSt1, hSt0]
    linarith
  have ha : a ∈ Scomb.J := by
    rw [hScombJ']
    exact ⟨h0a, hab.trans hbs⟩
  have hb : b ∈ Scomb.J := by
    rw [hScombJ']
    exact ⟨h0a.trans hab, hbs⟩
  have hlen : b - a ≤ 1 := by linarith
  have hmain := probe_shell_duration_restrict k_star B.L0 1 B.hL0 (by norm_num) C_occ hC_occ
    hk TG i hTL0 hTG1 hR0 hR1 hRlo hNR Yj Uj Scomb hSlen hSN hSL0
    hSx_old hSx_last hSv_old hSv_last hSg hSBzero hab ha hb hlen hQpos hp
  -- `hmain` is stated with `probeB`/`probeR` on `Yj, Uj`, definitionally the lambda forms.
  simpa [Yj, Uj] using hmain


end Section1
end CoulombR3
