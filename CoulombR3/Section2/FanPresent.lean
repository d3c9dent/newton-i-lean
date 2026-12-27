import CoulombR3.Section1.ShellMoment
import CoulombR3.Section2.Fan

/-!
# Present edges meet `r q ≤ b₀`

The second-moment bound `TestGroup.totalWeight_rq_second_moment` is the integral form of
the estimate under \eqref{eq:w}. Dividing by `A₀ log N` and comparing with
`fan_present_forces_close` shows that a present edge, `w ≥ N^{-α₀}`, cannot stay in
`r q > b₀` throughout `[0, s]`.
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section2

open Section1

set_option autoImplicit false

/-- The block-count second moment is at most the presence budget `(3 + C) L³ / (A₀ N)`. -/
lemma rq_moment_le_present_budget {A0 C L m N : ℝ}
    (hA : 0 < A0) (hL : 1 ≤ L) (hN : 0 < N) (hm : 1 + m ≤ 3 * L) :
    (1 / (A0 * L)) * ((1 + m) / N + C * L ^ 4 / N) ≤
      (2 + (C + 1)) * L ^ 3 / (A0 * N) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hL3 : (1 : ℝ) ≤ L ^ 3 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hL 3
  have hleft : (1 + m) / (A0 * L * N) ≤ 3 / (A0 * N) := by
    have hdiv : (1 + m) / (A0 * L * N) ≤ (3 * L) / (A0 * L * N) :=
      div_le_div_of_nonneg_right hm (mul_pos (mul_pos hA hL0) hN).le
    have hid : (3 * L) / (A0 * L * N) = 3 / (A0 * N) := by
      field_simp [hA.ne', hL0.ne', hN.ne']
    exact hdiv.trans_eq hid
  have hCterm : C * L ^ 4 / (A0 * L * N) = C * L ^ 3 / (A0 * N) := by
    field_simp [hA.ne', hL0.ne', hN.ne']
  have h3 : 3 / (A0 * N) ≤ 3 * L ^ 3 / (A0 * N) := by
    have hmul : 3 ≤ 3 * L ^ 3 := by nlinarith [hL3]
    exact div_le_div_of_nonneg_right hmul (mul_pos hA hN).le
  have hid : (1 / (A0 * L)) * ((1 + m) / N + C * L ^ 4 / N) =
      (1 + m) / (A0 * L * N) + C * L ^ 4 / (A0 * L * N) := by
    field_simp [hA.ne', hL0.ne', hN.ne']
  rw [hid, hCterm]
  calc (1 + m) / (A0 * L * N) + C * L ^ 3 / (A0 * N)
      ≤ 3 / (A0 * N) + C * L ^ 3 / (A0 * N) := add_le_add hleft le_rfl
    _ ≤ 3 * L ^ 3 / (A0 * N) + C * L ^ 3 / (A0 * N) := add_le_add h3 le_rfl
    _ = (3 + C) * L ^ 3 / (A0 * N) := by field_simp [hA.ne', hN.ne']
    _ = (2 + (C + 1)) * L ^ 3 / (A0 * N) := by ring

/-- A present edge on a test group meets `r q ≤ b₀` at some time.
`b₀ = fanInner N = N^{-1/2 + 2 γ₀}`, and presence means the weight is at least `N^{-α₀}`. -/
theorem testGroup_present_edge_hits (k_star : ℕ) (L₀ G C₀ Emax A0 : ℝ)
    (hL₀ : 0 ≤ L₀) (hG : 0 ≤ G) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax) (hA0 : 0 < A0) :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ (k : ℕ), k ≤ k_star →
      ∀ (TG : TestGroup k),
        TG.L₀ = L₀ → TG.G = G → TG.C₀ = C₀ → TG.Emax = Emax →
        ∀ i j, TG.sim i j →
          ∀ T : ℝ, 0 < T → TG.t₁ ≤ T →
            N0 ≤ TG.N →
            TG.N ^ (-alpha0) ≤ totalWeight TG i j T A0 →
            ∃ t ∈ TG.J, TG.r i j t * TG.qScale i j t ≤ fanInner TG.N := by
  obtain ⟨C, hCpos, hmom⟩ :=
    TestGroup.totalWeight_rq_second_moment k_star L₀ G C₀ Emax hL₀ hG hC₀ hEmax
  obtain ⟨Nclose, hNclose, hforce⟩ :=
    fan_present_forces_close A0 (C + 1) hA0 (by linarith)
  obtain ⟨Nlog, _, hlog⟩ := eventually_log_le_fanInner_power
  refine ⟨max (max Nclose Nlog) 3, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro k hk TG hL₀_eq hG_eq hC₀_eq hE_eq i j hsim T hT hsT hN hw
  by_contra hmiss
  have hb0 : 0 < fanInner TG.N := fanInner_pos (lt_of_lt_of_le (by norm_num) hN)
  have hle : ∀ t ∈ TG.J, fanInner TG.N ≤ TG.r i j t * TG.qScale i j t := by
    intro t ht
    have hnot : ¬ TG.r i j t * TG.qScale i j t ≤ fanInner TG.N := by
      intro hbad
      exact hmiss ⟨t, ht, hbad⟩
    exact (not_le.mp hnot).le
  have hmom' :=
    hmom k hk TG hL₀_eq hG_eq hC₀_eq hE_eq i j hsim T A0 (fanInner TG.N) hT hA0 hsT hb0 hle
  let L : ℝ := Real.log TG.N
  have hLgt : 1 < L := one_lt_log_of_three_le TG.hN3
  have hL1 : 1 ≤ L := le_of_lt hLgt
  have hceil : (blockCount TG.N : ℝ) ≤ L + 1 := by
    unfold blockCount
    exact (Nat.ceil_lt_add_one
      (Real.log_nonneg (by linarith [TG.hN3] : (1 : ℝ) ≤ TG.N))).le
  have hm : 1 + (blockCount TG.N : ℝ) ≤ 3 * L := by
    have h12 : L + 2 ≤ 3 * L := by linarith
    linarith
  have hbudget :=
    rq_moment_le_present_budget (A0 := A0) (C := C) (L := L)
      (m := (blockCount TG.N : ℝ)) (N := TG.N) hA0 hL1 TG.hN hm
  have hmoment : totalWeight TG i j T A0 * fanInner TG.N ^ 2 ≤
      (2 + (C + 1)) * L ^ 3 / (A0 * TG.N) := hmom'.trans hbudget
  have hNclose_le : Nclose ≤ TG.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNlog_le : Nlog ≤ TG.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hLγ : L ≤ TG.N ^ gamma0 := hlog TG.N hNlog_le
  exact hforce TG.N L (totalWeight TG i j T A0) hNclose_le
    (le_trans (by norm_num) hL1) hLγ hmoment hw

/-- Time spent at separation `r ≤ p` is `O(p N^{1/3})`, since `q ≳ N^{-1/3}`. -/
theorem testGroup_close_volume (k_star : ℕ) (L₀ G C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hG : 0 ≤ G) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), k ≤ k_star →
      ∀ (TG : TestGroup k),
        TG.L₀ = L₀ → TG.G = G → TG.C₀ = C₀ → TG.Emax = Emax →
        ∀ i j, TG.sim i j →
          ∀ p : ℝ, 0 < p →
            volume {t | t ∈ TG.J ∧ TG.r i j t ≤ p} ≤
              ENNReal.ofReal (C * p * TG.N ^ (1 / 3 : ℝ)) := by
  classical
  obtain ⟨Cshell, hCshell, hshell⟩ :=
    TestGroup.shell_volume_bound k_star L₀ G C₀ Emax hL₀ hG hC₀ hEmax
  refine ⟨4 * Cshell, by linarith, ?_⟩
  intro k hk TG hL₀_eq hG_eq hC₀_eq hE_eq i j hsim p hp
  have hN : 0 < TG.N := TG.hN
  let nMax : ℕ := Nat.ceil (Real.logb 2 (TG.N ^ (1 / 3 : ℝ)))
  let Qn : ℕ → ℝ := fun n => ((2 : ℝ) ^ n)⁻¹
  let idx : Finset ℕ := Finset.range (nMax + 1)
  let piece : ℕ → Set ℝ := fun n =>
    {t | t ∈ TG.J ∧ Qn n / 2 < TG.qScale i j t ∧ TG.qScale i j t ≤ Qn n ∧ TG.r i j t ≤ p}
  let close : Set ℝ := {t | t ∈ TG.J ∧ TG.r i j t ≤ p}
  have hpiece_le : ∀ n ∈ idx, volume (piece n) ≤ ENNReal.ofReal (Cshell * p * (2 : ℝ) ^ n) := by
    intro n hn
    have hQpos : 0 < Qn n := by positivity
    have hQ1 : Qn n ≤ 1 := by
      unfold Qn
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hvol := hshell k hk TG hL₀_eq hG_eq hC₀_eq hE_eq i j hsim (Qn n) hQpos hQ1 p hp
    have hrew : Cshell * p / Qn n = Cshell * p * (2 : ℝ) ^ n := by
      unfold Qn
      field_simp
    simpa [piece, hrew] using hvol
  have hcover : close ⊆ ⋃ n ∈ idx, piece n := by
    intro t ht
    have htJ : t ∈ TG.J := ht.1
    have hq0 : 0 < TG.qScale i j t := TG.qScale_pos hsim htJ
    have hq1 : TG.qScale i j t ≤ 1 := TG.qScale_le_one i j t
    obtain ⟨n, hn_gt, hn_le, hn_log⟩ := exists_dyadic_shell hq0 hq1
    have hinv_le : (TG.qScale i j t)⁻¹ ≤ TG.N ^ (1 / 3 : ℝ) := by
      have hge := TG.qScale_ge_N_neg_third hsim htJ
      have h1 := inv_anti₀ (Real.rpow_pos_of_pos hN _) hge
      rw [← Real.rpow_neg hN.le] at h1
      simpa using h1
    have hlog_le : Real.logb 2 (TG.qScale i j t)⁻¹ ≤ Real.logb 2 (TG.N ^ (1 / 3 : ℝ)) := by
      rw [Real.logb, Real.logb]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (inv_pos.mpr hq0) hinv_le)
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    have hn_max : n ≤ nMax := by
      have hn : (n : ℝ) ≤ (nMax : ℝ) :=
        (hn_log.trans hlog_le).trans (Nat.le_ceil _)
      exact_mod_cast hn
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    refine Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn_max), ?_⟩
    refine ⟨htJ, ?_, hn_le, ht.2⟩
    have hhalf : Qn n / 2 = ((2 : ℝ) ^ (n + 1))⁻¹ := by
      unfold Qn
      rw [pow_succ, mul_inv]
      ring
    rwa [hhalf]
  have hunion : volume close ≤ ∑ n ∈ idx, volume (piece n) :=
    (measure_mono hcover).trans (measure_biUnion_finset_le idx piece)
  have hsum_vol : ∑ n ∈ idx, volume (piece n) ≤
      ∑ n ∈ idx, ENNReal.ofReal (Cshell * p * (2 : ℝ) ^ n) :=
    Finset.sum_le_sum hpiece_le
  have hsum_real : ∑ n ∈ idx, ENNReal.ofReal (Cshell * p * (2 : ℝ) ^ n) =
      ENNReal.ofReal (∑ n ∈ idx, Cshell * p * (2 : ℝ) ^ n) := by
    induction idx using Finset.induction with
    | empty => simp
    | insert n s hn ih =>
        rw [Finset.sum_insert hn, Finset.sum_insert hn, ih, ENNReal.ofReal_add]
        · positivity
        · exact Finset.sum_nonneg fun m _ => by positivity
  have hgeom : ∑ n ∈ idx, (2 : ℝ) ^ n = (2 : ℝ) ^ (nMax + 1) - 1 := by
    unfold idx
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    ring
  have hpow : (2 : ℝ) ^ (nMax + 1) ≤ 4 * TG.N ^ (1 / 3 : ℝ) := by
    have hbase : (1 : ℝ) ≤ TG.N ^ (1 / 3 : ℝ) :=
      Real.one_le_rpow (by linarith [TG.hN3]) (by norm_num)
    have hy : (nMax : ℝ) ≤ Real.logb 2 (TG.N ^ (1 / 3 : ℝ)) + 1 :=
      (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) hbase)).le
    have htwo : (2 : ℝ) ^ (nMax + 1) ≤ (2 : ℝ) ^ (Real.logb 2 (TG.N ^ (1 / 3 : ℝ)) + 2) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      have hcast : ((nMax + 1 : ℕ) : ℝ) = (nMax : ℝ) + 1 := by norm_cast
      linarith
    have hlogb : (2 : ℝ) ^ (Real.logb 2 (TG.N ^ (1 / 3 : ℝ))) = TG.N ^ (1 / 3 : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) (Real.rpow_pos_of_pos hN _)
    calc (2 : ℝ) ^ (nMax + 1)
        ≤ (2 : ℝ) ^ (Real.logb 2 (TG.N ^ (1 / 3 : ℝ)) + 2) := htwo
      _ = (2 : ℝ) ^ (Real.logb 2 (TG.N ^ (1 / 3 : ℝ))) * (2 : ℝ) ^ 2 := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          ring
      _ = TG.N ^ (1 / 3 : ℝ) * 4 := by
          rw [hlogb]
          norm_num
      _ = 4 * TG.N ^ (1 / 3 : ℝ) := by ring
  have hsum_le : ∑ n ∈ idx, Cshell * p * (2 : ℝ) ^ n ≤
      4 * Cshell * p * TG.N ^ (1 / 3 : ℝ) := by
    have hfac : ∑ n ∈ idx, Cshell * p * (2 : ℝ) ^ n =
        Cshell * p * ∑ n ∈ idx, (2 : ℝ) ^ n := by
      rw [Finset.mul_sum]
    rw [hfac, hgeom]
    have hle : (2 : ℝ) ^ (nMax + 1) - 1 ≤ 4 * TG.N ^ (1 / 3 : ℝ) := by linarith
    have hnn : 0 ≤ Cshell * p := by positivity
    have hmul := mul_le_mul_of_nonneg_left hle hnn
    have hre : Cshell * p * (4 * TG.N ^ (1 / 3 : ℝ)) =
        4 * Cshell * p * TG.N ^ (1 / 3 : ℝ) := by ring
    exact hmul.trans_eq hre
  calc volume close
      ≤ ∑ n ∈ idx, ENNReal.ofReal (Cshell * p * (2 : ℝ) ^ n) := hunion.trans hsum_vol
    _ = ENNReal.ofReal (∑ n ∈ idx, Cshell * p * (2 : ℝ) ^ n) := hsum_real
    _ ≤ ENNReal.ofReal (4 * Cshell * p * TG.N ^ (1 / 3 : ℝ)) :=
        ENNReal.ofReal_le_ofReal hsum_le

end Section2
end CoulombR3
