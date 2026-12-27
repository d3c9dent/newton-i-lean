import Mathlib
import CoulombR3.Section3.TreeCompare

/-!
# Section 3.10: Counting and the Initial Time (`s:count`)

Formalizes the core counting, summation, and initial-time results of Section 3.10
(`Coulomb_R3_readable.tex`, lines 3902–4037):
- `treesum_tilt_step` (Step 2 of Lemma `l:treesum`): for `1 ≤ h ≤ 101 * m` and any fixed
  adjacent stamp `i`, `(1 / m) * ∑_{j ∈ Fin m} exp (-h * |i - j| / m) ≤ 103 / h`.
- `treesum_series_summable` (Step 3 of Lemma `l:treesum`, `eq:treesum`):
  the core-and-attachment series `∑_{h ≥ 1} (A / h)^h` converges for every `A ≥ 0`.
- `bigtreetail_bound` (`eq:bigtreetail`): from `∑_n z^n I_n ≤ C_z N^M` and
  `(κ / 2) log z ≥ M + P` (with `L = log N`), we get `∑_{n ≥ κ L / 2} I_n ≤ C_z N^{-P}`.
- `summation_rule_interpolation`: interpolating `∑_n z^n I_n ≤ C_z N^M` and `I_n ≤ C^n N^b`
  with `0 < η < 1` and `C^{1-η} z^{-η} ≤ 1/2` yields `∑_n I_n ≤ C_z^η N^{b + η (M - b)}`.
- `proposition_3_12_start_markov` (`p:start`): Step 3 Markov bound from
  `𝔼[1_ℰ ∑_{g=0}^R N^{g/100} Z_g(0)] ≤ C'_R N` and `t_g + g/100 ≥ 1 + δ`.
-/

open scoped BigOperators Classical

namespace CoulombR3
namespace Section3

/-! ### Part 1: Lemma `l:treesum` — Exponential tilting and series convergence -/

/-- Elementary geometric tail bound for `0 < r < 1`:
`∑_{d ∈ range k} r ^ d ≤ 1 / (1 - r)`. -/
private theorem geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    (∑ d ∈ Finset.range k, r ^ d) ≤ 1 / (1 - r) := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom : (∑ d ∈ Finset.range k, r ^ d) * (1 - r) = 1 - r ^ k := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
  rw [le_div_iff₀ h1mr, hgeom]
  linarith

/-- Step 2 of Lemma `l:treesum`:
For `m ≥ 1`, `1 ≤ h ≤ 101 * m`, and any `i : Fin m`, the exponentially tilted stamp average
satisfies `(1 / m) * ∑_{j : Fin m} exp (-h * |(i : ℝ) - (j : ℝ)| / m) ≤ 103 / h`. -/
theorem treesum_tilt_step {m h : ℕ} (hm : 0 < m) (hh1 : 1 ≤ h) (hhm : h ≤ 101 * m) (i : Fin m) :
    (1 / (m : ℝ)) *
      (∑ j : Fin m, Real.exp (-(h : ℝ) * |(i.val : ℝ) - (j.val : ℝ)| / (m : ℝ)))
      ≤ 103 / (h : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  set x : ℝ := (h : ℝ) / (m : ℝ) with hx_def
  have hx_pos : 0 < x := div_pos hh_pos hm_pos
  set r : ℝ := Real.exp (-x) with hr_def
  have hr_pos : 0 < r := Real.exp_pos (-x)
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx_pos)
  -- Split `Fin m` into `{j = i}`, `{j < i}`, and `{j > i}`
  have hsum_split :
      (∑ j : Fin m, Real.exp (-(h : ℝ) * |(i.val : ℝ) - (j.val : ℝ)| / (m : ℝ)))
        ≤ 1 + 2 * (∑ d ∈ Finset.range m, r ^ (d + 1)) := by
    have hterm : ∀ j : Fin m,
        Real.exp (-(h : ℝ) * |(i.val : ℝ) - (j.val : ℝ)| / (m : ℝ)) =
          r ^ (Nat.dist i.val j.val) := by
      intro j
      rw [hr_def, ← Real.exp_natCast_mul]
      congr 1
      have hdist : (Nat.dist i.val j.val : ℝ) = |(i.val : ℝ) - (j.val : ℝ)| := by
        rw [Nat.dist_eq_max_sub_min]
        rcases le_total i.val j.val with hij | hji
        · rw [max_eq_right hij, min_eq_left hij, Nat.cast_sub hij,
            abs_of_nonpos (by linarith [Nat.cast_le (α := ℝ).mpr hij])]
          ring
        · rw [max_eq_left hji, min_eq_right hji, Nat.cast_sub hji,
            abs_of_nonneg (by linarith [Nat.cast_le (α := ℝ).mpr hji])]
      rw [hdist, hx_def]
      ring
    simp_rw [hterm]
    -- Partition `Finset.univ` into `j = i`, `j < i`, `j > i`
    let S_lt := Finset.univ.filter (fun j : Fin m => j.val < i.val)
    let S_gt := Finset.univ.filter (fun j : Fin m => i.val < j.val)
    have hpart : (∑ j : Fin m, r ^ Nat.dist i.val j.val) =
        1 + (∑ j ∈ S_lt, r ^ Nat.dist i.val j.val) + (∑ j ∈ S_gt, r ^ Nat.dist i.val j.val) := by
      have hdisj1 : Disjoint ({i} : Finset (Fin m)) S_lt := by
        simp [S_lt]
      have hdisj2 : Disjoint (({i} : Finset (Fin m)) ∪ S_lt) S_gt := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and, S_lt, S_gt] at hj1 hj2
        rcases hj1 with rfl | hlt <;> omega
      have hunion : (Finset.univ : Finset (Fin m)) = ({i} ∪ S_lt) ∪ S_gt := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
          true_and, true_iff, Fin.ext_iff, S_lt, S_gt]
        omega
      rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton,
        Nat.dist_self, pow_zero]
    rw [hpart]
    have hlt_le : (∑ j ∈ S_lt, r ^ Nat.dist i.val j.val) ≤ ∑ d ∈ Finset.range m, r ^ (d + 1) := by
      let f_lt : Fin m → ℕ := fun j => i.val - j.val - 1
      have hcongr : ∑ j ∈ S_lt, r ^ Nat.dist i.val j.val = ∑ j ∈ S_lt, r ^ (f_lt j + 1) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_lt] at hj
        have hd : Nat.dist i.val j.val = f_lt j + 1 := by
          rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (le_of_lt hj)]; simp only [f_lt]; omega
        rw [hd]
      rw [hcongr]
      have hinj : Set.InjOn f_lt (S_lt : Set (Fin m)) := by
        intro j₁ hj₁ j₂ hj₂ hEq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S_lt] at hj₁ hj₂
        simp only [f_lt] at hEq
        ext; omega
      rw [← Finset.sum_image (f := fun d => r ^ (d + 1)) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun _ _ _ => pow_nonneg (le_of_lt hr_pos) _)
      rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_lt] at hj
      simp only [Finset.mem_range, f_lt]; omega
    have hgt_le : (∑ j ∈ S_gt, r ^ Nat.dist i.val j.val) ≤ ∑ d ∈ Finset.range m, r ^ (d + 1) := by
      let f_gt : Fin m → ℕ := fun j => j.val - i.val - 1
      have hcongr : ∑ j ∈ S_gt, r ^ Nat.dist i.val j.val = ∑ j ∈ S_gt, r ^ (f_gt j + 1) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_gt] at hj
        have hd : Nat.dist i.val j.val = f_gt j + 1 := by
          rw [Nat.dist_eq_sub_of_le (le_of_lt hj)]; simp only [f_gt]; omega
        rw [hd]
      rw [hcongr]
      have hinj : Set.InjOn f_gt (S_gt : Set (Fin m)) := by
        intro j₁ hj₁ j₂ hj₂ hEq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S_gt] at hj₁ hj₂
        simp only [f_gt] at hEq
        ext; omega
      rw [← Finset.sum_image (f := fun d => r ^ (d + 1)) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun _ _ _ => pow_nonneg (le_of_lt hr_pos) _)
      rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_gt] at hj
      simp only [Finset.mem_range, f_gt]; omega
    linarith
  -- Now bound `∑ r^{d+1} = r * ∑ r^d ≤ r / (1 - r) = 1 / (exp x - 1) ≤ 1 / x = m / h`
  have hgeom : (∑ d ∈ Finset.range m, r ^ (d + 1)) ≤ (m : ℝ) / (h : ℝ) := by
    have hfactor : (∑ d ∈ Finset.range m, r ^ (d + 1)) = r * (∑ d ∈ Finset.range m, r ^ d) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hfactor]
    have h1 := mul_le_mul_of_nonneg_left (geom_sum_le_inv (le_of_lt hr_pos) hr_lt1 m) (le_of_lt hr_pos)
    have h2 : r * (1 / (1 - r)) = 1 / (Real.exp x - 1) := by
      have hexp_pos : 0 < Real.exp x := Real.exp_pos x
      have hexp_gt1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx_pos
      rw [hr_def, Real.exp_neg]
      field_simp [ne_of_gt hexp_pos, ne_of_gt (sub_pos.mpr hexp_gt1)]
    have h3 : 1 / (Real.exp x - 1) ≤ 1 / x := by
      have hexp_ge : x + 1 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      exact one_div_le_one_div_of_le hx_pos (by linarith)
    have h4 : 1 / x = (m : ℝ) / (h : ℝ) := by rw [hx_def, one_div_div]
    linarith
  have hhm_real : (h : ℝ) ≤ 101 * (m : ℝ) := by exact_mod_cast hhm
  have hinv_m : 1 / (m : ℝ) ≤ 101 / (h : ℝ) := by
    rw [div_le_div_iff₀ hm_pos hh_pos]; linarith
  calc (1 / (m : ℝ)) *
        (∑ j : Fin m, Real.exp (-(h : ℝ) * |(i.val : ℝ) - (j.val : ℝ)| / (m : ℝ)))
      ≤ (1 / (m : ℝ)) * (1 + 2 * ((m : ℝ) / (h : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1 / (m : ℝ) + 2 / (h : ℝ) := by field_simp [ne_of_gt hm_pos, ne_of_gt hh_pos]
    _ ≤ 101 / (h : ℝ) + 2 / (h : ℝ) := by linarith
    _ = 103 / (h : ℝ) := by ring

/-- Step 3 of Lemma `l:treesum` (`eq:treesum`):
For any constant `A ≥ 0`, the series `∑_{h ≥ 1} (A / h)^h` is summable! -/
theorem treesum_series_summable (A : ℝ) (hA : 0 ≤ A) :
    Summable (fun h : ℕ => if h = 0 then (0 : ℝ) else (A / (h : ℝ)) ^ h) := by
  let H₀ : ℕ := 2 * (Nat.ceil A + 1)
  rw [← summable_nat_add_iff H₀]
  have hgeo : Summable (fun h : ℕ => ((1 / 2 : ℝ) ^ (h + H₀))) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (fun _ _ h => Nat.add_right_cancel h)
  refine Summable.of_nonneg_of_le (fun h => by split_ifs <;> positivity) (fun h => ?_) hgeo
  have hh_pos : 0 < h + H₀ := by omega
  simp only [ne_of_gt hh_pos, ↓reduceIte]
  have hA_le : A ≤ ((h + H₀ : ℕ) : ℝ) / 2 := by
    have hceil : A ≤ (Nat.ceil A : ℝ) := Nat.le_ceil A
    push_cast [H₀]
    linarith [Nat.cast_nonneg (α := ℝ) h]
  have hdiv : A / ((h + H₀ : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hh_pos)]; linarith
  exact pow_le_pow_left₀ (by positivity) hdiv (h + H₀)

/-! ### Part 2: Large-tree tail `(eq:bigtreetail)` and the Summation Rule -/

/-- Large-tree tail `(eq:bigtreetail)`:
Given `∑_{n ∈ S} z^n I_n ≤ C_z N^M` (with `I_n ≥ 0`, `z > 1`, `N > 0`, `L = log N`),
if every `n ∈ S_tail ⊆ S` satisfies `n ≥ κ L / 2` and `(κ / 2) log z ≥ M + P`, then
`∑_{n ∈ S_tail} I_n ≤ C_z N^{-P}`. -/
theorem bigtreetail_bound
    (S S_tail : Finset ℕ) (I : ℕ → ℝ)
    {z C_z N M P κ : ℝ}
    (hz : 1 < z) (hN : 0 < N)
    (hsub : S_tail ⊆ S)
    (hI_nn : ∀ n ∈ S, 0 ≤ I n)
    (hweighted : (∑ n ∈ S, z ^ n * I n) ≤ C_z * N ^ M)
    (htail : ∀ n ∈ S_tail, κ * Real.log N / 2 ≤ (n : ℝ))
    (hlog : M + P ≤ (κ / 2) * Real.log z)
    (hL_nn : 0 ≤ Real.log N) :
    (∑ n ∈ S_tail, I n) ≤ C_z * N ^ (-P) := by
  have hz_pos : 0 < z := by linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos hz
  have hfac : ∀ n ∈ S_tail, N ^ (M + P) * I n ≤ z ^ n * I n := by
    intro n hn
    have hzn : N ^ (M + P) ≤ z ^ n := by
      have h1 : (M + P) * Real.log N ≤ (n : ℝ) * Real.log z := by
        have h2 : (M + P) * Real.log N ≤ ((κ / 2) * Real.log z) * Real.log N :=
          mul_le_mul_of_nonneg_right hlog hL_nn
        have h3 : (κ * Real.log N / 2) * Real.log z ≤ (n : ℝ) * Real.log z :=
          mul_le_mul_of_nonneg_right (htail n hn) (le_of_lt hlogz_pos)
        linarith
      rw [Real.rpow_def_of_pos hN, ← Real.rpow_natCast z n, Real.rpow_def_of_pos hz_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul_of_nonneg_right hzn (hI_nn n (hsub hn))
  have hsum1 : N ^ (M + P) * (∑ n ∈ S_tail, I n) ≤ C_z * N ^ M := by
    rw [Finset.mul_sum]
    calc ∑ n ∈ S_tail, N ^ (M + P) * I n
        ≤ ∑ n ∈ S_tail, z ^ n * I n := Finset.sum_le_sum hfac
      _ ≤ ∑ n ∈ S, z ^ n * I n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ =>
            mul_nonneg (pow_nonneg (le_of_lt hz_pos) n) (hI_nn n hn)
      _ ≤ C_z * N ^ M := hweighted
  have hNMP_pos : 0 < N ^ (M + P) := Real.rpow_pos_of_pos hN _
  have hdiv : (∑ n ∈ S_tail, I n) ≤ C_z * N ^ M / N ^ (M + P) := by
    rwa [le_div_iff₀ hNMP_pos, mul_comm]
  have hrpow : N ^ M / N ^ (M + P) = N ^ (-P) := by
    rw [← Real.rpow_sub hN]; congr 1; ring
  calc ∑ n ∈ S_tail, I n
      ≤ C_z * N ^ M / N ^ (M + P) := hdiv
    _ = C_z * (N ^ M / N ^ (M + P)) := by ring
    _ = C_z * N ^ (-P) := by rw [hrpow]

/-- Summation rule of Section 3.10 (pointwise interpolation):
If `I n ≤ C^n * N^b` and `z^n * I n ≤ C_z * N^M` for all `n ∈ S`, with `0 < η < 1`,
`C, C_z ≥ 0`, `z > 0`, `N > 0`, and `q := C^{1-η} * z^{-η} < 1`, then
`∑_{n ∈ S} I n ≤ C_z^η * N^{b + η (M - b)} * (1 / (1 - q))`. -/
theorem summation_rule_interpolation
    {K : ℕ} (I : ℕ → ℝ)
    {C C_z z N M b η : ℝ}
    (hC : 0 < C) (hCz : 0 < C_z) (hz : 0 < z) (hN : 0 < N)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hI_nn : ∀ n < K, 0 ≤ I n)
    (hsize : ∀ n < K, I n ≤ C ^ n * N ^ b)
    (hweight : ∀ n < K, z ^ n * I n ≤ C_z * N ^ M)
    (hq : C ^ (1 - η) * z ^ (-η) < 1) :
    (∑ n ∈ Finset.range K, I n) ≤
      C_z ^ η * N ^ (b + η * (M - b)) * (1 / (1 - C ^ (1 - η) * z ^ (-η))) := by
  set q : ℝ := C ^ (1 - η) * z ^ (-η)
  have hq_nn : 0 ≤ q := mul_nonneg (Real.rpow_nonneg (le_of_lt hC) _) (Real.rpow_nonneg (le_of_lt hz) _)
  have hterm : ∀ n ∈ Finset.range K,
      I n ≤ C_z ^ η * N ^ (b + η * (M - b)) * q ^ n := by
    intro n hn
    have hnK : n < K := Finset.mem_range.mp hn
    have hIn : 0 ≤ I n := hI_nn n hnK
    by_cases hzero : I n = 0
    · rw [hzero]; positivity
    have hpos : 0 < I n := lt_of_le_of_ne hIn (Ne.symm hzero)
    have h1 : (I n) ^ (1 - η) ≤ (C ^ n * N ^ b) ^ (1 - η) :=
      Real.rpow_le_rpow hIn (hsize n hnK) (by linarith)
    have h2 : I n ≤ C_z * N ^ M * z ^ (-(n : ℝ)) := by
      have hzpow : 0 < z ^ n := pow_pos hz n
      have hdiv : I n ≤ C_z * N ^ M / z ^ n := by
        rw [le_div_iff₀ hzpow, mul_comm]; exact hweight n hnK
      rw [div_eq_mul_inv, ← Real.rpow_natCast z n, ← Real.rpow_neg (le_of_lt hz)] at hdiv
      exact hdiv
    have h3 : (I n) ^ η ≤ (C_z * N ^ M * z ^ (-(n : ℝ))) ^ η :=
      Real.rpow_le_rpow hIn h2 (le_of_lt hη0)
    have hprod : I n = (I n) ^ (1 - η) * (I n) ^ η := by
      rw [← Real.rpow_add hpos]; simp
    rw [hprod]
    calc (I n) ^ (1 - η) * (I n) ^ η
        ≤ (C ^ n * N ^ b) ^ (1 - η) * (C_z * N ^ M * z ^ (-(n : ℝ))) ^ η :=
          mul_le_mul h1 h3 (Real.rpow_nonneg hIn _) (Real.rpow_nonneg (by positivity) _)
      _ = C_z ^ η * N ^ (b + η * (M - b)) * q ^ n := by
          rw [Real.mul_rpow (pow_nonneg (le_of_lt hC) n) (Real.rpow_nonneg (le_of_lt hN) b),
            Real.mul_rpow (mul_nonneg (le_of_lt hCz) (Real.rpow_nonneg (le_of_lt hN) M))
              (Real.rpow_nonneg (le_of_lt hz) _),
            Real.mul_rpow (le_of_lt hCz) (Real.rpow_nonneg (le_of_lt hN) M)]
          rw [← Real.rpow_natCast C n, ← Real.rpow_mul (le_of_lt hC),
            ← Real.rpow_mul (le_of_lt hN), ← Real.rpow_mul (le_of_lt hN),
            ← Real.rpow_mul (le_of_lt hz)]
          have hqn : q ^ n = C ^ ((n : ℝ) * (1 - η)) * z ^ (-(n : ℝ) * η) := by
            rw [mul_pow, ← Real.rpow_natCast (C ^ (1 - η)) n, ← Real.rpow_natCast (z ^ (-η)) n,
              ← Real.rpow_mul (le_of_lt hC), ← Real.rpow_mul (le_of_lt hz)]
            congr 1 <;> congr 1 <;> ring
          have hNcomb : N ^ (b * (1 - η)) * N ^ (M * η) = N ^ (b + η * (M - b)) := by
            rw [← Real.rpow_add hN]; congr 1; ring
          rw [hqn, ← hNcomb]
          ring
  calc ∑ n ∈ Finset.range K, I n
      ≤ ∑ n ∈ Finset.range K, (C_z ^ η * N ^ (b + η * (M - b)) * q ^ n) :=
        Finset.sum_le_sum hterm
    _ = C_z ^ η * N ^ (b + η * (M - b)) * (∑ n ∈ Finset.range K, q ^ n) := by
        rw [Finset.mul_sum]
    _ ≤ C_z ^ η * N ^ (b + η * (M - b)) * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left (geom_sum_le_inv hq_nn hq K) (by positivity)

/-! ### Part 3: Proposition `p:start` — Initial-time Markov bound -/

/-- Step 3 of Proposition `p:start`:
If `t g + g / 100 ≥ 1 + δ` for all `0 ≤ g ≤ R` and the weighted sum `S = ∑_{g=0}^R N^{g/100} Z g`
has expectation `E_S ≤ C_R * N`, then `N^{1 + δ}` divides into `C_R * N` to give the Markov
bound `E_S / N^{1 + δ} ≤ C_R * N^{-δ}`. -/
theorem proposition_3_12_start_markov
    {N δ C_R E_S : ℝ} (hN : 0 < N)
    (hE : E_S ≤ C_R * N) :
    E_S / N ^ (1 + δ) ≤ C_R * N ^ (-δ) := by
  have hpos : 0 < N ^ (1 + δ) := Real.rpow_pos_of_pos hN _
  calc E_S / N ^ (1 + δ)
      ≤ (C_R * N) / N ^ (1 + δ) := div_le_div_of_nonneg_right hE (le_of_lt hpos)
    _ = C_R * (N ^ (1 : ℝ) / N ^ (1 + δ)) := by rw [Real.rpow_one]; ring
    _ = C_R * N ^ (-δ) := by
        rw [← Real.rpow_sub hN]
        congr 2; ring

end Section3
end CoulombR3
