import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import CoulombR3.Section1.Defs

/-!
# Section 2.2: Many short paths with the same endpoints (`s:paths`)

Deterministic core of Proposition `p:fan`. The fixed scales are
`γ₀ = 10⁻⁷`, `β₀ = γ₀ / 2`, `α₀ = 10⁻⁵ β₀`, `m₀ = ⌈12 / β₀⌉`.

1. **Step 1.** A tree on the union of `m₀` internally disjoint present paths, each
   contributing one edge of weight `> N^{β₀}`, has weight `> N²`, contradicting
   the extended tree bound.
2. **Steps 3–4, counting.** With `b = N^{-1/2 + 3 γ₀}` and length at most `300`,
   the expected number of hit-lists is `O(N^{-1/7})` for large `N`. An `m`-tuple of
   internally disjoint paths, summed over `≤ N^{C₄}` deterministic endpoint pairs,
   has total expectation `≤ N^{-2}` once `m > 8 (C₄ + 2)`.
-/

open scoped BigOperators

namespace CoulombR3
namespace Section2

/-! ### Parameters of Proposition `p:fan` -/

/-- `γ₀ = 10⁻⁷`. -/
noncomputable def gamma0 : ℝ := 10 ^ (-(7 : ℤ))

/-- `β₀ = γ₀ / 2`. -/
noncomputable def beta0 : ℝ := gamma0 / 2

/-- `α₀ = 10⁻⁵ β₀`. -/
noncomputable def alpha0 : ℝ := beta0 / 10 ^ (5 : ℕ)

/-- `m₀ = ⌈12 / β₀⌉ = 240000000`. -/
def m0 : ℕ := 240000000

lemma gamma0_pos : 0 < gamma0 := by
  unfold gamma0
  positivity

lemma beta0_pos : 0 < beta0 := by
  unfold beta0
  exact div_pos gamma0_pos (by norm_num)

lemma alpha0_pos : 0 < alpha0 := by
  unfold alpha0
  exact div_pos beta0_pos (by norm_num)

lemma m0_eq_ceil : m0 = Nat.ceil (12 / beta0) := by
  have hβ : beta0 = 1 / 20000000 := by
    unfold beta0 gamma0
    norm_num
  rw [hβ]
  norm_num [m0]

/-- The gap used in Step 1: `(β₀ / 2 - 301 α₀) m₀ > 2`. -/
theorem fan_exponent_gt_two : 2 < (beta0 / 2 - 301 * alpha0) * (m0 : ℝ) := by
  have hβ : beta0 = 1 / 20000000 := by
    unfold beta0 gamma0
    norm_num
  have hα : alpha0 = beta0 / 100000 := by
    unfold alpha0
    norm_num
  rw [hα, hβ]
  norm_num [m0]

lemma one_le_m0 : 1 ≤ m0 := by
  rw [m0]
  norm_num

/-- Vertex bound for `m` paths of length at most `300` with shared endpoints:
`2 + 299 m ≤ 301 m`. -/
theorem fan_vertex_card_le (m : ℕ) (hm : 1 ≤ m) : 2 + 299 * m ≤ 301 * m := by
  omega

/-! ### Weighted product on the tree -/

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self _ _)
    have hle : f a ≤ g a := h a (Finset.mem_insert_self _ _)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, f i ≤ g i := fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hle (ih hfs hgs) (Finset.prod_nonneg hfs) (le_trans hfa hle)

private lemma prod_const_rpow {ι : Type*} (s : Finset ι) {N c : ℝ} (hN : 0 < N) :
    ∏ _ ∈ s, N ^ c = N ^ (c * (s.card : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hcard : (insert a t).card = t.card + 1 := Finset.card_insert_of_notMem ha
    have hmul : N ^ c * N ^ (c * (t.card : ℝ)) = N ^ (c + c * (t.card : ℝ)) :=
      (Real.rpow_add hN c (c * (t.card : ℝ))).symm
    rw [Finset.prod_insert ha, ih, hcard, Nat.cast_add, Nat.cast_one, hmul]
    exact congrArg (fun e => N ^ e) (by ring)

/-- Lower bound for the weight of a tree that contains `m` strong edges and whose
remaining edges are only present (`w ≥ N^{-α}`). -/
theorem tree_weight_lower {ι : Type*} [DecidableEq ι] (N β α : ℝ) (D S : Finset ι) (w : ι → ℝ)
    (hN : 0 < N) (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hS : S ⊆ D)
    (hstrong : ∀ e ∈ S, N ^ β ≤ w e)
    (hpresent : ∀ e ∈ D \ S, N ^ (-α) ≤ w e) :
    N ^ (β * (S.card : ℝ) + (-α) * ((D \ S).card : ℝ)) ≤ ∏ e ∈ D, w e := by
  classical
  have hsplit : ∏ e ∈ D, w e = (∏ e ∈ D \ S, w e) * ∏ e ∈ S, w e :=
    (Finset.prod_sdiff (f := w) hS).symm
  rw [hsplit]
  have hSprod : N ^ (β * (S.card : ℝ)) ≤ ∏ e ∈ S, w e := by
    have hconst : ∏ e ∈ S, N ^ β ≤ ∏ e ∈ S, w e :=
      real_prod_le_prod S (fun _ => N ^ β) w (fun e _ => Real.rpow_nonneg hN.le _) hstrong
    exact (prod_const_rpow S hN).symm.trans_le hconst
  have hDprod : N ^ ((-α) * ((D \ S).card : ℝ)) ≤ ∏ e ∈ D \ S, w e := by
    have hconst : ∏ e ∈ D \ S, N ^ (-α) ≤ ∏ e ∈ D \ S, w e :=
      real_prod_le_prod (D \ S) (fun _ => N ^ (-α)) w
        (fun e _ => Real.rpow_nonneg hN.le _) hpresent
    exact (prod_const_rpow (D \ S) hN).symm.trans_le hconst
  have hNposS : 0 ≤ N ^ (β * (S.card : ℝ)) := Real.rpow_nonneg hN.le _
  have hadd : N ^ (β * (S.card : ℝ) + (-α) * ((D \ S).card : ℝ)) =
      N ^ (β * (S.card : ℝ)) * N ^ ((-α) * ((D \ S).card : ℝ)) :=
    Real.rpow_add hN _ _
  have hmul := mul_le_mul hSprod hDprod (Real.rpow_nonneg hN.le _) (le_trans hNposS hSprod)
  have hcomm : (∏ e ∈ S, w e) * ∏ e ∈ D \ S, w e = (∏ e ∈ D \ S, w e) * ∏ e ∈ S, w e :=
    mul_comm _ _
  exact hadd.trans_le (hmul.trans (le_of_eq hcomm))

/-- Step 1 of `p:fan`: the tree built from `m₀` exceptional paths contradicts
`∏_{e ∈ D} w_e ≤ N²`. -/
theorem fan_exceptional_tree_weight_false
    {ι : Type*} [DecidableEq ι] (N : ℝ) (hN : 1 < N)
    (D S : Finset ι) (w : ι → ℝ)
    (hS : S ⊆ D) (hSc : S.card = m0) (hDc : D.card ≤ 301 * m0)
    (hstrong : ∀ e ∈ S, N ^ beta0 ≤ w e)
    (hpresent : ∀ e ∈ D, N ^ (-alpha0) ≤ w e)
    (hprod : ∏ e ∈ D, w e ≤ N ^ (2 : ℝ)) : False := by
  have hN0 : 0 < N := lt_trans zero_lt_one hN
  have hpresent' : ∀ e ∈ D \ S, N ^ (-alpha0) ≤ w e :=
    fun e he => hpresent e (Finset.mem_sdiff.mp he).1
  have hlow := tree_weight_lower N beta0 alpha0 D S w hN0 beta0_pos.le alpha0_pos.le
    hS hstrong hpresent'
  have hcard : ((D \ S).card : ℝ) ≤ (300 * m0 : ℝ) := by
    have hsub : (D \ S).card = D.card - S.card := Finset.card_sdiff_of_subset hS
    have hnum : 301 * m0 - m0 = 300 * m0 := by omega
    have hle : D.card - m0 ≤ 300 * m0 := by
      rw [← hnum]
      exact Nat.sub_le_sub_right hDc m0
    rw [hsub, hSc]
    exact_mod_cast hle
  have hExp : (2 : ℝ) < beta0 * (m0 : ℝ) + (-alpha0) * ((D \ S).card : ℝ) := by
    have hweak : 2 < beta0 * (m0 : ℝ) - alpha0 * (300 * m0 : ℝ) := by
      have hcoe : (beta0 / 2 - 301 * alpha0) * (m0 : ℝ) ≤
          beta0 * (m0 : ℝ) - alpha0 * (300 * m0 : ℝ) := by
        nlinarith [beta0_pos.le, alpha0_pos.le,
          show (0 : ℝ) ≤ m0 by exact_mod_cast Nat.zero_le m0]
      exact lt_of_lt_of_le fan_exponent_gt_two hcoe
    have hrest : beta0 * (m0 : ℝ) - alpha0 * (300 * m0 : ℝ) ≤
        beta0 * (m0 : ℝ) + (-alpha0) * ((D \ S).card : ℝ) := by
      have hneg : -alpha0 ≤ 0 := neg_nonpos.mpr alpha0_pos.le
      have hmul : (-alpha0) * (300 * m0 : ℝ) ≤ (-alpha0) * ((D \ S).card : ℝ) :=
        mul_le_mul_of_nonpos_left hcard hneg
      linarith
    exact lt_of_le_of_lt' hrest hweak
  have hgt : N ^ (2 : ℝ) < N ^ (beta0 * (S.card : ℝ) + (-alpha0) * ((D \ S).card : ℝ)) := by
    rw [hSc]
    exact Real.rpow_lt_rpow_of_exponent_lt hN hExp
  exact not_lt.mpr hprod (lt_of_lt_of_le hgt hlow)

/-! ### Extending an acyclic subgraph to a spanning tree -/

/-- Every acyclic subgraph of a connected graph on a finite vertex type extends to a
spanning tree, whose number of edges is one less than the number of vertices. -/
theorem extend_acyclic_to_spanning_tree
    {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hHle : H ≤ G) (hHacy : H.IsAcyclic) :
    ∃ T : SimpleGraph V, H ≤ T ∧ T ≤ G ∧ T.IsTree ∧
      T.edgeSet.ncard + 1 = Nat.card V := by
  classical
  obtain ⟨T, hHT, hTG, hT⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hHle hHacy
  exact ⟨T, hHT, hTG, hT, hT.ncard_edgeSet_add_one⟩

/-! ### Hit-list expectation and the disjoint-path bootstrap -/

/-- `b = N^{-1/2 + 3 γ₀}`, so `N b² = N^{6 γ₀}`. -/
noncomputable def fanScale (N : ℝ) : ℝ := N ^ (-(1 / 2 : ℝ) + 3 * gamma0)

lemma fanScale_sq_mul (N : ℝ) (hN : 0 < N) :
    N * fanScale N ^ 2 = N ^ (6 * gamma0) := by
  unfold fanScale
  calc
    N * (N ^ (-(1 / 2 : ℝ) + 3 * gamma0)) ^ 2
        = N ^ (1 : ℝ) * (N ^ (-(1 / 2 : ℝ) + 3 * gamma0)) ^ (2 : ℝ) := by
          congr 1
          · exact (Real.rpow_one N).symm
          · exact (Real.rpow_natCast _ 2).symm
    _ = N ^ (1 : ℝ) * N ^ ((-(1 / 2 : ℝ) + 3 * gamma0) * 2) := by
          rw [← Real.rpow_mul hN.le]
    _ = N ^ ((1 : ℝ) + (-(1 / 2 : ℝ) + 3 * gamma0) * 2) := by
          rw [← Real.rpow_add hN]
    _ = N ^ (6 * gamma0) := by ring_nf

/-- If `μ < ν`, then `C N^μ ≤ N^ν` for all sufficiently large `N ≥ 1`. -/
theorem eventually_const_mul_rpow_le {μ ν C : ℝ} (hμν : μ < ν) (_hC : 0 ≤ C) :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N → C * N ^ μ ≤ N ^ ν := by
  have hδ : 0 < ν - μ := sub_pos.mpr hμν
  have hEv := (tendsto_rpow_atTop hδ).eventually_ge_atTop (C + 1)
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨N1, hN1⟩ := hEv
  refine ⟨max 1 N1, le_max_left _ _, ?_⟩
  intro N hN
  have hN1le : N1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hN)
  have hpow : C + 1 ≤ N ^ (ν - μ) := by simpa using hN1 N hN1le
  calc
    C * N ^ μ ≤ (C + 1) * N ^ μ := by gcongr; linarith
    _ ≤ N ^ (ν - μ) * N ^ μ := by gcongr
    _ = N ^ ν := by rw [← Real.rpow_add hN0]; ring_nf

/-- Room in the exponents of Step 3. The first summand is the untested hit
(`√b`); the second absorbs `(log N)^d ≤ N^{1/50}` into the tested hit. -/
theorem fan_count_exponent_gap :
    6 * gamma0 * 299 + (-(1 / 4 : ℝ) + (3 / 2) * gamma0) < -(1 / 7 : ℝ) ∧
      6 * gamma0 * 299 + (-(1 / 6 : ℝ) + 3 * gamma0) + (1 / 50 : ℝ) < -(1 / 7 : ℝ) := by
  have hγ : gamma0 = 10 ^ (-(7 : ℤ)) := rfl
  rw [hγ]
  norm_num

/-- For large `N`, one length `d ≤ 300` contributes at most `N^{-1/7}` hit-lists,
up to the constant from Lemma `l:path` and the `O_d(L^d)` choice of scales. -/
theorem exists_fan_count_threshold (C : ℝ) (hC : 0 ≤ C) (d : ℕ) (hd : 1 ≤ d) (hd300 : d ≤ 300) :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N →
      C * (N * fanScale N ^ 2) ^ (d - 1) *
        (Real.sqrt (fanScale N) + (Real.log N) ^ d * fanScale N * N ^ (1 / 3 : ℝ))
        ≤ N ^ (-(1 / 7 : ℝ)) := by
  have hgap := fan_count_exponent_gap
  let ε : ℝ := 1 / 15000
  have hε : 0 < ε := by norm_num
  let μ1 : ℝ := 6 * gamma0 * 299 + (-(1 / 4 : ℝ) + (3 / 2) * gamma0)
  let μ2 : ℝ := 6 * gamma0 * 299 + (-(1 / 6 : ℝ) + 3 * gamma0) + (1 / 50 : ℝ)
  have hμ1 : μ1 < -(1 / 7 : ℝ) := by simpa [μ1] using hgap.1
  have hμ2 : μ2 < -(1 / 7 : ℝ) := by simpa [μ2] using hgap.2
  have h2C : 0 ≤ 2 * C := by linarith
  obtain ⟨A1, hA1, hEv1⟩ := eventually_const_mul_rpow_le (C := 2 * C) hμ1 h2C
  obtain ⟨A2, hA2, hEv2⟩ :=
    eventually_const_mul_rpow_le (C := 2 * C * (1 / ε) ^ 300) (μ := μ2) (ν := -(1 / 7 : ℝ))
      hμ2 (by positivity)
  refine ⟨max 3 (max A1 A2), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro N hN
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN3
  have hA1le : A1 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hA2le : A2 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    exact le_trans Real.exp_one_lt_three.le hN3
  have hlog : Real.log N ≤ N ^ ε / ε := Real.log_le_rpow_div hNpos.le hε
  have hlog_pow : (Real.log N) ^ d ≤ N ^ (1 / 50 : ℝ) / ε ^ 300 := by
    have hbase : 1 ≤ N ^ ε / ε := le_trans hlog1 hlog
    have hpow : (Real.log N) ^ d ≤ (N ^ ε / ε) ^ d :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog d
    have hmon : (N ^ ε / ε) ^ d ≤ (N ^ ε / ε) ^ 300 :=
      pow_le_pow_right₀ hbase hd300
    have hexp : (N ^ ε) ^ 300 = N ^ (1 / 50 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      congr 1
      norm_num [ε]
    calc
      (Real.log N) ^ d ≤ (N ^ ε / ε) ^ 300 := hpow.trans hmon
      _ = (N ^ ε) ^ 300 / ε ^ 300 := by rw [div_pow]
      _ = N ^ (1 / 50 : ℝ) / ε ^ 300 := by rw [hexp]
  have hsq : (N * fanScale N ^ 2) ^ (d - 1) ≤ N ^ (6 * gamma0 * (299 : ℝ)) := by
    rw [fanScale_sq_mul N hNpos]
    have hd1 : (d - 1 : ℕ) ≤ 299 := by omega
    have hpow : (N ^ (6 * gamma0)) ^ (d - 1) = N ^ (6 * gamma0 * ((d - 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    have hexp : 6 * gamma0 * ((d - 1 : ℕ) : ℝ) ≤ 6 * gamma0 * 299 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hd1) (mul_nonneg (by norm_num) gamma0_pos.le)
    rw [hpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
  have hsqrt : Real.sqrt (fanScale N) = N ^ (-(1 / 4 : ℝ) + (3 / 2) * gamma0) := by
    unfold fanScale
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
    congr 1
    ring
  have hb : fanScale N * N ^ (1 / 3 : ℝ) = N ^ (-(1 / 6 : ℝ) + 3 * gamma0) := by
    unfold fanScale
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have hfirst_pow : (N * fanScale N ^ 2) ^ (d - 1) * Real.sqrt (fanScale N) ≤ N ^ μ1 := by
    rw [hsqrt]
    calc
      (N * fanScale N ^ 2) ^ (d - 1) * N ^ (-(1 / 4 : ℝ) + (3 / 2) * gamma0)
          ≤ N ^ (6 * gamma0 * 299) * N ^ (-(1 / 4 : ℝ) + (3 / 2) * gamma0) :=
            mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hNpos.le _)
      _ = N ^ μ1 := by rw [← Real.rpow_add hNpos]
  have hsecond_pow : (N * fanScale N ^ 2) ^ (d - 1) *
      ((Real.log N) ^ d * fanScale N * N ^ (1 / 3 : ℝ)) ≤
      (1 / ε) ^ 300 * N ^ μ2 := by
    have hregroup : (Real.log N) ^ d * fanScale N * N ^ (1 / 3 : ℝ) =
        (Real.log N) ^ d * (fanScale N * N ^ (1 / 3 : ℝ)) := by ring
    rw [hregroup, hb]
    have hlog_nonneg : 0 ≤ (Real.log N) ^ d := pow_nonneg (Real.log_nonneg (by linarith)) _
    have hstep1 : (N * fanScale N ^ 2) ^ (d - 1) *
        ((Real.log N) ^ d * N ^ (-(1 / 6 : ℝ) + 3 * gamma0)) ≤
        N ^ (6 * gamma0 * 299) * ((Real.log N) ^ d * N ^ (-(1 / 6 : ℝ) + 3 * gamma0)) :=
      mul_le_mul_of_nonneg_right hsq (mul_nonneg hlog_nonneg (Real.rpow_nonneg hNpos.le _))
    have hstep2 : (Real.log N) ^ d * N ^ (-(1 / 6 : ℝ) + 3 * gamma0) ≤
        (N ^ (1 / 50 : ℝ) / ε ^ 300) * N ^ (-(1 / 6 : ℝ) + 3 * gamma0) :=
      mul_le_mul_of_nonneg_right hlog_pow (Real.rpow_nonneg hNpos.le _)
    have hstep3 : N ^ (6 * gamma0 * 299) * ((Real.log N) ^ d * N ^ (-(1 / 6 : ℝ) + 3 * gamma0)) ≤
        N ^ (6 * gamma0 * 299) *
          ((N ^ (1 / 50 : ℝ) / ε ^ 300) * N ^ (-(1 / 6 : ℝ) + 3 * gamma0)) :=
      mul_le_mul_of_nonneg_left hstep2 (Real.rpow_nonneg hNpos.le _)
    have hcombine : N ^ (6 * gamma0 * 299) *
        ((N ^ (1 / 50 : ℝ) / ε ^ 300) * N ^ (-(1 / 6 : ℝ) + 3 * gamma0)) =
        (1 / ε ^ 300) * N ^ (6 * gamma0 * 299 + 1 / 50 + (-(1 / 6 : ℝ) + 3 * gamma0)) := by
      have hthree : N ^ (6 * gamma0 * 299) * N ^ (1 / 50 : ℝ) * N ^ (-(1 / 6 : ℝ) + 3 * gamma0) =
          N ^ (6 * gamma0 * 299 + 1 / 50 + (-(1 / 6 : ℝ) + 3 * gamma0)) := by
        rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      have hε0 : (ε ^ 300) ≠ 0 := pow_ne_zero 300 hε.ne'
      calc
        N ^ (6 * gamma0 * 299) *
            ((N ^ (1 / 50 : ℝ) / ε ^ 300) * N ^ (-(1 / 6 : ℝ) + 3 * gamma0))
            = (N ^ (6 * gamma0 * 299) * N ^ (1 / 50 : ℝ) *
                N ^ (-(1 / 6 : ℝ) + 3 * gamma0)) / ε ^ 300 := by
              field_simp [hε0]
        _ = (ε ^ 300)⁻¹ * (N ^ (6 * gamma0 * 299) * N ^ (1 / 50 : ℝ) *
              N ^ (-(1 / 6 : ℝ) + 3 * gamma0)) := by
              rw [div_eq_mul_inv, mul_comm]
        _ = (1 / ε ^ 300) * N ^ (6 * gamma0 * 299 + 1 / 50 + (-(1 / 6 : ℝ) + 3 * gamma0)) := by
              rw [hthree, ← one_div]
    have hμ : 6 * gamma0 * 299 + 1 / 50 + (-(1 / 6 : ℝ) + 3 * gamma0) = μ2 := by
      simp only [μ2]
      ring
    have hinv : (1 / ε) ^ 300 = 1 / ε ^ 300 := by rw [div_pow, one_pow]
    calc
      (N * fanScale N ^ 2) ^ (d - 1) *
          ((Real.log N) ^ d * N ^ (-(1 / 6 : ℝ) + 3 * gamma0))
          ≤ (1 / ε ^ 300) * N ^ (6 * gamma0 * 299 + 1 / 50 + (-(1 / 6 : ℝ) + 3 * gamma0)) :=
            (hstep1.trans hstep3).trans_eq hcombine
      _ = (1 / ε) ^ 300 * N ^ μ2 := by rw [← hinv, hμ]
  have h1 : C * (N * fanScale N ^ 2) ^ (d - 1) * Real.sqrt (fanScale N) ≤
      (1 / 2) * N ^ (-(1 / 7 : ℝ)) := by
    have hle : (2 * C) * N ^ μ1 ≤ N ^ (-(1 / 7 : ℝ)) := hEv1 N hA1le
    have hassoc : C * (N * fanScale N ^ 2) ^ (d - 1) * Real.sqrt (fanScale N) =
        C * ((N * fanScale N ^ 2) ^ (d - 1) * Real.sqrt (fanScale N)) := by ring
    rw [hassoc]
    calc
      C * ((N * fanScale N ^ 2) ^ (d - 1) * Real.sqrt (fanScale N))
          ≤ C * N ^ μ1 := mul_le_mul_of_nonneg_left hfirst_pow hC
      _ = (1 / 2) * ((2 * C) * N ^ μ1) := by ring
      _ ≤ (1 / 2) * N ^ (-(1 / 7 : ℝ)) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
  have h2 : C * (N * fanScale N ^ 2) ^ (d - 1) *
      ((Real.log N) ^ d * fanScale N * N ^ (1 / 3 : ℝ)) ≤
      (1 / 2) * N ^ (-(1 / 7 : ℝ)) := by
    have hle : (2 * C * (1 / ε) ^ 300) * N ^ μ2 ≤ N ^ (-(1 / 7 : ℝ)) := hEv2 N hA2le
    have hassoc : C * (N * fanScale N ^ 2) ^ (d - 1) *
        ((Real.log N) ^ d * fanScale N * N ^ (1 / 3 : ℝ)) =
        C * ((N * fanScale N ^ 2) ^ (d - 1) *
          ((Real.log N) ^ d * fanScale N * N ^ (1 / 3 : ℝ))) := by ring
    rw [hassoc]
    calc
      C * ((N * fanScale N ^ 2) ^ (d - 1) *
          ((Real.log N) ^ d * fanScale N * N ^ (1 / 3 : ℝ)))
          ≤ C * ((1 / ε) ^ 300 * N ^ μ2) := mul_le_mul_of_nonneg_left hsecond_pow hC
      _ = (1 / 2) * ((2 * C * (1 / ε) ^ 300) * N ^ μ2) := by ring
      _ ≤ (1 / 2) * N ^ (-(1 / 7 : ℝ)) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
  have hsplit : C * (N * fanScale N ^ 2) ^ (d - 1) *
      (Real.sqrt (fanScale N) + (Real.log N) ^ d * fanScale N * N ^ (1 / 3 : ℝ)) =
      C * (N * fanScale N ^ 2) ^ (d - 1) * Real.sqrt (fanScale N) +
        C * (N * fanScale N ^ 2) ^ (d - 1) *
          ((Real.log N) ^ d * fanScale N * N ^ (1 / 3 : ℝ)) := by ring
  rw [hsplit]
  linarith [h1, h2]

/-- Step 4: `N^{C₄}` endpoint pairs, each with an `m`-tuple expectation `≤ N^{-m/8}`,
sum to at most `N^{-2}` once `m ≥ 8 (C₄ + 2) + 1`. -/
theorem fan_tuple_union_bound (C4 m : ℕ) (hm : 8 * (C4 + 2) + 1 ≤ m)
    (N : ℝ) (hN : 1 ≤ N) :
    N ^ (C4 : ℝ) * (N ^ (-(1 / 8 : ℝ))) ^ m ≤ N ^ (-(2 : ℝ)) := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
  refine Real.rpow_le_rpow_of_exponent_le hN ?_
  have hmR : (8 * (C4 + 2) + 1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith
