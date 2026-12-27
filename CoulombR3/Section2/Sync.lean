import Mathlib
import CoulombR3.Section2.Terminal
import CoulombR3.Section2.Dominant

/-!
# Section 2.10: Times on cycles (`s:sync`)

This file formalizes Section 2.10 of
*The mean-field limit for the three-dimensional Coulomb system with independent initial data*:
- Quantile intervals `I_e[p, r]`, interquartile interval `I_e^0`, cycle span `Δ(C)`, and
  minimum cycle weight `m(C)` (`eq:span`),
- Lemma `l:span` (`lemma_2_10_span`): selecting two distinct edges `e, f ∈ C` whose designated
  quantile intervals are separated by at least `Δ(C) / 2` (hence `≥ Δ(C) / 3`), together with
  the central-span bounds (`eq:centralspan`) for isolated and recent-collision edges,
- Lemma `l:lags` (`lemma_2_10_lags`): recovering the cycle-capping factor `b(D)` from the
  `min(R, n - 1)` shortest successive time gaps (`eq:lagcap`) via `negLogCap_eq_integral`.
-/

open scoped BigOperators Classical
open Set SimpleGraph

namespace CoulombR3
namespace Section2

variable {V : Type*} [Fintype V]
variable {G : SimpleGraph V}

/-! ### Part 1: Quantile intervals, cycle span `Δ(C)`, and Lemma `l:span` -/

/-- Quantile interval `I_e[p, r] = [q_e(p), q_e(r)]` for a quantile function `q : Sym2 V → ℝ → ℝ`. -/
def quantileInterval (q : Sym2 V → ℝ → ℝ) (e : Sym2 V) (p r : ℝ) : Set ℝ :=
  Set.Icc (q e p) (q e r)

/-- Interquartile interval `I_e^0 = I_e[1/4, 3/4]`. -/
noncomputable def interquartileInterval (q : Sym2 V → ℝ → ℝ) (e : Sym2 V) : Set ℝ :=
  quantileInterval q e (1 / 4) (3 / 4)

/-- Left endpoint `t_min = min_{e ∈ C} q_e(1/4)` of `⋃_{e ∈ C} I_e^0`. -/
noncomputable def cycleLeft (q : Sym2 V → ℝ → ℝ) (C : Finset (Sym2 V)) (hC : C.Nonempty) : ℝ :=
  C.inf' hC (fun e => q e (1 / 4))

/-- Right endpoint `t_max = max_{e ∈ C} q_e(3/4)` of `⋃_{e ∈ C} I_e^0`. -/
noncomputable def cycleRight (q : Sym2 V → ℝ → ℝ) (C : Finset (Sym2 V)) (hC : C.Nonempty) : ℝ :=
  C.sup' hC (fun e => q e (3 / 4))

/-- Cycle quantile span `Δ(C) = t_max - t_min` of equation `(eq:span)`. -/
noncomputable def cycleSpan (q : Sym2 V → ℝ → ℝ) (C : Finset (Sym2 V)) (hC : C.Nonempty) : ℝ :=
  cycleRight q C hC - cycleLeft q C hC

/-- Minimum edge weight `m(C) = min_{e ∈ C} w_e` on a cycle `C`. -/
noncomputable def cycleMinWeight (w : Sym2 V → ℝ) (C : Finset (Sym2 V)) (hC : C.Nonempty) : ℝ :=
  C.inf' hC w

omit [Fintype V] in
lemma cycleSpan_nonneg (q : Sym2 V → ℝ → ℝ)
    (hq : ∀ e, Monotone (q e)) (C : Finset (Sym2 V)) (hC : C.Nonempty) :
    0 ≤ cycleSpan q C hC := by
  have ⟨e0, he0⟩ := hC
  unfold cycleSpan cycleLeft cycleRight
  have h1 : C.inf' hC (fun e => q e (1 / 4)) ≤ q e0 (1 / 4) :=
    Finset.inf'_le (fun e => q e (1 / 4)) he0
  have h2 : q e0 (1 / 4) ≤ q e0 (3 / 4) := hq e0 (by norm_num)
  have h3 : q e0 (3 / 4) ≤ C.sup' hC (fun e => q e (3 / 4)) :=
    Finset.le_sup' (fun e => q e (3 / 4)) he0
  linarith

/-- Step 1 of Lemma `l:span`: on any edge set `C` of cardinality at least 3 (in particular, any
simple cycle), there exist two distinct edges `e, f ∈ C` such that either:
- every `t_e ∈ I_e[1/10, 1/5]` and `t_f ∈ I_f[1/2, 3/5]` satisfy `t_f - t_e ≥ Δ(C) / 2 ≥ Δ(C) / 3`, or
- every `t_e ∈ I_e[4/5, 9/10]` and `t_f ∈ I_f[2/5, 1/2]` satisfy `t_e - t_f ≥ Δ(C) / 2 ≥ Δ(C) / 3`. -/
theorem lemma_2_10_span_edges (q : Sym2 V → ℝ → ℝ) (hq : ∀ e, Monotone (q e))
    (C : Finset (Sym2 V)) (hC3 : 3 ≤ C.card) :
    let hC : C.Nonempty := Finset.card_pos.mp (by omega)
    ∃ e ∈ C, ∃ f ∈ C, e ≠ f ∧
      ((∀ te ∈ quantileInterval q e (1 / 10) (1 / 5),
        ∀ tf ∈ quantileInterval q f (1 / 2) (3 / 5),
          cycleSpan q C hC / 3 ≤ tf - te) ∨
       (∀ te ∈ quantileInterval q e (4 / 5) (9 / 10),
        ∀ tf ∈ quantileInterval q f (2 / 5) (1 / 2),
          cycleSpan q C hC / 3 ≤ te - tf)) := by
  intro hC
  have hspan0 : 0 ≤ cycleSpan q C hC := cycleSpan_nonneg q hq C hC
  obtain ⟨e_min, he_min, hmin_eq⟩ := Finset.exists_mem_eq_inf' hC (fun e => q e (1 / 4))
  obtain ⟨e_max, he_max, hmax_eq⟩ := Finset.exists_mem_eq_sup' hC (fun e => q e (3 / 4))
  -- Since `|C| ≥ 3`, there is `f ∈ C` distinct from both `e_min` and `e_max`
  have hf_ex : ∃ f ∈ C, f ≠ e_min ∧ f ≠ e_max := by
    have hcard : 1 ≤ ((C.erase e_min).erase e_max).card := by
      have h1 : C.card - 1 ≤ (C.erase e_min).card := by
        rw [Finset.card_erase_of_mem he_min]
      have h2 : (C.erase e_min).card - 1 ≤ ((C.erase e_min).erase e_max).card :=
        Finset.pred_card_le_card_erase
      omega
    obtain ⟨f, hf⟩ := Finset.card_pos.mp (by omega : 0 < ((C.erase e_min).erase e_max).card)
    rw [Finset.mem_erase, Finset.mem_erase] at hf
    exact ⟨f, hf.2.2, hf.2.1, hf.1⟩
  obtain ⟨f, hfC, hf_ne_min, hf_ne_max⟩ := hf_ex
  have hmf_lo : cycleLeft q C hC ≤ q f (1 / 2) :=
    (Finset.inf'_le (fun e => q e (1 / 4)) hfC).trans (hq f (by norm_num))
  have hmf_hi : q f (1 / 2) ≤ cycleRight q C hC :=
    (hq f (by norm_num)).trans (Finset.le_sup' (fun e => q e (3 / 4)) hfC)
  by_cases hhalf : cycleSpan q C hC / 2 ≤ q f (1 / 2) - cycleLeft q C hC
  · refine ⟨e_min, he_min, f, hfC, hf_ne_min.symm, Or.inl ?_⟩
    intro te hte tf htf
    have hte_le : te ≤ cycleLeft q C hC := by
      calc
        te ≤ q e_min (1 / 5) := hte.2
        _ ≤ q e_min (1 / 4) := hq e_min (by norm_num)
        _ = cycleLeft q C hC := hmin_eq.symm
    have htf_ge : q f (1 / 2) ≤ tf := htf.1
    linarith
  · have hhalf' : cycleSpan q C hC / 2 ≤ cycleRight q C hC - q f (1 / 2) := by
      unfold cycleSpan at hhalf ⊢; linarith
    refine ⟨e_max, he_max, f, hfC, hf_ne_max.symm, Or.inr ?_⟩
    intro te hte tf htf
    have hte_ge : cycleRight q C hC ≤ te := by
      calc
        cycleRight q C hC = q e_max (3 / 4) := hmax_eq
        _ ≤ q e_max (4 / 5) := hq e_max (by norm_num)
        _ ≤ te := hte.1
    have htf_le : tf ≤ q f (1 / 2) := htf.2
    linarith

/-- Step 2 of Lemma `l:span` (part A): if a normalized CDF `F` puts mass `< 1/10` strictly
below `a` and mass `< 1/10` strictly above `b`, then any `[1/10, 9/10]`-quantile interval lies in
`[a, b]`. -/
lemma quantile_Icc_subset_of_tail_lt {F : ℝ → ℝ} (hF : Monotone F) {a b qlo qhi : ℝ}
    (hlo_tail : F a < 1 / 10) (hhi_tail : 9 / 10 < F b)
    (hqlo : 1 / 10 ≤ F qlo) (hqhi : F qhi ≤ 9 / 10) :
    Set.Icc qlo qhi ⊆ Set.Icc a b := by
  intro t ht
  have ha : a ≤ qlo := le_of_lt (by
    by_contra h
    have := hF (not_lt.mp h)
    linarith)
  have hb : qhi ≤ b := le_of_lt (by
    by_contra h
    have := hF (not_lt.mp h)
    linarith)
  exact ⟨ha.trans ht.1, ht.2.trans hb⟩

/-- Step 2 of Lemma `l:span` (part B): if a probability measure with density bounded by `K / h`
assigns mass at least `1/2` to `[q₁, q₂]`, then `h / (2 K) ≤ q₂ - q₁` (giving `h_e ⪯ diam I_e^0`). -/
lemma width_ge_of_density_bound {K h q₁ q₂ : ℝ} (hK : 0 < K) (hh : 0 < h)
    (hmass : (1 / 2 : ℝ) ≤ (K / h) * (q₂ - q₁)) :
    h / (2 * K) ≤ q₂ - q₁ := by
  rw [div_le_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left hmass hh.le
  have h2 : h * (K / h * (q₂ - q₁)) = (q₂ - q₁) * K := by field_simp [hh.ne']
  linarith

/-! ### Part 2: Lemma `l:lags` (recovering `b(D)` from shortest time gaps) -/

/-- Helper: given a sorted nondecreasing list of `n ≥ 1` times `L : List ℝ` and threshold `δ > 0`,
define the list of `n - 1` successive gaps `L[j+1] - L[j]`. If a subset of indices `S` has
diameter `≤ δ`, then all indices in `S` lie in a single contiguous run between gaps `> δ`. -/
def successiveGaps : List ℝ → List ℝ
  | [] => []
  | [_] => []
  | a :: b :: rest => (b - a) :: successiveGaps (b :: rest)

lemma successiveGaps_length (L : List ℝ) :
    (successiveGaps L).length = L.length - 1 := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      simp only [successiveGaps, List.length_cons]
      have := ih
      simp only [List.length_cons] at this
      omega

/-- Helper: `∫ x in Ioi M, (if x ∈ Ioc a b then 1 else 0) / x ≤ log (b / a)` for `0 < a ≤ b`
and `0 < M`. -/
lemma integral_Ioc_inv_Ioi_le {M a b : ℝ} (_hM : 0 < M) (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in Set.Ioi M, (if a < x ∧ x ≤ b then (1 : ℝ) else 0) / x ≤ Real.log (b / a) := by
  have hle : ∀ x ∈ Set.Ioi M,
      (if a < x ∧ x ≤ b then (1 : ℝ) else 0) / x ≤ (Set.Ioc a b).indicator (fun x => x⁻¹) x := by
    intro x _
    by_cases h : a < x ∧ x ≤ b
    · simp only [Set.indicator, Set.mem_Ioc, h, and_self, ↓reduceIte, one_div, le_refl]
    · simp only [Set.indicator, Set.mem_Ioc, h, ↓reduceIte, zero_div, le_refl]
  have hint_rhs : MeasureTheory.IntegrableOn ((Set.Ioc a b).indicator (fun x : ℝ => x⁻¹)) (Set.Ioi M) := by
    refine (MeasureTheory.integrableOn_indicator_iff (s := Set.Ioc a b)
      (μ := MeasureTheory.volume) measurableSet_Ioc.nullMeasurableSet).mpr ?_
    have hcont : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc a b) :=
      continuousOn_inv₀.mono (fun x hx => (lt_of_lt_of_le ha hx.1).ne')
    exact (hcont.integrableOn_Icc).mono_set (Set.inter_subset_left.trans Set.Ioc_subset_Icc_self)
  have hint_lhs : MeasureTheory.IntegrableOn (fun x => (if a < x ∧ x ≤ b then (1 : ℝ) else 0) / x) (Set.Ioi M) := by
    have hEq : Set.EqOn (fun x => (if a < x ∧ x ≤ b then (1 : ℝ) else 0) / x)
        ((Set.Ioc a b).indicator (fun x => x⁻¹)) (Set.Ioi M) := by
      intro x _
      by_cases h : a < x ∧ x ≤ b
      · simp only [Set.indicator, Set.mem_Ioc, h, and_self, ↓reduceIte, one_div]
      · simp only [Set.indicator, Set.mem_Ioc, h, ↓reduceIte, zero_div]
    rw [MeasureTheory.integrableOn_congr_fun hEq measurableSet_Ioi]
    exact hint_rhs
  have h1 : ∫ x in Set.Ioi M, (if a < x ∧ x ≤ b then (1 : ℝ) else 0) / x ≤
      ∫ x in Set.Ioi M, (Set.Ioc a b).indicator (fun x : ℝ => x⁻¹) x :=
    MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hle
  have h2 : ∫ x in Set.Ioi M, (Set.Ioc a b).indicator (fun x : ℝ => x⁻¹) x ≤
      ∫ x in Set.Ioc a b, (x : ℝ)⁻¹ := by
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc]
    have hcont : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc a b) :=
      continuousOn_inv₀.mono (fun x hx => (lt_of_lt_of_le ha hx.1).ne')
    have hint_Ioc : MeasureTheory.IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioc a b) :=
      hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    exact MeasureTheory.setIntegral_mono_set hint_Ioc
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
        inv_nonneg.mpr (lt_trans ha hx.1).le)
      (Filter.Eventually.of_forall Set.inter_subset_right)
  have h3 : ∫ x in Set.Ioc a b, (x : ℝ)⁻¹ = Real.log (b / a) := by
    rw [← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (lt_of_lt_of_le ha hab)]
  linarith

/-- Step 3 of Lemma `l:lags` (core integration step, equation `(eq:lagcap)`):
Given a threshold `M > 0` (`M = N^ζ`), graph `D` with `w e > 0`, edge set `U ⊆ E(D)`,
parameters `h_e > 0`, `τ_e`, `s_e`, and shortest gaps `d_j ≥ 0` (`j ∈ J`), if for every `x > M`
the cycle rank `r_x(D)` satisfies the Step 3 bound
`r_x(D) ≤ #{e ∈ U : (4(h_e + |s_e - τ_e|))^{-1} < x ≤ (4 h_e)^{-1}} + #{j ∈ J : x < 1 / d_j}`
(with `x < 1 / 0` always true when `d_j = 0`), then
`∏_{j ∈ J} min 1 (M * d_j) ≤ capFactor M w D * ∏_{e ∈ U} (1 + |s_e - τ_e| / h_e)`. -/
theorem lemma_2_10_lags_integration {ι : Type*} [DecidableEq ι]
    {M : ℝ} (hM : 0 < M) (w : Sym2 V → ℝ) (D : G.Subgraph)
    (hw : ∀ e ∈ D.edgeSet, 0 ≤ w e)
    (U : Finset (Sym2 V)) (h_e τ_e s_e : Sym2 V → ℝ) (hh : ∀ e ∈ U, 0 < h_e e)
    (J : Finset ι) (d_gap : ι → ℝ) (hd0 : ∀ j ∈ J, 0 ≤ d_gap j)
    (hrx : ∀ x : ℝ, M < x →
      (cycleRankAbove w D x : ℝ) ≤
        (∑ e ∈ U, if (4 * (h_e e + |s_e e - τ_e e|))⁻¹ < x ∧ x ≤ (4 * h_e e)⁻¹ then (1 : ℝ) else 0) +
        (∑ j ∈ J, if x < (d_gap j)⁻¹ then (1 : ℝ) else 0)) :
    (∏ j ∈ J, min 1 (M * d_gap j)) ≤
      capFactor M w D * ∏ e ∈ U, (1 + |s_e e - τ_e e| / h_e e) := by
  -- If any `j ∈ J` has `d_gap j = 0`, the LHS is 0 and the RHS is ≥ 0!
  by_cases hzero : ∃ j ∈ J, d_gap j = 0
  · obtain ⟨j0, hj0, hdj0⟩ := hzero
    have hprod0 : ∏ j ∈ J, min 1 (M * d_gap j) = 0 := by
      apply Finset.prod_eq_zero hj0
      simp [hdj0]
    rw [hprod0]
    apply mul_nonneg (capFactor_pos M w D).le
    apply Finset.prod_nonneg
    intro e he
    have := hh e he
    positivity
  · push Not at hzero
    have hdpos : ∀ j ∈ J, 0 < d_gap j := fun j hj =>
      lt_of_le_of_ne (hd0 j hj) (Ne.symm (hzero j hj))
    -- Integrability of LHS `r_x(D) / x` on `Ioi M`
    have hInt_lhs : MeasureTheory.IntegrableOn (fun x => (cycleRankAbove w D x : ℝ) / x) (Set.Ioi M) := by
      let chD : Finset (Sym2 V) := (Set.toFinite (D.edgeSet \ (kruskalForest w D).edgeSet)).toFinset
      have hEq : Set.EqOn (fun x => (cycleRankAbove w D x : ℝ) / x)
          (fun x => ∑ e ∈ chD, (if x < w e then (1 : ℝ) else 0) / x) (Set.Ioi M) := by
        intro x _
        change (cycleRankAbove w D x : ℝ) / x = ∑ e ∈ chD, (if x < w e then (1 : ℝ) else 0) / x
        rw [← Finset.sum_div]
        congr 1
        rw [← kruskalForest_chords_above_ncard w D x]
        have hcard : ((subgraphAbove w D x).edgeSet \ (kruskalForest w D).edgeSet).ncard =
            (chD.filter fun e => x < w e).card := by
          rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
          congr 1; ext e
          simp only [chD, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_sdiff,
            mem_edgeSet_subgraphAbove_iff]
          tauto
        rw [hcard, Finset.sum_boole]
      rw [MeasureTheory.integrableOn_congr_fun hEq measurableSet_Ioi]
      exact integrableOn_finset_sum_Ioi chD _ M (fun e _ => integrableOn_indicator_inv_Ioi hM)
    -- Integrability of each `B_x` term and each `d_j` term on `Ioi M`
    have hInt_B : ∀ e ∈ U, MeasureTheory.IntegrableOn
        (fun x => (if (4 * (h_e e + |s_e e - τ_e e|))⁻¹ < x ∧ x ≤ (4 * h_e e)⁻¹ then (1 : ℝ) else 0) / x)
        (Set.Ioi M) := by
      intro e he
      set a := (4 * (h_e e + |s_e e - τ_e e|))⁻¹
      set b := (4 * h_e e)⁻¹
      have ha : 0 < a := inv_pos.mpr (by linarith [hh e he, abs_nonneg (s_e e - τ_e e)])
      have hEq : Set.EqOn
          (fun x => (if a < x ∧ x ≤ b then (1 : ℝ) else 0) / x)
          ((Set.Ioc a b).indicator (fun x => x⁻¹)) (Set.Ioi M) := by
        intro x _
        by_cases h : a < x ∧ x ≤ b
        · simp only [Set.indicator, Set.mem_Ioc, h, and_self, ↓reduceIte, one_div]
        · simp only [Set.indicator, Set.mem_Ioc, h, ↓reduceIte, zero_div]
      rw [MeasureTheory.integrableOn_congr_fun hEq measurableSet_Ioi]
      refine (MeasureTheory.integrableOn_indicator_iff (s := Set.Ioc a b)
        (μ := MeasureTheory.volume) measurableSet_Ioc.nullMeasurableSet).mpr ?_
      have hcont : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc a b) :=
        continuousOn_inv₀.mono (fun x hx => (lt_of_lt_of_le ha hx.1).ne')
      exact hcont.integrableOn_Icc.mono_set (Set.inter_subset_left.trans Set.Ioc_subset_Icc_self)
    have hInt_rhs1 : MeasureTheory.IntegrableOn
        (fun x => ∑ e ∈ U, (if (4 * (h_e e + |s_e e - τ_e e|))⁻¹ < x ∧ x ≤ (4 * h_e e)⁻¹ then (1 : ℝ) else 0) / x)
        (Set.Ioi M) := integrableOn_finset_sum_Ioi U _ M hInt_B
    have hInt_rhs2 : MeasureTheory.IntegrableOn
        (fun x => ∑ j ∈ J, (if x < (d_gap j)⁻¹ then (1 : ℝ) else 0) / x) (Set.Ioi M) :=
      integrableOn_finset_sum_Ioi J _ M (fun j _ => integrableOn_indicator_inv_Ioi hM)
    -- Integrate `hrx` against `dx / x` over `Ioi M`
    have hint_le : negLogCap M w D ≤
        (∑ e ∈ U, Real.log (1 + |s_e e - τ_e e| / h_e e)) +
        (∑ j ∈ J, max 0 (Real.log ((d_gap j)⁻¹ / M))) := by
      rw [negLogCap_eq_integral M hM w D hw]
      have hmono : ∫ x in Set.Ioi M, (cycleRankAbove w D x : ℝ) / x ≤
          ∫ x in Set.Ioi M,
            ((∑ e ∈ U, (if (4 * (h_e e + |s_e e - τ_e e|))⁻¹ < x ∧ x ≤ (4 * h_e e)⁻¹ then (1 : ℝ) else 0) / x) +
             (∑ j ∈ J, (if x < (d_gap j)⁻¹ then (1 : ℝ) else 0) / x)) := by
        apply MeasureTheory.setIntegral_mono_on hInt_lhs (hInt_rhs1.add hInt_rhs2) measurableSet_Ioi
        intro x hx
        have hxpos : 0 < x := lt_trans hM hx
        dsimp only [Pi.add_apply]
        rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
        exact div_le_div_of_nonneg_right (hrx x hx) hxpos.le
      rw [MeasureTheory.integral_add hInt_rhs1 hInt_rhs2,
        setIntegral_finset_sum_Ioi U _ M hInt_B,
        setIntegral_finset_sum_Ioi J _ M (fun j _ => integrableOn_indicator_inv_Ioi hM)] at hmono
      refine hmono.trans (add_le_add ?_ ?_)
      · apply Finset.sum_le_sum
        intro e he
        have hhe : 0 < h_e e := hh e he
        have ha : 0 < (4 * (h_e e + |s_e e - τ_e e|))⁻¹ :=
          inv_pos.mpr (by linarith [abs_nonneg (s_e e - τ_e e)])
        have hab : (4 * (h_e e + |s_e e - τ_e e|))⁻¹ ≤ (4 * h_e e)⁻¹ :=
          inv_anti₀ (by linarith) (by linarith [abs_nonneg (s_e e - τ_e e)])
        have hratio : (4 * h_e e)⁻¹ / (4 * (h_e e + |s_e e - τ_e e|))⁻¹ =
            1 + |s_e e - τ_e e| / h_e e := by
          field_simp [hhe.ne']
        rw [← hratio]
        exact integral_Ioc_inv_Ioi_le hM ha hab
      · apply Finset.sum_le_sum
        intro j hj
        exact le_of_eq (integral_indicator_inv_Ioi hM (inv_nonneg.mpr (hd0 j hj)))
    -- Exponentiate `-hint_le`: `exp(-∑_J max 0 log(1/(M d_j))) ≤ exp(-negLogCap) * exp(∑_U log(1 + |s-τ|/h))`
    have hexp_J : Real.exp (-(∑ j ∈ J, max 0 (Real.log ((d_gap j)⁻¹ / M)))) =
        ∏ j ∈ J, min 1 (M * d_gap j) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      apply Finset.prod_congr rfl
      intro j hj
      have hdj : 0 < d_gap j := hdpos j hj
      have hMd : 0 < M * d_gap j := mul_pos hM hdj
      have hinv : (d_gap j)⁻¹ / M = (M * d_gap j)⁻¹ := by field_simp [hM.ne', hdj.ne']
      rw [hinv, Real.log_inv]
      by_cases h1 : 1 ≤ M * d_gap j
      · have hlog : 0 ≤ Real.log (M * d_gap j) := Real.log_nonneg h1
        rw [max_eq_left (neg_nonpos.mpr hlog), neg_zero, Real.exp_zero, min_eq_left h1]
      · have hlt : M * d_gap j < 1 := not_le.mp h1
        have hlog : Real.log (M * d_gap j) < 0 := Real.log_neg hMd hlt
        rw [max_eq_right (neg_nonneg.mpr hlog.le), neg_neg, Real.exp_log hMd, min_eq_right hlt.le]
    have hexp_U : Real.exp (∑ e ∈ U, Real.log (1 + |s_e e - τ_e e| / h_e e)) =
        ∏ e ∈ U, (1 + |s_e e - τ_e e| / h_e e) := by
      rw [Real.exp_sum]
      apply Finset.prod_congr rfl
      intro e he
      have hpos : 0 < 1 + |s_e e - τ_e e| / h_e e := by
        have := hh e he; positivity
      exact Real.exp_log hpos
    rw [← hexp_J, ← hexp_U]
    unfold capFactor
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

/-! ### Part 3: Steps 1–3 of Lemma `l:lags` (component size, surviving cycle span, and run-cutting) -/

omit [Fintype V] in
/-- Step 1 of Lemma `l:lags`: if every edge of a finite edge set `ET` has weight `w e > N^ζ`,
and `∏_{e ∈ ET} w e ≤ N^{1 + δ_*}` with `N > 1`, `ζ > 0`, and `(k' - 1) * ζ ≥ 1 + δ_*`,
then `ET.card < k' - 1`. (Applied to any spanning tree of a component of `{w_e > N^ζ}`, this
shows every component has `< k'` vertices.) -/
theorem heavy_tree_edgeCount_lt {N ζ δstar : ℝ} {k' : ℕ}
    (hN : 1 < N) (hζ : 0 < ζ) (hδ : -1 < δstar) (hk : 1 + δstar ≤ ((k' - 1 : ℕ) : ℝ) * ζ)
    (w : Sym2 V → ℝ) (ET : Finset (Sym2 V))
    (hw_gt : ∀ e ∈ ET, N ^ ζ < w e)
    (hprod_le : ∏ e ∈ ET, w e ≤ N ^ (1 + δstar)) :
    ET.card < k' - 1 := by
  by_contra hge
  push Not at hge
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hpos_base : 0 < N ^ ζ := Real.rpow_pos_of_pos hNpos ζ
  have hprod_ge : (N ^ ζ) ^ ET.card < ∏ e ∈ ET, w e ∨ ET = ∅ := by
    by_cases hne : ET.Nonempty
    · left
      have hlt : ∏ _e ∈ ET, N ^ ζ < ∏ e ∈ ET, w e := by
        clear hprod_le hge hk
        induction ET using Finset.induction_on with
        | empty => exact absurd rfl hne.ne_empty
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have hwa : N ^ ζ < w a := hw_gt a (Finset.mem_insert_self _ _)
          by_cases hs : s.Nonempty
          · have ihs := ih (fun e he => hw_gt e (Finset.mem_insert_of_mem he)) hs
            exact mul_lt_mul'' hwa ihs hpos_base.le (Finset.prod_nonneg fun _ _ => hpos_base.le)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simpa using hwa
      simpa using hlt
    · right; exact Finset.not_nonempty_iff_eq_empty.mp hne
  rcases hprod_ge with hlt | rfl
  · have hpow_eq : (N ^ ζ) ^ ET.card = N ^ ((ET.card : ℝ) * ζ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, mul_comm]
    have hexp_ge : 1 + δstar ≤ (ET.card : ℝ) * ζ := by
      have hcast : ((k' - 1 : ℕ) : ℝ) ≤ (ET.card : ℝ) := Nat.cast_le.mpr hge
      nlinarith
    have hN_le : N ^ (1 + δstar) ≤ (N ^ ζ) ^ ET.card := by
      rw [hpow_eq]
      exact Real.rpow_le_rpow_of_exponent_le hN.le hexp_ge
    linarith
  · have h0 : k' - 1 = 0 := by simp at hge; omega
    rw [h0, Nat.cast_zero, zero_mul] at hk
    linarith

omit [Fintype V] in
/-- Step 2 of Lemma `l:lags`: temporal span of a surviving simple cycle at level `x > N^ζ`.
If a cycle `C` survives deletion of `B_x = {e ∈ U : w_e > x, h_e ≤ (4x)⁻¹ < h_e + |s_e - τ_e|}`,
and satisfies `Δ(C) ≤ N^{-2a'} / x`, `h_e ≤ C₁ Δ(C)`, `|m_e - τ_e| ≤ C₂ h_e`,
`m_e ∈ [t_min, t_max]` (so `|m_e - m_f| ≤ Δ(C)`), with `C₁ N^{-2a'} ≤ 1 / 4` and
`(2 C₂ C₁ + 1) N^{-2a'} ≤ 1 / 2`, then every `e, f ∈ C` satisfy `|s_e - s_f| ≤ 1 / x`. -/
theorem surviving_cycle_times_span_le
    {x Δ eps C₁ C₂ : ℝ} (hx : 0 < x) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hΔ_le : Δ ≤ eps / x)
    (heps1 : C₁ * eps ≤ 1 / 4)
    (heps2 : (2 * C₂ * C₁ + 1) * eps ≤ 1 / 2)
    (C : Finset (Sym2 V))
    (h_e τ_e s_e m_e : Sym2 V → ℝ)
    (hh_nn : ∀ e ∈ C, 0 ≤ h_e e)
    (hh_le : ∀ e ∈ C, h_e e ≤ C₁ * Δ)
    (hmτ : ∀ e ∈ C, |m_e e - τ_e e| ≤ C₂ * h_e e)
    (hmm : ∀ e ∈ C, ∀ f ∈ C, |m_e e - m_e f| ≤ Δ)
    (hsurv : ∀ e ∈ C, h_e e ≤ (4 * x)⁻¹ → h_e e + |s_e e - τ_e e| ≤ (4 * x)⁻¹) :
    ∀ e ∈ C, ∀ f ∈ C, |s_e e - s_e f| ≤ 1 / x := by
  have h14 : ∀ e ∈ C, |s_e e - τ_e e| ≤ (4 * x)⁻¹ := by
    intro e he
    have hh_x : h_e e ≤ (4 * x)⁻¹ := by
      have h1 : h_e e ≤ C₁ * (eps / x) := (hh_le e he).trans (mul_le_mul_of_nonneg_left hΔ_le hC₁)
      have h2 : C₁ * (eps / x) = (C₁ * eps) / x := by ring
      have h3 : (C₁ * eps) / x ≤ (1 / 4) / x := div_le_div_of_nonneg_right heps1 hx.le
      have h4 : (1 / 4 : ℝ) / x = (4 * x)⁻¹ := by field_simp [hx.ne']
      linarith
    have hs := hsurv e he hh_x
    linarith [hh_nn e he]
  intro e he f hf
  have htri : |s_e e - s_e f| ≤
      |s_e e - τ_e e| + |m_e e - τ_e e| + |m_e e - m_e f| + |m_e f - τ_e f| + |s_e f - τ_e f| := by
    have heq : s_e e - s_e f =
        (s_e e - τ_e e) + (τ_e e - m_e e) + (m_e e - m_e f) + (m_e f - τ_e f) + (τ_e f - s_e f) := by
      ring
    rw [heq]
    have h1 := abs_add_le ((s_e e - τ_e e) + (τ_e e - m_e e) + (m_e e - m_e f) + (m_e f - τ_e f))
      (τ_e f - s_e f)
    have h2 := abs_add_le ((s_e e - τ_e e) + (τ_e e - m_e e) + (m_e e - m_e f)) (m_e f - τ_e f)
    have h3 := abs_add_le ((s_e e - τ_e e) + (τ_e e - m_e e)) (m_e e - m_e f)
    have h4 := abs_add_le (s_e e - τ_e e) (τ_e e - m_e e)
    rw [abs_sub_comm (τ_e e) (m_e e)] at h4
    rw [abs_sub_comm (τ_e f) (s_e f)] at h1
    linarith
  have hm1 : |m_e e - τ_e e| ≤ C₂ * C₁ * Δ :=
    (hmτ e he).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hh_le e he) hC₂)
  have hm2 : |m_e f - τ_e f| ≤ C₂ * C₁ * Δ :=
    (hmτ f hf).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hh_le f hf) hC₂)
  have hmid : |m_e e - τ_e e| + |m_e e - m_e f| + |m_e f - τ_e f| ≤ 1 / (2 * x) := by
    have hsum : |m_e e - τ_e e| + |m_e e - m_e f| + |m_e f - τ_e f| ≤ (2 * C₂ * C₁ + 1) * Δ := by
      linarith [hmm e he f hf]
    have h1 : (2 * C₂ * C₁ + 1) * Δ ≤ (2 * C₂ * C₁ + 1) * (eps / x) :=
      mul_le_mul_of_nonneg_left hΔ_le (by positivity)
    have h2 : (2 * C₂ * C₁ + 1) * (eps / x) = ((2 * C₂ * C₁ + 1) * eps) / x := by ring
    have h3 : ((2 * C₂ * C₁ + 1) * eps) / x ≤ (1 / 2) / x :=
      div_le_div_of_nonneg_right heps2 hx.le
    have h4 : (1 / 2 : ℝ) / x = 1 / (2 * x) := by field_simp [hx.ne']
    linarith
  have hend : (4 * x)⁻¹ + (4 * x)⁻¹ + 1 / (2 * x) = 1 / x := by
    field_simp [hx.ne']; ring
  linarith [h14 e he, h14 f hf]

/-- Step 3 of Lemma `l:lags` (run-cutting of a sorted list of `n` times at gaps `> δ`):
Given `t : Fin n → ℝ` sorted (`Monotone t`), define `runId t δ i` as the number of cuts
`j < i` with `t (j + 1) - t j > δ`. Then:
1. Any two indices `i, j` with `|t i - t j| ≤ δ` lie in the same run (`runId t δ i = runId t δ j`).
2. The number of indices `i` that are NOT the first element of their run is exactly
   `#{j : Fin (n - 1) | t (j + 1) - t j ≤ δ}` (the number of small gaps). -/
noncomputable def runId {n : ℕ} (t : Fin n → ℝ) (δ : ℝ) (i : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin (n - 1))).filter fun j =>
    j.1 < i.1 ∧ δ < t ⟨j.1 + 1, by omega⟩ - t ⟨j.1, by omega⟩).card

lemma runId_eq_of_abs_sub_le {n : ℕ} (t : Fin n → ℝ) (ht : Monotone t) (δ : ℝ)
    {i k : Fin n} (hdist : |t i - t k| ≤ δ) :
    runId t δ i = runId t δ k := by
  have haux : ∀ {a b : Fin n}, a.1 ≤ b.1 → t b - t a ≤ δ → runId t δ a = runId t δ b := by
    intro a b hab hle
    unfold runId
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hja, hcut⟩; exact ⟨lt_of_lt_of_le hja hab, hcut⟩
    · rintro ⟨hjb, hcut⟩
      refine ⟨?_, hcut⟩
      by_contra hnot
      push Not at hnot
      have ha_le : t a ≤ t ⟨j.1, by omega⟩ := ht (Fin.mk_le_mk.mpr hnot)
      have hb_ge : t ⟨j.1 + 1, by omega⟩ ≤ t b := ht (Fin.mk_le_mk.mpr (by omega))
      linarith
  rcases le_total i.1 k.1 with hik | hki
  · exact haux hik (by
      have hmono : t i ≤ t k := ht (Fin.mk_le_mk.mpr hik)
      have := (abs_sub_comm (t i) (t k) ▸ hdist)
      rwa [abs_of_nonneg (sub_nonneg.mpr hmono)] at this)
  · exact (haux hki (by
      have hmono : t k ≤ t i := ht (Fin.mk_le_mk.mpr hki)
      rwa [abs_of_nonneg (sub_nonneg.mpr hmono)] at hdist)).symm

/-- Number of non-first elements across all runs equals the number of small gaps `≤ δ`. -/
theorem card_nonfirst_in_runs_eq_small_gaps {n : ℕ} (t : Fin n → ℝ) (δ : ℝ) :
    ((Finset.univ : Finset (Fin n)).filter fun i =>
      ∃ h : 0 < i.1, t i - t ⟨i.1 - 1, by omega⟩ ≤ δ).card =
    ((Finset.univ : Finset (Fin (n - 1))).filter fun j =>
      t ⟨j.1 + 1, by omega⟩ - t ⟨j.1, by omega⟩ ≤ δ).card := by
  refine Finset.card_bij
    (fun (i : Fin n) (hi : i ∈ (Finset.univ.filter fun i : Fin n =>
      ∃ h : 0 < i.1, t i - t ⟨i.1 - 1, by omega⟩ ≤ δ)) =>
      ⟨i.1 - 1, by
        have hpos := (Finset.mem_filter.mp hi).2.1
        omega⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨hpos, hle⟩ := hi
    have heq : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
    simpa [heq] using hle
  · intro i₁ hi₁ i₂ hi₂ hEq
    have h1 := (Finset.mem_filter.mp hi₁).2.1
    have h2 := (Finset.mem_filter.mp hi₂).2.1
    have hval := congrArg Fin.val hEq
    dsimp only at hval
    exact Fin.ext (by omega)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.1 + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Nat.succ_pos _, by simpa using hj⟩

end Section2
end CoulombR3
