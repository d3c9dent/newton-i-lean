import Mathlib
import CoulombR3.Section2.Terminal
import CoulombR3.Section2.Dominant
import CoulombR3.Section2.Sync
import CoulombR3.Section2.Remainder

/-!
# Section 2.11: Choosing which relative phases to keep (`s:reduce`)

This file formalizes Section 2.11 of
*The mean-field limit for the three-dimensional Coulomb system with independent initial data*:
- Negative contribution `(-log_N w_e)_+` and the lower bound
  `b(A) ∏_{e ∈ E(A)} w_e ≥ N^{-∑_e (-log_N w_e)_+}` (`capFactor_mul_prod_ge_negContrib`),
- Lemma `l:grow` (`lemma_2_11_grow`): ruling out both the vertex stop and the rank stop for
  the enlargement procedure of a specified subgraph `A`,
- Core degree-excess identity (`core_degree_excess_le`), deletion-budget descent
  (`deletion_budget_step`), bridge restoration to a spanning tree (`restore_bridges_isTree`),
  and the exterior-chord property (`exterior_chord_ge_eight`) of Proposition `p:reduce`.
-/

open scoped BigOperators Classical
open Set SimpleGraph

namespace CoulombR3
namespace Section2

variable {V : Type*} [Fintype V]
variable {G : SimpleGraph V}

/-! ### Part 1: Negative contribution and Lemma `l:grow` -/

/-- The negative contribution `(-log_N w_e)_+` of an edge `e`. -/
noncomputable def negContrib (N : ℝ) (w : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  max 0 (-(Real.log (w e) / Real.log N))

omit [Fintype V] in
lemma negContrib_nonneg (N : ℝ) (w : Sym2 V → ℝ) (e : Sym2 V) :
    0 ≤ negContrib N w e :=
  le_max_left _ _

private lemma finset_prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self _ _)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self _ _)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih hfs hfgs) (Finset.prod_nonneg hfs) (hfa.trans hfga)

omit [Fintype V] in
lemma rpow_neg_negContrib_le {N : ℝ} (hN : 1 < N) (w : Sym2 V → ℝ) {e : Sym2 V} (hwe : 0 < w e) :
    N ^ (- negContrib N w e) ≤ min 1 (w e) := by
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hLpos : 0 < Real.log N := Real.log_pos hN
  have hle1 : N ^ (- negContrib N w e) ≤ 1 := by
    rw [← Real.rpow_zero N]
    exact Real.rpow_le_rpow_of_exponent_le hN.le (neg_nonpos.mpr (negContrib_nonneg N w e))
  have hle_w : N ^ (- negContrib N w e) ≤ w e := by
    have hexp : - negContrib N w e ≤ Real.log (w e) / Real.log N := by
      unfold negContrib
      have h1 : -(Real.log (w e) / Real.log N) ≤ max 0 (-(Real.log (w e) / Real.log N)) :=
        le_max_right _ _
      linarith
    calc
      N ^ (- negContrib N w e) ≤ N ^ (Real.log (w e) / Real.log N) :=
        Real.rpow_le_rpow_of_exponent_le hN.le hexp
      _ = Real.exp (Real.log N * (Real.log (w e) / Real.log N)) := Real.rpow_def_of_pos hNpos _
      _ = Real.exp (Real.log (w e)) := by congr 1; field_simp [hLpos.ne']
      _ = w e := Real.exp_log hwe
  exact le_min hle1 hle_w

/-- Capping with `M ≥ 1` never reduces any edge weight above `1` below `1`, so
`b(A) ∏_{e ∈ E(A)} w_e ≥ N^{-∑_{e ∈ E(A)} (-log_N w_e)_+}`. -/
theorem capFactor_mul_prod_ge_negContrib {M N : ℝ} (hM : 1 ≤ M) (hN : 1 < N)
    (w : Sym2 V → ℝ) (A : G.Subgraph) (hw : ∀ e ∈ A.edgeSet, 0 < w e) :
    N ^ (- ∑ e ∈ (Set.toFinite A.edgeSet).toFinset, negContrib N w e) ≤
      capFactor M w A * ∏ e ∈ (Set.toFinite A.edgeSet).toFinset, w e := by
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let EA : Finset (Sym2 V) := (Set.toFinite A.edgeSet).toFinset
  let D : G.Subgraph := kruskalForest w A
  let ED : Finset (Sym2 V) := (Set.toFinite D.edgeSet).toFinset
  let ECh : Finset (Sym2 V) := (Set.toFinite (A.edgeSet \ D.edgeSet)).toFinset
  have hdisj : Disjoint ED ECh := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [Set.Finite.mem_toFinset] at h1 h2
    exact h2.2 h1
  have hunion : EA = ED ∪ ECh := by
    ext e
    simp only [EA, ED, ECh, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_sdiff]
    constructor
    · intro hA
      by_cases hD : e ∈ D.edgeSet
      · exact Or.inl hD
      · exact Or.inr ⟨hA, hD⟩
    · rintro (hD | ⟨hA, _⟩)
      · exact SimpleGraph.Subgraph.edgeSet_mono (kruskalForest_le w A) hD
      · exact hA
  rw [capFactor_eq_prod M hMpos w A hw]
  have hprod_split : (∏ e ∈ ECh, min 1 (M / w e)) * ∏ e ∈ EA, w e =
      (∏ e ∈ ED, w e) * ∏ e ∈ ECh, min (w e) M := by
    rw [hunion, Finset.prod_union hdisj]
    have hmul : (∏ e ∈ ECh, min 1 (M / w e)) * ((∏ e ∈ ED, w e) * ∏ e ∈ ECh, w e) =
        (∏ e ∈ ED, w e) * ((∏ e ∈ ECh, min 1 (M / w e)) * ∏ e ∈ ECh, w e) := by ring
    rw [hmul, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro e he
    have hwe : 0 < w e := hw e ((Set.Finite.mem_toFinset _).mp he).1
    rw [min_mul_of_nonneg _ _ hwe.le, one_mul, div_mul_cancel₀ M hwe.ne']
  rw [hprod_split]
  have hLHS : N ^ (- ∑ e ∈ EA, negContrib N w e) =
      (∏ e ∈ ED, N ^ (- negContrib N w e)) * ∏ e ∈ ECh, N ^ (- negContrib N w e) := by
    rw [← Finset.prod_union hdisj, ← hunion]
    have hexp : ∀ s : Finset (Sym2 V),
        N ^ (- ∑ e ∈ s, negContrib N w e) = ∏ e ∈ s, N ^ (- negContrib N w e) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, neg_add, Real.rpow_add hNpos, ih, Finset.prod_insert ha]
    exact hexp EA
  rw [hLHS]
  apply mul_le_mul
  · apply finset_prod_le_prod_real ED (fun e _ => Real.rpow_nonneg hNpos.le _)
    intro e he
    have hwe : 0 < w e := hw e (SimpleGraph.Subgraph.edgeSet_mono (kruskalForest_le w A)
      ((Set.Finite.mem_toFinset _).mp he))
    exact (rpow_neg_negContrib_le hN w hwe).trans (min_le_right _ _)
  · apply finset_prod_le_prod_real ECh (fun e _ => Real.rpow_nonneg hNpos.le _)
    intro e he
    have hwe : 0 < w e := hw e ((Set.Finite.mem_toFinset _).mp he).1
    exact (rpow_neg_negContrib_le hN w hwe).trans
      ((min_le_min_right _ hM).trans (le_of_eq (min_comm M (w e))))
  · exact Finset.prod_nonneg fun e _ => Real.rpow_nonneg hNpos.le _
  · exact Finset.prod_nonneg fun e he => (hw e (SimpleGraph.Subgraph.edgeSet_mono
      (kruskalForest_le w A) ((Set.Finite.mem_toFinset _).mp he))).le

/-- Step 2 of Lemma `l:grow`: ruling out a vertex stop.
If a tree `T` of size `≤ k_lim` contains `q` edges of weight `≥ N^{η₀}` with `q * η₀ ≥ 100`,
and total negative contribution of all edges of `T` is `< 3/2`, then `∏_{e ∈ T} w_e > N^{1 + δ_*}`
(when `δ_* < 97`), contradicting the small-tree bound `(eq:smalltree)`. -/
theorem grow_rule_out_vertex_stop {N η₀ δstar : ℝ} (hN : 1 < N) (hδ : δstar < 97)
    (w : Sym2 V → ℝ) (T : G.Subgraph) (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    (E_heavy : Finset (Sym2 V)) (hsub : E_heavy ⊆ (Set.toFinite T.edgeSet).toFinset)
    (hheavy : ∀ e ∈ E_heavy, N ^ η₀ ≤ w e)
    (hcount : 100 ≤ (E_heavy.card : ℝ) * η₀)
    (hneg : ∑ e ∈ (Set.toFinite T.edgeSet).toFinset \ E_heavy, negContrib N w e < 3 / 2) :
    N ^ (1 + δstar) < ∏ e ∈ (Set.toFinite T.edgeSet).toFinset, w e := by
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  let ET := (Set.toFinite T.edgeSet).toFinset
  have hsplit : ∏ e ∈ ET, w e = (∏ e ∈ E_heavy, w e) * ∏ e ∈ ET \ E_heavy, w e := by
    rw [← Finset.prod_sdiff hsub, mul_comm]
  have h1 : N ^ ((E_heavy.card : ℝ) * η₀) ≤ ∏ e ∈ E_heavy, w e := by
    calc
      N ^ ((E_heavy.card : ℝ) * η₀) = (N ^ η₀) ^ E_heavy.card := by
        rw [← Real.rpow_natCast (N ^ η₀), ← Real.rpow_mul hNpos.le, mul_comm]
      _ = ∏ _e ∈ E_heavy, N ^ η₀ := by simp
      _ ≤ ∏ e ∈ E_heavy, w e :=
        finset_prod_le_prod_real E_heavy (fun _ _ => Real.rpow_nonneg hNpos.le _) hheavy
  have h2 : N ^ (- (3 / 2 : ℝ)) < ∏ e ∈ ET \ E_heavy, w e := by
    have hlow : N ^ (- ∑ e ∈ ET \ E_heavy, negContrib N w e) ≤ ∏ e ∈ ET \ E_heavy, w e := by
      have hexp : ∀ s : Finset (Sym2 V),
          N ^ (- ∑ e ∈ s, negContrib N w e) = ∏ e ∈ s, N ^ (- negContrib N w e) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, neg_add, Real.rpow_add hNpos, ih, Finset.prod_insert ha]
      rw [hexp]
      apply finset_prod_le_prod_real (ET \ E_heavy) (fun _ _ => Real.rpow_nonneg hNpos.le _)
      intro e he
      have heT : e ∈ T.edgeSet := (Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp he).1
      exact (rpow_neg_negContrib_le hN w (hw e heT)).trans (min_le_right _ _)
    exact lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt hN (by linarith)) hlow
  rw [hsplit]
  have h3 : N ^ (100 : ℝ) * N ^ (-(3 / 2 : ℝ)) < (∏ e ∈ E_heavy, w e) * ∏ e ∈ ET \ E_heavy, w e := by
    have h1' : N ^ (100 : ℝ) ≤ ∏ e ∈ E_heavy, w e :=
      (Real.rpow_le_rpow_of_exponent_le hN.le hcount).trans h1
    exact mul_lt_mul_of_pos_left h2 (lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) h1') |>.trans_le'
      (mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hNpos.le _))
  have h4 : N ^ (1 + δstar) ≤ N ^ (100 : ℝ) * N ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hN.le (by linarith)
  exact lt_of_le_of_lt h4 h3

/-- Step 3 of Lemma `l:grow`: ruling out a rank stop.
If a connected subgraph `A` has `k(A) ≤ k_lim`, `b(A) ∏_{e ∈ E(A)} w_e ≥ N^{-3/2}`, and
`S ≤ L / 2` on every stamping of `A`, then summing `weightP` over all stampings of `A` gives
`N^{-2} ≤ Z_{g(A)}`, contradicting `Z_{g(A)} ≤ N^{-30}` (for `N > 1`). -/
theorem grow_rule_out_rank_stop
    (F : Finset (Sym2 V))
    {M c B N : ℝ} (hM : 1 ≤ M) (hc : 0 < c) (hB : 0 < B) (hN : 1 < N)
    (w : Sym2 V → ℝ) (_hw : ∀ e, 0 ≤ w e) {m : ℕ}
    (wl : Sym2 V → Fin m → ℝ) (hwl : ∀ e l, 0 ≤ wl e l)
    (hsum : ∀ e, ∑ l : Fin m, wl e l = w e)
    (A : G.Subgraph) (hA_conn : A.Connected) (hwA : ∀ e ∈ A.edgeSet, 0 < w e)
    (hneg : ∑ e ∈ (Set.toFinite A.edgeSet).toFinset, negContrib N w e ≤ 3 / 2)
    (kLim : ℕ) (hkA : A.edgeSet.ncard ≤ kLim)
    (hB_large : 8 * (kLim : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * B ^ 2)
    (hL_large : 2 * (kLim : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * c ^ 2 * (Real.log N) ^ 2)
    (g : ℕ) (hg : A.edgeSet.ncard + 1 + (A.edgeSet ∩ (F : Set (Sym2 V))).ncard - A.verts.ncard = g) :
    N ^ (-(2 : ℝ)) ≤ rankSum F (weightP (G := G) M c B (Real.log N) w wl) g := by
  let L := Real.log N
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hLpos : 0 < L := Real.log_pos hN
  let W := weightP (G := G) M c B L w wl
  let EA : Finset (Sym2 V) := (Set.toFinite A.edgeSet).toFinset
  let mkSt : (EA → Fin m) → ConnStampedSubgraph G (Fin m) := fun σ =>
    ⟨{ sub := A
       stamp := fun e => if h : e ∈ EA then some (σ ⟨e, h⟩) else none
       stamp_support := fun e => by
         by_cases h : e ∈ EA
         · simp only [h, ↓reduceDIte, ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
           exact (Set.Finite.mem_toFinset _).mp h
         · simp only [h, ↓reduceDIte, ne_eq, not_true_eq_false, false_iff]
           exact fun hm => h ((Set.Finite.mem_toFinset _).mpr hm) },
     hA_conn⟩
  have hmk_inj : Function.Injective mkSt := by
    intro σ₁ σ₂ hEq
    funext ⟨e, he⟩
    have hst := congrArg (fun H : ConnStampedSubgraph G (Fin m) => H.1.stamp e) hEq
    simp only [mkSt, he, ↓reduceDIte, Option.some.injEq] at hst
    exact hst
  have hmk_rank : ∀ σ : EA → Fin m,
      stampedRank F (mkSt σ : StampedSubgraph G (Fin m)) = g := fun _ => hg
  have hpen_le : ∀ σ : EA → Fin m,
      penaltyS c B L (mkSt σ : StampedSubgraph G (Fin m)) ≤ (1 / 2 : ℝ) * L := by
    intro σ
    have hk_le : (edgeCount (mkSt σ : StampedSubgraph G (Fin m)) : ℝ) ≤ (kLim : ℝ) :=
      Nat.cast_le.mpr hkA
    have hu_le : stampVariation (mkSt σ : StampedSubgraph G (Fin m)) ≤ 2 * (kLim : ℝ) :=
      (stampVariation_le_two_mul_edgeCount _).trans (by linarith)
    unfold penaltyS
    have h1 : (edgeCount (mkSt σ : StampedSubgraph G (Fin m)) : ℝ) ^ 2 / (c ^ 2 * L) ≤
        (kLim : ℝ) ^ 2 / (c ^ 2 * L) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le 2) (by positivity)
    have h2 : L * (stampVariation (mkSt σ : StampedSubgraph G (Fin m))) ^ 2 / B ^ 2 ≤
        4 * L * (kLim : ℝ) ^ 2 / B ^ 2 := by
      have hsq : (stampVariation (mkSt σ : StampedSubgraph G (Fin m))) ^ 2 ≤ (2 * (kLim : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (stampVariation_nonneg _) hu_le 2
      have hmul : L * (stampVariation (mkSt σ : StampedSubgraph G (Fin m))) ^ 2 ≤
          4 * L * (kLim : ℝ) ^ 2 := by nlinarith [hLpos]
      exact div_le_div_of_nonneg_right hmul (by positivity)
    exact (add_le_add h1 h2).trans
      (penalty_exponent_le (Nat.cast_nonneg kLim) hc hB (by norm_num) hLpos hB_large hL_large)
  have hcap_prod : N ^ (-(3 / 2 : ℝ)) ≤ capFactor M w A * ∏ e ∈ EA, w e :=
    (Real.rpow_le_rpow_of_exponent_le hN.le (by linarith)).trans
      (capFactor_mul_prod_ge_negContrib hM hN w A hwA)
  have hsum_le : ∑ σ : EA → Fin m, W (mkSt σ) ≤ rankSum F W g := by
    unfold rankSum
    rw [← Finset.sum_image (f := W) (g := mkSt) (fun a _ b _ h => hmk_inj h)]
    have hsub : Finset.univ.image mkSt ⊆
        Finset.univ.filter (fun H : ConnStampedSubgraph G (Fin m) =>
          stampedRank F (H : StampedSubgraph G (Fin m)) = g) := by
      intro H hH
      rcases Finset.mem_image.mp hH with ⟨σ, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk_rank σ⟩
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun H _ _ => weightP_nonneg M c B L w wl hwl H)
  calc
    N ^ (-(2 : ℝ)) = N ^ (-(1 / 2 : ℝ)) * N ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hNpos]; congr 1; norm_num
    _ ≤ N ^ (-(1 / 2 : ℝ)) * (capFactor M w A * ∏ e ∈ EA, w e) :=
      mul_le_mul_of_nonneg_left hcap_prod (Real.rpow_nonneg hNpos.le _)
    _ = N ^ (-(1 / 2 : ℝ)) * capFactor M w A * ∑ σ : EA → Fin m, ∏ e : EA, wl e.1 (σ e) := by
      rw [sum_stampings_edgeWeightProd w wl hsum A]; ring
    _ = ∑ σ : EA → Fin m, N ^ (-(1 / 2 : ℝ)) * capFactor M w A * ∏ e : EA, wl e.1 (σ e) :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ σ : EA → Fin m, W (mkSt σ) := by
      apply Finset.sum_le_sum
      intro σ _
      have hexp : N ^ (-(1 / 2 : ℝ)) = Real.exp (-((1 / 2 : ℝ) * L)) := by
        rw [Real.rpow_def_of_pos hNpos]; congr 1; dsimp [L]; ring
      have hprod : edgeWeightProd wl (mkSt σ : StampedSubgraph G (Fin m)) =
          ∏ e : EA, wl e.1 (σ e) := by
        unfold edgeWeightProd
        have hfin : edgeFinset (mkSt σ : StampedSubgraph G (Fin m)) = EA := rfl
        rw [hfin, ← Finset.prod_coe_sort EA]
        apply Finset.prod_congr rfl
        intro ⟨e, he⟩ _; simp [mkSt, he]
      dsimp only [W]; unfold weightP
      rw [hprod, hexp]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (hpen_le σ)))
          (capFactor_pos M w A).le)
        (Finset.prod_nonneg fun e _ => hwl e.1 (σ e))
    _ ≤ rankSum F W g := hsum_le

/-! ### Part 2: Core degree-excess identity, deletion budget, and bridge restoration (`p:reduce`) -/

/-- Core degree-excess identity (Step 2 of Proposition `p:reduce`):
In a finite simple graph `K` on `W` with `|E(K)| - |W| + 1 = d` (`K` connected of cycle rank `d`),
if at most one vertex `r` has degree `< 2` (and `deg r ≥ 1` if present), then
`∑ v : W, (K.degree v - 2) ≤ 2 * d - 1` (in `ℕ`, where `a - 2` is truncated subtraction `(a - 2)_+`). -/
theorem core_degree_excess_le {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj] (d : ℕ) (hd : 1 ≤ d)
    (hcr : K.edgeFinset.card + 1 = Fintype.card W + d)
    (r : W) (hdeg : ∀ v : W, v ≠ r → 2 ≤ K.degree v) (hr : 1 ≤ K.degree r) :
    ∑ v : W, (K.degree v - 2) ≤ 2 * d - 1 := by
  have hhand : ∑ v : W, K.degree v = 2 * K.edgeFinset.card := K.sum_degrees_eq_twice_card_edges
  -- For every `v ≠ r`, `K.degree v = (K.degree v - 2) + 2`. For `r`, `K.degree r + 1 ≥ (K.degree r - 2) + 2`.
  have hsum_le : ∑ v : W, (K.degree v - 2) + 2 * Fintype.card W ≤ ∑ v : W, K.degree v + 1 := by
    have hpt : ∀ v : W, (K.degree v - 2) + 2 ≤ K.degree v + (if v = r then 1 else 0) := by
      intro v
      by_cases hv : v = r
      · subst hv; simp only [↓reduceIte]; omega
      · simp only [hv, ↓reduceIte, add_zero]; have := hdeg v hv; omega
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun v _ => hpt v
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hc1 : ∑ _v : W, (2 : ℕ) = 2 * Fintype.card W := by simp [mul_comm]
    have hc2 : ∑ v : W, (if v = r then (1 : ℕ) else 0) = 1 := by simp
    rw [hc1, hc2] at hsum
    exact hsum
  omega

/-- Deletion budget for Proposition `p:reduce`:
Assign budget `2 * d` to a rooted component of cycle rank `d`, and `2 * d - 1` (truncated at 0)
to an unrooted component of cycle rank `d`.
- Deleting a non-bridge lowers `d` by 1 and hence lowers the budget by at least `1` (in fact `2`).
- Deleting a bridge splits a component of cycle rank `d = d₁ + d₂` into two components where any
  unrooted side has `d_side ≥ 1`, which strictly lowers the total budget by at least `1`. -/
def componentBudget (rooted : Bool) (d : ℕ) : ℕ :=
  if rooted then 2 * d else 2 * d - 1

theorem deletion_budget_nonbridge (rooted : Bool) (d : ℕ) (hd : 1 ≤ d) :
    componentBudget rooted (d - 1) + 1 ≤ componentBudget rooted d := by
  cases rooted <;> unfold componentBudget <;> simp <;> omega

theorem deletion_budget_bridge_rooted (d₁ d₂ : ℕ) (hd₂ : 1 ≤ d₂) :
    componentBudget true d₁ + componentBudget false d₂ + 1 ≤ componentBudget true (d₁ + d₂) := by
  unfold componentBudget; simp; omega

theorem deletion_budget_bridge_unrooted (d₁ d₂ : ℕ) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    componentBudget false d₁ + componentBudget false d₂ + 1 ≤ componentBudget false (d₁ + d₂) := by
  unfold componentBudget; simp; omega

/-- Bridge restoration to a spanning tree (Step 1 of Proposition `p:reduce`):
Given a finite simple graph `K` and a list `L` of edges whose sequential deletion leaves an
acyclic graph `K \ L`, restoring precisely those edges of `L` that were bridges at the moment
of their deletion preserves acyclicity and restores all lost connectivity — hence if `K` is
connected, the restored graph is a spanning tree of `K`! -/
noncomputable def restoreBridges {W : Type*} (K : SimpleGraph W) : List (Sym2 W) → SimpleGraph W
  | [] => K
  | e :: rest =>
    let K_next := K.deleteEdges {e}
    let D_next := restoreBridges K_next rest
    if e ∈ K.edgeSet ∧ K.IsBridge e then D_next ⊔ SimpleGraph.fromEdgeSet {e} else D_next

lemma restoreBridges_le {W : Type*} (K : SimpleGraph W) (L : List (Sym2 W)) :
    restoreBridges K L ≤ K := by
  induction L generalizing K with
  | nil => exact le_rfl
  | cons e rest ih =>
    unfold restoreBridges
    have hnext : restoreBridges (K.deleteEdges {e}) rest ≤ K :=
      (ih _).trans (SimpleGraph.deleteEdges_le _)
    split_ifs with hbr
    · refine sup_le hnext ?_
      intro u v huv
      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at huv
      have heK : e ∈ K.edgeSet := hbr.1
      rw [← huv.1] at heK
      exact heK
    · exact hnext

lemma restoreBridges_isAcyclic_and_reachable {W : Type*} (K : SimpleGraph W) (L : List (Sym2 W))
    (hfinal : (K.deleteEdges {e | e ∈ L}).IsAcyclic) :
    (restoreBridges K L).IsAcyclic ∧
    ∀ u v : W, (restoreBridges K L).Reachable u v ↔ K.Reachable u v := by
  induction L generalizing K with
  | nil =>
    have hEq : K.deleteEdges {e | e ∈ ([] : List (Sym2 W))} = K := by
      ext u v; simp
    rw [hEq] at hfinal
    exact ⟨hfinal, fun _ _ => Iff.rfl⟩
  | cons e rest ih =>
    have hdel_eq : (K.deleteEdges {e}).deleteEdges {e' | e' ∈ rest} =
        K.deleteEdges {e' | e' ∈ e :: rest} := by
      ext u v
      simp only [SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq, List.mem_cons,
        Set.mem_singleton_iff, not_or]
      tauto
    have hfinal' : ((K.deleteEdges {e}).deleteEdges {e' | e' ∈ rest}).IsAcyclic := by
      rwa [hdel_eq]
    obtain ⟨hacyc_next, hreach_next⟩ := ih (K.deleteEdges {e}) hfinal'
    unfold restoreBridges
    split_ifs with hbr
    · -- `e` is a bridge of `K`: endpoints `a, b` of `e` are NOT reachable in `K \ {e}`,
      -- hence NOT reachable in `D_next`, so adding `e` preserves acyclicity and restores reachability!
      induction e using Sym2.ind with
      | _ a b =>
        have hnot_Knext : ¬ (K.deleteEdges {s(a, b)}).Reachable a b :=
          SimpleGraph.isBridge_iff.mp hbr.2
        have hnot_Dnext : ¬ (restoreBridges (K.deleteEdges {s(a, b)}) rest).Reachable a b := by
          rwa [hreach_next]
        refine ⟨isAcyclic_sup_edge_of_not_reachable hacyc_next hnot_Dnext, fun u v => ?_⟩
        constructor
        · intro hr
          have hle := restoreBridges_le K (s(a, b) :: rest)
          unfold restoreBridges at hle
          simp only [hbr] at hle
          exact hr.mono hle
        · intro hr
          obtain ⟨p⟩ := hr
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y z hxy _ ihp =>
            refine SimpleGraph.Reachable.trans ?_ ihp
            by_cases hEq : s(x, y) = s(a, b)
            · apply SimpleGraph.Adj.reachable
              right
              simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
              exact ⟨hEq, K.ne_of_adj hxy⟩
            · have hr_next : (K.deleteEdges {s(a, b)}).Reachable x y :=
                SimpleGraph.Adj.reachable ((SimpleGraph.deleteEdges_adj).mpr ⟨hxy, hEq⟩)
              exact ((hreach_next x y).mpr hr_next).mono le_sup_left
    · -- `e` is NOT a bridge of `K`, so `K \ {e}` has the exact same reachability as `K`!
      refine ⟨hacyc_next, fun u v => ?_⟩
      rw [hreach_next]
      constructor
      · intro hr; exact hr.mono (SimpleGraph.deleteEdges_le _)
      · intro hr
        obtain ⟨p⟩ := hr
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ihp =>
          refine SimpleGraph.Reachable.trans ?_ ihp
          by_cases hEq : s(x, y) = e
          · subst hEq
            by_contra hnot
            exact hbr ⟨hxy, SimpleGraph.isBridge_iff.mpr hnot⟩
          · exact SimpleGraph.Adj.reachable ((SimpleGraph.deleteEdges_adj).mpr ⟨hxy, hEq⟩)

/-- Corollary: if `K` is connected and deleting `L` leaves an acyclic graph, then
`restoreBridges K L` is a spanning tree of `K`! -/
theorem restoreBridges_isTree {W : Type*} (K : SimpleGraph W) (hK : K.Connected)
    (L : List (Sym2 W)) (hfinal : (K.deleteEdges {e | e ∈ L}).IsAcyclic) :
    (restoreBridges K L).IsTree := by
  obtain ⟨hacyc, hreach⟩ := restoreBridges_isAcyclic_and_reachable K L hfinal
  have hne : Nonempty W := hK.nonempty
  exact ⟨⟨fun u v => (hreach u v).mpr (hK.preconnected u v)⟩, hacyc⟩

end Section2
end CoulombR3
