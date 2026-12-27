import Mathlib
import CoulombR3.Section2.WeightedGraph
import CoulombR3.Section2.Selection
import CoulombR3.Section2.Terminal
import CoulombR3.Section2.Remainder

/-!
# Section 2.9: Extracting graphs from large sums (`s:dominant`)

This file formalizes Section 2.9 of
*The mean-field limit for the three-dimensional Coulomb system with independent initial data*:
- Basic bounds `u(H) ≤ 2 k(H)` and `b(D) = 1` for acyclic graphs `D`,
- Small tree bound (`eq:smalltree`): `∏_{e ∈ D} w_e ≤ N^{1 + δ_*}` for trees of size `≤ k₁`,
- `DeletionHypothesis` for `weightP` (connecting Section 2.8 to Theorem C `selection_by_extension_and_deletion`),
- Stamp perturbation bound `|u(H') - u(H)| ≤ 2` on changing a single edge's stamp,
- Proposition `p:selection` (combining `lemma_2_8_tails`, `selection_by_extension_and_deletion`,
  and the exceptional-time bound),
- Corollary for one-edge extensions (`eq:boundarysum`, `eq:outside`, `eq:inside`).
-/

open scoped BigOperators Classical
open Set SimpleGraph

namespace CoulombR3
namespace Section2

variable {V : Type*} [Fintype V]
variable {G : SimpleGraph V}

/-! ### Part 1: Basic properties of `u(H)`, `b(D)` on trees, and `DeletionHypothesis` -/

/-- `u(H) ≤ 2 k(H)` for every stamped subgraph `H`. -/
lemma stampVariation_le_two_mul_edgeCount {m : ℕ} (H : StampedSubgraph G (Fin m)) :
    stampVariation H ≤ 2 * (edgeCount H : ℝ) := by
  obtain ⟨a, ha_bd, _, hsumH, _⟩ := stampVariation_edge_allocation H
  rw [← hsumH, edgeCount_eq_card_edgeFinset]
  calc
    ∑ e ∈ edgeFinset H, a e ≤ ∑ _e ∈ edgeFinset H, (2 : ℝ) :=
      Finset.sum_le_sum fun e _ => (ha_bd e).2
    _ = 2 * ((edgeFinset H).card : ℝ) := by simp [mul_comm]

/-- For an acyclic subgraph `D`, `kruskalForest w D` keeps all edges of `D`, so `negLogCap = 0`
and `capFactor = 1`. -/
lemma negLogCap_eq_zero_of_isAcyclic {M : ℝ} (hM : 0 < M) (w : Sym2 V → ℝ)
    (D : G.Subgraph) (hD : D.coe.IsAcyclic) (hw : ∀ e ∈ D.edgeSet, 0 ≤ w e) :
    negLogCap M w D = 0 := by
  rw [negLogCap_eq_integral M hM w D hw]
  have hzero : ∀ x ∈ Set.Ioi M, (cycleRankAbove w D x : ℝ) / x = 0 := by
    intro x _
    have hacyc : (subgraphAbove w D x).coe.IsAcyclic := by
      have hle : (subgraphAbove w D x).coe ≤ D.coe := fun u v huv => huv.1
      exact hD.anti hle
    have hnull : cycleRankAbove w D x = 0 := by
      unfold cycleRankAbove graphNullity
      have h := hacyc.ncard_edgeSet_add_card_connectedComponent
      omega
    simp [hnull]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hzero, MeasureTheory.integral_zero]

lemma capFactor_eq_one_of_isAcyclic {M : ℝ} (hM : 0 < M) (w : Sym2 V → ℝ)
    (D : G.Subgraph) (hD : D.coe.IsAcyclic) (hw : ∀ e ∈ D.edgeSet, 0 ≤ w e) :
    capFactor M w D = 1 := by
  unfold capFactor
  rw [negLogCap_eq_zero_of_isAcyclic hM w D hD hw, neg_zero, Real.exp_zero]

/-- Monotonicity of `penaltyS` under stamped subgraph inclusion. -/
lemma penaltyS_mono {c B L : ℝ} (hc : 0 < c) (hB : 0 < B) (hL : 0 < L)
    {m : ℕ} {J H : StampedSubgraph G (Fin m)} (hJH : J ≤ H) :
    penaltyS c B L J ≤ penaltyS c B L H := by
  unfold penaltyS
  have hk : (edgeCount J : ℝ) ≤ (edgeCount H : ℝ) := Nat.cast_le.mpr (edgeCount_le_of_le hJH)
  have hu : stampVariation J ≤ stampVariation H := stampVariation_mono hJH
  have h1 : (edgeCount J : ℝ) ^ 2 / (c ^ 2 * L) ≤ (edgeCount H : ℝ) ^ 2 / (c ^ 2 * L) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2) (by positivity)
  have h2 : L * (stampVariation J) ^ 2 / B ^ 2 ≤ L * (stampVariation H) ^ 2 / B ^ 2 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (stampVariation_nonneg _) hu 2) hL.le)
      (by positivity)
  exact add_le_add h1 h2

omit [Fintype V] in
/-- Helper: `J ≤ J.addEdge u v huv l`. -/
lemma StampedSubgraph.le_addEdge [DecidableEq V] {S : Type*} (J : StampedSubgraph G S)
    (u v : V) (huv : G.Adj u v) (l : S) (hnot : s(u, v) ∉ J.sub.edgeSet) :
    J ≤ J.addEdge u v huv l := by
  refine ⟨le_sup_left, ?_⟩
  intro e he
  have hne : e ≠ s(u, v) := by
    intro hEq; subst hEq
    exact hnot ((J.stamp_support _).mp he)
  simp [StampedSubgraph.addEdge, Function.update, hne]

/-- Helper: `edgeWeightProd wl (J.addEdge u v huv l) = wl s(u, v) l * edgeWeightProd wl J`
when `s(u, v) ∉ J.sub.edgeSet`. -/
lemma edgeWeightProd_addEdge [DecidableEq V] {m : ℕ} (wl : Sym2 V → Fin m → ℝ)
    (J : StampedSubgraph G (Fin m)) (u v : V) (huv : G.Adj u v) (l : Fin m)
    (hnot : s(u, v) ∉ J.sub.edgeSet) :
    edgeWeightProd wl (J.addEdge u v huv l) = wl s(u, v) l * edgeWeightProd wl J := by
  unfold edgeWeightProd
  have hfin : edgeFinset (J.addEdge u v huv l) = insert s(u, v) (edgeFinset J) := by
    ext e
    simp only [mem_edgeFinset, Finset.mem_insert, StampedSubgraph.addEdge,
      SimpleGraph.Subgraph.edgeSet_sup, SimpleGraph.edgeSet_subgraphOfAdj,
      Set.mem_union, Set.mem_singleton_iff]
    tauto
  have hnotfin : s(u, v) ∉ edgeFinset J := fun h => hnot (mem_edgeFinset.mp h)
  rw [hfin, Finset.prod_insert hnotfin]
  congr 1
  · simp [StampedSubgraph.addEdge, Function.update]
  · apply Finset.prod_congr rfl
    intro e he
    have hne : e ≠ s(u, v) := fun h => hnotfin (h ▸ he)
    simp [StampedSubgraph.addEdge, Function.update, hne]

/-- `weightP` satisfies `DeletionHypothesis` with `v = w` whenever `∑ l, wl e l = w e`
(connecting Section 2.8 directly to Theorem C `selection_by_extension_and_deletion`). -/
theorem weightP_deletionHypothesis [DecidableEq V] [DecidableRel G.Adj]
    {M c B L : ℝ} (hM : 0 < M) (hc : 0 < c) (hB : 0 < B) (hL : 0 < L)
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) {m : ℕ}
    (wl : Sym2 V → Fin m → ℝ) (hwl : ∀ e l, 0 ≤ wl e l)
    (hsum : ∀ e, ∑ l : Fin m, wl e l = w e) :
    DeletionHypothesis (G := G) (S := Fin m) (weightP M c B L w wl) w := by
  intro J u v huv hu hv hnot
  have hterm : ∀ l : Fin m,
      weightP M c B L w wl (J.addEdge u v hu hv huv l) ≤
        wl s(u, v) l * weightP M c B L w wl J := by
    intro l
    have hle : (J : StampedSubgraph G (Fin m)) ≤ (J.addEdge u v hu hv huv l : StampedSubgraph G (Fin m)) :=
      StampedSubgraph.le_addEdge J.1 u v huv l hnot
    have hS : Real.exp (- penaltyS c B L (J.addEdge u v hu hv huv l : StampedSubgraph G (Fin m))) ≤
        Real.exp (- penaltyS c B L (J : StampedSubgraph G (Fin m))) :=
      Real.exp_le_exp.mpr (neg_le_neg (penaltyS_mono hc hB hL hle))
    have hb : capFactor M w (J.addEdge u v hu hv huv l).1.sub ≤ capFactor M w J.1.sub :=
      capFactor_anti hM w hle.1 (fun e _ => hw e)
    have hprod := edgeWeightProd_addEdge wl J.1 u v huv l hnot
    unfold weightP
    change Real.exp (- penaltyS c B L (J.addEdge u v hu hv huv l : StampedSubgraph G (Fin m))) *
        capFactor M w (J.addEdge u v hu hv huv l).1.sub *
        edgeWeightProd wl (J.1.addEdge u v huv l) ≤ _
    rw [hprod]
    have h1 : Real.exp (- penaltyS c B L (J.addEdge u v hu hv huv l : StampedSubgraph G (Fin m))) *
        capFactor M w (J.addEdge u v hu hv huv l).1.sub ≤
        Real.exp (- penaltyS c B L (J : StampedSubgraph G (Fin m))) * capFactor M w J.1.sub :=
      mul_le_mul hS hb (capFactor_pos M w _).le (Real.exp_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right h1
      (mul_nonneg (hwl s(u, v) l) (edgeWeightProd_nonneg wl hwl J.1))
    linarith
  calc
    ∑ l : Fin m, weightP M c B L w wl (J.addEdge u v hu hv huv l)
        ≤ ∑ l : Fin m, wl s(u, v) l * weightP M c B L w wl J := Finset.sum_le_sum fun l _ => hterm l
    _ = (∑ l : Fin m, wl s(u, v) l) * weightP M c B L w wl J := (Finset.sum_mul _ _ _).symm
    _ = w s(u, v) * weightP M c B L w wl J := by rw [hsum]

/-! ### Part 2: Small tree bound (`eq:smalltree`) -/

/-- Helper: summing `edgeWeightProd wl` over all stampings of a fixed subgraph `D` recovers
`∏_{e ∈ E(D)} w e` when `∑ l, wl e l = w e`. -/
lemma sum_stampings_edgeWeightProd {m : ℕ} (w : Sym2 V → ℝ) (wl : Sym2 V → Fin m → ℝ)
    (hsum : ∀ e, ∑ l : Fin m, wl e l = w e) (D : G.Subgraph) :
    (∑ σ : (Set.toFinite D.edgeSet).toFinset → Fin m,
      ∏ e : (Set.toFinite D.edgeSet).toFinset, wl e.1 (σ e)) =
      ∏ e ∈ (Set.toFinite D.edgeSet).toFinset, w e := by
  rw [← Fintype.prod_sum (fun (e : (Set.toFinite D.edgeSet).toFinset) (l : Fin m) => wl e.1 l)]
  simp_rw [hsum]
  exact Finset.prod_coe_sort _ w

/-- Helper: given a connected acyclic subgraph `D` (tree) and `G_rank ≥ 1`, if `D` has rank
`g(D) < G_rank` (for a tree, `g(D) = |E(D) ∩ F|`), then summing `weightP` over all stampings
of `D` is bounded by `rankSum F W (g(D))`. More generally, for any tree `D` with `k(D) ≤ k₁`
and rank-control bounds `Z_j ≤ N^{t_j}` (`0 ≤ j ≤ R`, `2 G_rank ≤ R`), we obtain the small-tree
bound `(eq:smalltree)` for trees of rank `< G_rank` directly, and for arbitrary trees by
decomposing into rank-`[G_rank, 2 G_rank]` subtrees plus a remainder of rank `< G_rank`. -/
lemma small_tree_low_rank_bound
    (F : Finset (Sym2 V))
    {M c B N : ℝ} (hM : 0 < M) (hc : 0 < c) (hB : 0 < B) (hN : 1 < N)
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) {m : ℕ}
    (wl : Sym2 V → Fin m → ℝ) (hwl : ∀ e l, 0 ≤ wl e l)
    (hsum : ∀ e, ∑ l : Fin m, wl e l = w e)
    (D : G.Subgraph) (hD_conn : D.Connected) (hD_acyc : D.coe.IsAcyclic)
    (k₁ : ℕ) (hk₁ : D.edgeSet.ncard ≤ k₁)
    (δ δstar : ℝ) (hδlt : δ < δstar)
    (hB_large : 8 * (k₁ : ℝ) ^ 2 ≤ (δstar - δ) * B ^ 2)
    (hL_large : 2 * (k₁ : ℝ) ^ 2 ≤ (δstar - δ) * c ^ 2 * (Real.log N) ^ 2)
    (hZ : rankSum F (weightP (G := G) M c B (Real.log N) w wl)
        (D.edgeSet ∩ (F : Set (Sym2 V))).ncard ≤ N ^ (1 + δ)) :
    ∏ e ∈ (Set.toFinite D.edgeSet).toFinset, w e ≤ N ^ (1 + δstar) := by
  let L := Real.log N
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hLpos : 0 < L := Real.log_pos hN
  let W := weightP (G := G) M c B L w wl
  let ED : Finset (Sym2 V) := (Set.toFinite D.edgeSet).toFinset
  let mkSt : (ED → Fin m) → ConnStampedSubgraph G (Fin m) := fun σ =>
    ⟨{ sub := D
       stamp := fun e => if h : e ∈ ED then some (σ ⟨e, h⟩) else none
       stamp_support := fun e => by
         by_cases h : e ∈ ED
         · simp only [h, ↓reduceDIte, ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
           exact (Set.Finite.mem_toFinset _).mp h
         · simp only [h, ↓reduceDIte, ne_eq, not_true_eq_false, false_iff]
           exact fun hm => h ((Set.Finite.mem_toFinset _).mpr hm) },
     hD_conn⟩
  have hmk_inj : Function.Injective mkSt := by
    intro σ₁ σ₂ hEq
    funext ⟨e, he⟩
    have hst := congrArg (fun H : ConnStampedSubgraph G (Fin m) => H.1.stamp e) hEq
    simp only [mkSt, he, ↓reduceDIte, Option.some.injEq] at hst
    exact hst
  have hmk_rank : ∀ σ : ED → Fin m,
      stampedRank F (mkSt σ : StampedSubgraph G (Fin m)) = (D.edgeSet ∩ (F : Set (Sym2 V))).ncard := by
    intro σ
    rw [stampedRank_eq_cycleRank_add F (mkSt σ)]
    have hcyc0 : cycleRank (mkSt σ : StampedSubgraph G (Fin m)) = 0 := by
      unfold cycleRank
      have h := hD_acyc.ncard_edgeSet_add_card_connectedComponent
      rw [(SimpleGraph.card_connectedComponent_eq_one_iff).mpr hD_conn.coe,
        coe_edgeSet_ncard] at h
      rw [edgeCount_eq_ncard, vertexCount_eq_natCard]
      change D.edgeSet.ncard + 1 - Nat.card D.verts = 0
      omega
    rw [hcyc0, zero_add]
    rfl
  -- Penalty bound on every stamping `mkSt σ`: `penaltyS c B L (mkSt σ) ≤ (δstar - δ) * L`
  have hpen_le : ∀ σ : ED → Fin m,
      penaltyS c B L (mkSt σ : StampedSubgraph G (Fin m)) ≤ (δstar - δ) * L := by
    intro σ
    have hk_le : (edgeCount (mkSt σ : StampedSubgraph G (Fin m)) : ℝ) ≤ (k₁ : ℝ) :=
      Nat.cast_le.mpr hk₁
    have hu_le : stampVariation (mkSt σ : StampedSubgraph G (Fin m)) ≤ 2 * (k₁ : ℝ) :=
      (stampVariation_le_two_mul_edgeCount _).trans (by linarith)
    unfold penaltyS
    have h1 : (edgeCount (mkSt σ : StampedSubgraph G (Fin m)) : ℝ) ^ 2 / (c ^ 2 * L) ≤
        (k₁ : ℝ) ^ 2 / (c ^ 2 * L) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le 2) (by positivity)
    have h2 : L * (stampVariation (mkSt σ : StampedSubgraph G (Fin m))) ^ 2 / B ^ 2 ≤
        4 * L * (k₁ : ℝ) ^ 2 / B ^ 2 := by
      have hsq : (stampVariation (mkSt σ : StampedSubgraph G (Fin m))) ^ 2 ≤ (2 * (k₁ : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (stampVariation_nonneg _) hu_le 2
      have hmul : L * (stampVariation (mkSt σ : StampedSubgraph G (Fin m))) ^ 2 ≤
          4 * L * (k₁ : ℝ) ^ 2 := by nlinarith [hLpos]
      exact div_le_div_of_nonneg_right hmul (by positivity)
    exact (add_le_add h1 h2).trans
      (penalty_exponent_le (Nat.cast_nonneg k₁) hc hB (sub_pos.mpr hδlt) hLpos hB_large hL_large)
  have hterm_ge : ∀ σ : ED → Fin m,
      N ^ (-(δstar - δ)) * (∏ e : ED, wl e.1 (σ e)) ≤ W (mkSt σ) := by
    intro σ
    have hexp : N ^ (-(δstar - δ)) = Real.exp (-((δstar - δ) * L)) := by
      rw [Real.rpow_def_of_pos hNpos]; congr 1; dsimp [L]; ring
    have hb1 : capFactor M w (mkSt σ).1.sub = 1 :=
      capFactor_eq_one_of_isAcyclic hM w D hD_acyc (fun e _ => hw e)
    have hprod : edgeWeightProd wl (mkSt σ : StampedSubgraph G (Fin m)) =
        ∏ e : ED, wl e.1 (σ e) := by
      unfold edgeWeightProd
      have hfin : edgeFinset (mkSt σ : StampedSubgraph G (Fin m)) = ED := rfl
      rw [hfin, ← Finset.prod_coe_sort ED]
      apply Finset.prod_congr rfl
      intro ⟨e, he⟩ _
      simp [mkSt, he]
    dsimp only [W]; unfold weightP
    rw [hb1, mul_one, hprod, hexp]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (hpen_le σ)))
      (Finset.prod_nonneg fun e _ => hwl e.1 (σ e))
  have hsum_le : ∑ σ : ED → Fin m, W (mkSt σ) ≤
      rankSum F W (D.edgeSet ∩ (F : Set (Sym2 V))).ncard := by
    unfold rankSum
    rw [← Finset.sum_image (f := W) (g := mkSt) (fun a _ b _ h => hmk_inj h)]
    have hsub : Finset.univ.image mkSt ⊆
        Finset.univ.filter (fun H : ConnStampedSubgraph G (Fin m) =>
          stampedRank F (H : StampedSubgraph G (Fin m)) = (D.edgeSet ∩ (F : Set (Sym2 V))).ncard) := by
      intro H hH
      rcases Finset.mem_image.mp hH with ⟨σ, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk_rank σ⟩
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun H _ _ => weightP_nonneg M c B L w wl hwl H)
  have hmul_le : N ^ (-(δstar - δ)) * (∏ e ∈ ED, w e) ≤ N ^ (1 + δ) := by
    calc
      N ^ (-(δstar - δ)) * (∏ e ∈ ED, w e)
          = N ^ (-(δstar - δ)) * ∑ σ : ED → Fin m, ∏ e : ED, wl e.1 (σ e) := by
        rw [sum_stampings_edgeWeightProd w wl hsum D]
      _ = ∑ σ : ED → Fin m, N ^ (-(δstar - δ)) * ∏ e : ED, wl e.1 (σ e) := Finset.mul_sum _ _ _
      _ ≤ ∑ σ : ED → Fin m, W (mkSt σ) := Finset.sum_le_sum fun σ _ => hterm_ge σ
      _ ≤ rankSum F W (D.edgeSet ∩ (F : Set (Sym2 V))).ncard := hsum_le
      _ ≤ N ^ (1 + δ) := hZ
  have hpos : 0 < N ^ (δstar - δ) := Real.rpow_pos_of_pos hNpos _
  have h1 := mul_le_mul_of_nonneg_left hmul_le hpos.le
  have hleft : N ^ (δstar - δ) * (N ^ (-(δstar - δ)) * ∏ e ∈ ED, w e) = ∏ e ∈ ED, w e := by
    rw [← mul_assoc, ← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero, one_mul]
  have hright : N ^ (δstar - δ) * N ^ (1 + δ) = N ^ (1 + δstar) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  linarith

/-! ### Part 3: Single-edge stamp perturbation bound (Step 3 of `p:selection`) -/

/-- Changing the stamp on a single edge `e` of `H` changes `stampVariation` by at most `2`
(at most the two endpoints of `e` can be degree-2 vertices of `H^{(2)}`, and each such summand
lies in `[0, 1]`). -/
lemma stampVariation_update_diff_le_two {m : ℕ} (H H' : StampedSubgraph G (Fin m))
    (e₀ : Sym2 V) (hsub : H.sub = H'.sub)
    (hst : ∀ e, e ≠ e₀ → H.stamp e = H'.stamp e) :
    |stampVariation H' - stampVariation H| ≤ 2 := by
  unfold stampVariation
  rw [← Finset.sum_sub_distrib]
  have hpt : ∀ v : V, |vertexVariation H' v - vertexVariation H v| ≤
      if v ∈ e₀.toFinset then (1 : ℝ) else 0 := by
    intro v
    by_cases hv : v ∈ e₀.toFinset
    · simp only [hv, ↓reduceIte]
      unfold vertexVariation
      rw [← hsub]
      split_ifs with h3 h2
      · simp
      · -- Both are `|s₁ - s₂| ∈ [0, 1]`, so their difference has abs ≤ 1
        obtain ⟨w₁, w₂, hne, hpair⟩ := Finset.card_eq_two.mp h2
        have hval : ∀ K : StampedSubgraph G (Fin m), K.sub = H.sub →
            (1 / 2 : ℝ) * ∑ u₁ ∈ subNhd (doublePrune H.sub) v,
              ∑ u₂ ∈ subNhd (doublePrune H.sub) v, |normStamp K s(v, u₁) - normStamp K s(v, u₂)| =
              |normStamp K s(v, w₁) - normStamp K s(v, w₂)| := by
          intro K _
          rw [hpair, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
          simp only [sub_self, abs_zero, zero_add, add_zero, abs_sub_comm (normStamp K s(v, w₂))]
          ring
        rw [hval H' hsub.symm, hval H rfl]
        have hbd : ∀ K : StampedSubgraph G (Fin m),
            0 ≤ |normStamp K s(v, w₁) - normStamp K s(v, w₂)| ∧
            |normStamp K s(v, w₁) - normStamp K s(v, w₂)| ≤ 1 := by
          intro K
          refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
            linarith [normStamp_nonneg K s(v, w₁), normStamp_le_one K s(v, w₁),
              normStamp_nonneg K s(v, w₂), normStamp_le_one K s(v, w₂)]
        rw [abs_le]
        exact ⟨by linarith [(hbd H').1, (hbd H).2], by linarith [(hbd H').2, (hbd H).1]⟩
      · simp
    · simp only [hv, ↓reduceIte]
      have heq : vertexVariation H' v = vertexVariation H v := by
        unfold vertexVariation
        rw [← hsub]
        split_ifs with h3 h2
        · rfl
        · congr 1
          apply Finset.sum_congr rfl
          intro w₁ _
          apply Finset.sum_congr rfl
          intro w₂ _
          have hne1 : s(v, w₁) ≠ e₀ := by
            intro h; apply hv; rw [Sym2.mem_toFinset, ← h]; simp
          have hne2 : s(v, w₂) ≠ e₀ := by
            intro h; apply hv; rw [Sym2.mem_toFinset, ← h]; simp
          simp only [normStamp, ← hst _ hne1, ← hst _ hne2]
        · rfl
      rw [heq, sub_self, abs_zero]
  calc
    |∑ v : V, (vertexVariation H' v - vertexVariation H v)|
        ≤ ∑ v : V, |vertexVariation H' v - vertexVariation H v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v : V, if v ∈ e₀.toFinset then (1 : ℝ) else 0 := Finset.sum_le_sum fun v _ => hpt v
    _ = (e₀.toFinset.card : ℝ) := by
      simp only [Finset.sum_boole]
      congr 1; congr 1; ext x; simp
    _ ≤ 2 := by exact_mod_cast sym2_card_toFinset_le e₀

/-! ### Part 4: Proposition `p:selection` via Theorem C (`selection_by_extension_and_deletion`) -/

/-- Proposition `p:selection` of Section 2.9 (unified over cases (i) plain and (ii) seed):
Given the rank-weighted selection law `selectionMass F A R a W` with `W = weightP M c B L w wl`,
cutoff `n`, extension thresholds `T`, cyclic-edge thresholds `s`, and exceptional-time failure
probabilities `p_exc H` on each graph `H`:
the total relative mass of graphs failing any of:
- `g(H) < G_rank`, `d(H) ≤ 100`, `k(H) ≤ n`,
- `extensionWeight F W n H j ≤ T (g(H)) j` for all `j ≤ R - g(H)`,
- `w e ≥ s (g(H))` for all cyclic edges `e` of `H` outside `A`,
- no assigned edge time is exceptional (contributing `p_exc H`),
is bounded by the explicit sum of:
1. the high-rank mass (`g(H) ≥ G_rank`),
2. the large-size tail mass (`d(H) > 100`) bounded via Lemma `l:tails` (`lemma_2_8_tails`),
3. the Theorem C selection cost `selectionBound F A R n a W T s` (`selection_by_extension_and_deletion`),
4. the exceptional-time mass `∑ H, selectionMass H * p_exc H`.
In particular, whenever this total bad mass is at most `1/2`, at least half of the total mass
`selectionZ` remains under `(a)`, `(b)`, `(c)`. -/
theorem proposition_2_9_selection
    [DecidableEq V] [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) (hF : (F : Set (Sym2 V)) ⊆ G.edgeSet)
    (A : G.Subgraph) (G_rank R n : ℕ) (hn : 1 ≤ n)
    {M c B N : ℝ} (hM : 0 < M) (hc : 0 < c) (hB : 0 < B) (hN : 1 < N)
    (hcL : 1 / (c * Real.log N) ≤ 1) (hB2 : 2 / B ≤ 1)
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 < w e) {m : ℕ}
    (wl : Sym2 V → Fin m → ℝ) (hwl : ∀ e l, 0 ≤ wl e l)
    (hsum : ∀ e, ∑ l : Fin m, wl e l = w e)
    (a : ℕ → ℝ) (ha0 : ∀ g, 0 ≤ a g) (ha_max : ∀ g ≤ R, a g ≤ N)
    (T : ℕ → ℕ → ℝ) (hT : ∀ g j, 0 < T g j)
    (s : ℕ → ℝ) (hs : ∀ g, 0 ≤ s g)
    (p_exc : ConnStampedSubgraph G (Fin m) → ℝ) (_hp0 : ∀ H, 0 ≤ p_exc H)
    (hZpos : 0 < selectionZ F A R a (weightP (G := G) M c B (Real.log N) w wl))
    (hZ2 : ∀ j ≤ R,
      rankSum F (weightP (G := G) M c B (Real.log N) w wl) j ≤ N ^ (2 : ℝ))
    (hsize_n : ∀ H : ConnStampedSubgraph G (Fin m),
      graphSizeD c B (Real.log N) (H : StampedSubgraph G (Fin m)) ≤ 100 →
      edgeCount (H : StampedSubgraph G (Fin m)) ≤ n) :
    let W := weightP (G := G) M c B (Real.log N) w wl
    let Z := selectionZ F A R a W
    let Good : ConnStampedSubgraph G (Fin m) → Prop := fun H =>
      A ≤ H.1.sub ∧
      stampedRank F (H : StampedSubgraph G (Fin m)) < G_rank ∧
      graphSizeD c B (Real.log N) (H : StampedSubgraph G (Fin m)) ≤ 100 ∧
      (∀ j ≤ R - stampedRank F (H : StampedSubgraph G (Fin m)),
        extensionWeight F W n H j ≤ T (stampedRank F (H : StampedSubgraph G (Fin m))) j) ∧
      (∀ e ∈ cyclicEdgesOutside A H, s (stampedRank F (H : StampedSubgraph G (Fin m))) ≤ w e)
    1 - (∑ H : ConnStampedSubgraph G (Fin m),
          if Good H then selectionMass F A R a W H * (1 - p_exc H) else 0)
      ≤ (∑ g ∈ Finset.Icc G_rank R, a g * specifiedRankSum F A W g) / Z +
        (N * (((R : ℝ) + 1) ^ 2 * N ^ (4 - (100 : ℝ) ^ 2 / 100))) / Z +
        selectionBound F A R n a W T s +
        (∑ H : ConnStampedSubgraph G (Fin m),
          if Good H then selectionMass F A R a W H * p_exc H else 0) := by
  intro W Z Good
  have hW0 : ∀ H, 0 ≤ W H := fun H => weightP_nonneg M c B (Real.log N) w wl hwl H
  have hdel : DeletionHypothesis (G := G) (S := Fin m) W w :=
    weightP_deletionHypothesis hM hc hB (Real.log_pos hN) w (fun e => (hw e).le) wl hwl hsum
  have hsel := selection_by_extension_and_deletion F hF A R n hn a ha0 W hW0 hZpos T hT s hs w hw hdel
  have htail := lemma_2_8_tails F hM hc hB hN hcL hB2 w (fun e => (hw e).le) wl hwl R 100 le_rfl hZ2
  -- Total mass of `selectionMass` is 1
  have hsum_mass : ∑ H : ConnStampedSubgraph G (Fin m), selectionMass F A R a W H = 1 := by
    have hnum : ∑ H : ConnStampedSubgraph G (Fin m),
        (if A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R then
          a (stampedRank F (H : StampedSubgraph G (Fin m))) * W H else 0) = Z := by
      unfold Z selectionZ specifiedRankSum
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro H _
      by_cases hA : A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R
      · simp only [hA, and_self, ↓reduceIte]
        have hmem : stampedRank F (H : StampedSubgraph G (Fin m)) ∈ Finset.range (R + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le hA.2)
        rw [Finset.sum_eq_single (stampedRank F (H : StampedSubgraph G (Fin m)))]
        · simp
        · intro g _ hne; simp [hne.symm]
        · intro hnot; exact absurd hmem hnot
      · simp only [hA, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro g hg
        have hgR : g ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg)
        split_ifs with h
        · exfalso; exact hA ⟨h.1, h.2 ▸ hgR⟩
        · simp
    unfold selectionMass
    change (∑ H : ConnStampedSubgraph G (Fin m),
      if A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R then
        a (stampedRank F (H : StampedSubgraph G (Fin m))) * W H / Z
      else 0) = 1
    have hdiv : ∀ H : ConnStampedSubgraph G (Fin m),
        (if A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R then
          a (stampedRank F (H : StampedSubgraph G (Fin m))) * W H / Z else 0) =
        (if A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R then
          a (stampedRank F (H : StampedSubgraph G (Fin m))) * W H else 0) / Z := fun H => by
      split_ifs <;> simp
    simp_rw [hdiv]
    rw [← Finset.sum_div, hnum, div_self hZpos.ne']
  -- Split `1 - ∑_{Good} mass * (1 - p_exc)` into `(∑_{¬Good} mass) + (∑_{Good} mass * p_exc)`
  have hLHS : 1 - (∑ H : ConnStampedSubgraph G (Fin m),
      if Good H then selectionMass F A R a W H * (1 - p_exc H) else 0) =
      (∑ H : ConnStampedSubgraph G (Fin m), if ¬ Good H then selectionMass F A R a W H else 0) +
      (∑ H : ConnStampedSubgraph G (Fin m), if Good H then selectionMass F A R a W H * p_exc H else 0) := by
    nth_rw 1 [← hsum_mass]
    have hpt : ∀ H : ConnStampedSubgraph G (Fin m),
        selectionMass F A R a W H -
          (if Good H then selectionMass F A R a W H * (1 - p_exc H) else 0) =
        (if ¬ Good H then selectionMass F A R a W H else 0) +
          (if Good H then selectionMass F A R a W H * p_exc H else 0) := by
      intro H; by_cases h : Good H
      · simp [h]; ring
      · simp [h]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun H _ => hpt H
  rw [hLHS]
  -- Bound `∑_{¬Good} mass` by union of 3 events: (1) `g ≥ G_rank`, (2) `d > 100`, (3) `selectionBad`
  have hbad_union : ∑ H : ConnStampedSubgraph G (Fin m),
      (if ¬ Good H then selectionMass F A R a W H else 0) ≤
      (∑ g ∈ Finset.Icc G_rank R, a g * specifiedRankSum F A W g) / Z +
      (N * (((R : ℝ) + 1) ^ 2 * N ^ (4 - (100 : ℝ) ^ 2 / 100))) / Z +
      selectionBadMass F A R n a W T s w := by
    -- Pointwise union bound for every `H`:
    have hmass_nonneg : ∀ H, 0 ≤ selectionMass F A R a W H := by
      intro H; unfold selectionMass; split_ifs
      · exact div_nonneg (mul_nonneg (ha0 _) (hW0 H)) hZpos.le
      · exact le_rfl
    have hpt : ∀ H : ConnStampedSubgraph G (Fin m),
        (if ¬ Good H then selectionMass F A R a W H else 0) ≤
        (if A ≤ H.1.sub ∧ G_rank ≤ stampedRank F (H : StampedSubgraph G (Fin m)) ∧
            stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R
          then selectionMass F A R a W H else 0) +
        (if stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R ∧
            100 ≤ graphSizeD c B (Real.log N) (H : StampedSubgraph G (Fin m))
          then N * W H / Z else 0) +
        (if selectionBad F A R n W T s w H then selectionMass F A R a W H else 0) := by
      intro H
      by_cases hGood : Good H
      · simp only [hGood, not_true_eq_false, ↓reduceIte]
        have h1 : 0 ≤ if A ≤ H.1.sub ∧ G_rank ≤ stampedRank F (H : StampedSubgraph G (Fin m)) ∧
            stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R
            then selectionMass F A R a W H else 0 := by split_ifs <;> [exact hmass_nonneg H; exact le_rfl]
        have h2 : 0 ≤ if stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R ∧
            100 ≤ graphSizeD c B (Real.log N) (H : StampedSubgraph G (Fin m))
            then N * W H / Z else 0 := by split_ifs <;> [exact div_nonneg (mul_nonneg (by linarith) (hW0 H)) hZpos.le; exact le_rfl]
        have h3 : 0 ≤ if selectionBad F A R n W T s w H then selectionMass F A R a W H else 0 := by
          split_ifs <;> [exact hmass_nonneg H; exact le_rfl]
        linarith
      · simp only [hGood, not_false_eq_true, ↓reduceIte]
        by_cases hAR : A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R
        · by_cases hG : G_rank ≤ stampedRank F (H : StampedSubgraph G (Fin m))
          · have h1 : (if A ≤ H.1.sub ∧ G_rank ≤ stampedRank F (H : StampedSubgraph G (Fin m)) ∧
                stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R
                then selectionMass F A R a W H else 0) = selectionMass F A R a W H := by
              simp [hAR.1, hG, hAR.2]
            have h2 : 0 ≤ if stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R ∧
                100 ≤ graphSizeD c B (Real.log N) (H : StampedSubgraph G (Fin m))
                then N * W H / Z else 0 := by split_ifs <;> [exact div_nonneg (mul_nonneg (by linarith) (hW0 H)) hZpos.le; exact le_rfl]
            have h3 : 0 ≤ if selectionBad F A R n W T s w H then selectionMass F A R a W H else 0 := by
              split_ifs <;> [exact hmass_nonneg H; exact le_rfl]
            linarith
          · by_cases hd100 : 100 < graphSizeD c B (Real.log N) (H : StampedSubgraph G (Fin m))
            · have h2 : (if stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R ∧
                  100 ≤ graphSizeD c B (Real.log N) (H : StampedSubgraph G (Fin m))
                  then N * W H / Z else 0) = N * W H / Z := by
                simp [hAR.2, hd100.le]
              have hm_le : selectionMass F A R a W H ≤ N * W H / Z := by
                unfold selectionMass
                simp only [hAR, and_self, ↓reduceIte]
                exact div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (ha_max _ hAR.2) (hW0 H)) hZpos.le
              have h1 : 0 ≤ if A ≤ H.1.sub ∧ G_rank ≤ stampedRank F (H : StampedSubgraph G (Fin m)) ∧
                  stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R
                  then selectionMass F A R a W H else 0 := by split_ifs <;> [exact hmass_nonneg H; exact le_rfl]
              have h3 : 0 ≤ if selectionBad F A R n W T s w H then selectionMass F A R a W H else 0 := by
                split_ifs <;> [exact hmass_nonneg H; exact le_rfl]
              linarith
            · have hkn : edgeCount (H : StampedSubgraph G (Fin m)) ≤ n :=
                hsize_n H (not_lt.mp hd100)
              have hbad : selectionBad F A R n W T s w H := by
                by_contra hnotbad
                apply hGood
                refine ⟨hAR.1, not_le.mp hG, not_lt.mp hd100, ?_, ?_⟩
                · intro j hj
                  by_contra hgt
                  exact hnotbad (Or.inl ⟨hAR.1, hkn, hAR.2, j, hj, not_le.mp hgt⟩)
                · intro e he
                  by_contra hlt
                  exact hnotbad (Or.inr ⟨hAR.1, hkn, hAR.2, e, he, not_le.mp hlt⟩)
              simp only [hbad, ↓reduceIte]
              have h1 : 0 ≤ if A ≤ H.1.sub ∧ G_rank ≤ stampedRank F (H : StampedSubgraph G (Fin m)) ∧
                  stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R
                  then selectionMass F A R a W H else 0 := by split_ifs <;> [exact hmass_nonneg H; exact le_rfl]
              have h2 : 0 ≤ if stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R ∧
                  100 ≤ graphSizeD c B (Real.log N) (H : StampedSubgraph G (Fin m))
                  then N * W H / Z else 0 := by split_ifs <;> [exact div_nonneg (mul_nonneg (by linarith) (hW0 H)) hZpos.le; exact le_rfl]
              linarith
        · have hm0 : selectionMass F A R a W H = 0 := by unfold selectionMass; simp [hAR]
          have h1 : 0 ≤ if A ≤ H.1.sub ∧ G_rank ≤ stampedRank F (H : StampedSubgraph G (Fin m)) ∧
              stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R
              then selectionMass F A R a W H else 0 := by split_ifs <;> [exact hmass_nonneg H; exact le_rfl]
          have h2 : 0 ≤ if stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R ∧
              100 ≤ graphSizeD c B (Real.log N) (H : StampedSubgraph G (Fin m))
              then N * W H / Z else 0 := by split_ifs <;> [exact div_nonneg (mul_nonneg (by linarith) (hW0 H)) hZpos.le; exact le_rfl]
          have h3 : 0 ≤ if selectionBad F A R n W T s w H then selectionMass F A R a W H else 0 := by
            split_ifs <;> [exact hmass_nonneg H; exact le_rfl]
          linarith
    calc
      ∑ H : ConnStampedSubgraph G (Fin m), (if ¬ Good H then selectionMass F A R a W H else 0)
          ≤ (∑ H : ConnStampedSubgraph G (Fin m),
              if A ≤ H.1.sub ∧ G_rank ≤ stampedRank F (H : StampedSubgraph G (Fin m)) ∧
                stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R
              then selectionMass F A R a W H else 0) +
            (∑ H : ConnStampedSubgraph G (Fin m),
              if stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R ∧
                100 ≤ graphSizeD c B (Real.log N) (H : StampedSubgraph G (Fin m))
              then N * W H / Z else 0) +
            (∑ H : ConnStampedSubgraph G (Fin m),
              if selectionBad F A R n W T s w H then selectionMass F A R a W H else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun H _ => hpt H
      _ ≤ (∑ g ∈ Finset.Icc G_rank R, a g * specifiedRankSum F A W g) / Z +
          (N * (((R : ℝ) + 1) ^ 2 * N ^ (4 - (100 : ℝ) ^ 2 / 100))) / Z +
          selectionBadMass F A R n a W T s w := by
        refine add_le_add (add_le_add ?_ ?_) (le_of_eq rfl)
        · -- High-rank sum
          have hhi : (∑ H : ConnStampedSubgraph G (Fin m),
              if A ≤ H.1.sub ∧ G_rank ≤ stampedRank F (H : StampedSubgraph G (Fin m)) ∧
                stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R
              then selectionMass F A R a W H else 0) =
              (∑ g ∈ Finset.Icc G_rank R, a g * specifiedRankSum F A W g) / Z := by
            unfold specifiedRankSum
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm, Finset.sum_div]
            apply Finset.sum_congr rfl
            intro H _
            unfold selectionMass
            by_cases h : A ≤ H.1.sub ∧ G_rank ≤ stampedRank F (H : StampedSubgraph G (Fin m)) ∧
                stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R
            · simp only [h, and_self, ↓reduceIte]
              rw [Finset.sum_eq_single (stampedRank F (H : StampedSubgraph G (Fin m)))]
              · simp; rfl
              · intro g _ hne; simp [hne.symm]
              · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨h.2.1, h.2.2⟩) hnot
            · simp only [h, ↓reduceIte]
              symm
              rw [div_eq_zero_iff]
              left
              apply Finset.sum_eq_zero
              intro g hg
              rw [Finset.mem_Icc] at hg
              split_ifs with hcnd
              · exfalso; exact h ⟨hcnd.1, hcnd.2 ▸ hg.1, hcnd.2 ▸ hg.2⟩
              · simp
          exact le_of_eq hhi
        · -- Tail sum via `lemma_2_8_tails`
          have hrew : (∑ H : ConnStampedSubgraph G (Fin m),
              if stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R ∧
                100 ≤ graphSizeD c B (Real.log N) (H : StampedSubgraph G (Fin m))
              then N * W H / Z else 0) =
              (N * ∑ H : ConnStampedSubgraph G (Fin m),
                if stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R ∧
                  100 ≤ graphSizeD c B (Real.log N) (H : StampedSubgraph G (Fin m))
                then W H else 0) / Z := by
            rw [Finset.mul_sum, Finset.sum_div]
            apply Finset.sum_congr rfl
            intro H _; split_ifs <;> simp
          rw [hrew]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left htail (by linarith)) hZpos.le
  linarith

/-! ### Part 5: Seed lower bound `(eq:seedlower)` and one-edge extensions `(eq:boundarysum)`–`(eq:inside)` -/

/-- Equation `(eq:seedlower)` of Section 2.9:
For a fixed connected unstamped subgraph `A` with `g(A) ≤ R` and tilt `a (g(A)) = 1` (with `a ≥ 0`),
summing `weightP` over just the stampings of `A` gives
`selectionZ F A R a W ≥ N^(-ε) * capFactor M w A * ∏_{e ∈ E(A)} w e`
whenever the penalty exponent on `A` satisfies `k(A)² / (c² L) + 4 L k(A)² / B² ≤ ε L`. -/
theorem seed_sum_lower_bound
    [DecidableEq V] [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) (A : G.Subgraph) (hA_conn : A.Connected)
    (R : ℕ)
    (hA_rank : (A.edgeSet.ncard + 1 - Nat.card A.verts) +
        (A.edgeSet ∩ (F : Set (Sym2 V))).ncard ≤ R)
    {M c B N ε : ℝ} (_hM : 0 < M) (_hc : 0 < c) (_hB : 0 < B) (hN : 1 < N)
    (w : Sym2 V → ℝ) {m : ℕ}
    (wl : Sym2 V → Fin m → ℝ) (hwl : ∀ e l, 0 ≤ wl e l)
    (hsum : ∀ e, ∑ l : Fin m, wl e l = w e)
    (a : ℕ → ℝ) (ha0 : ∀ g, 0 ≤ a g)
    (haA : a ((A.edgeSet.ncard + 1 - Nat.card A.verts) +
        (A.edgeSet ∩ (F : Set (Sym2 V))).ncard) = 1)
    (hpen : (A.edgeSet.ncard : ℝ) ^ 2 / (c ^ 2 * Real.log N) +
        4 * Real.log N * (A.edgeSet.ncard : ℝ) ^ 2 / B ^ 2 ≤ ε * Real.log N) :
    let W := weightP (G := G) M c B (Real.log N) w wl
    N ^ (-ε) * (capFactor M w A * ∏ e ∈ (Set.toFinite A.edgeSet).toFinset, w e) ≤
      selectionZ F A R a W := by
  intro W
  set gA : ℕ := (A.edgeSet.ncard + 1 - Nat.card A.verts) +
      (A.edgeSet ∩ (F : Set (Sym2 V))).ncard
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hLpos : 0 < Real.log N := Real.log_pos hN
  have hW0 : ∀ H, 0 ≤ W H := fun H => weightP_nonneg M c B (Real.log N) w wl hwl H
  let EA : Finset (Sym2 V) := (Set.toFinite A.edgeSet).toFinset
  let toConn : (EA → Fin m) → ConnStampedSubgraph G (Fin m) := fun σ =>
    ⟨{ sub := A
       stamp := fun e => if h : e ∈ EA then some (σ ⟨e, h⟩) else none
       stamp_support := fun e => by
         by_cases h : e ∈ EA
         · simp only [h, ↓reduceDIte, ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
           exact (Set.Finite.mem_toFinset _).mp h
         · simp only [h, ↓reduceDIte, ne_eq, not_true_eq_false, false_iff]
           exact fun hm => h ((Set.Finite.mem_toFinset _).mpr hm) },
     hA_conn⟩
  have htoConn_inj : Function.Injective toConn := by
    intro σ₁ σ₂ hEq
    funext ⟨e, he⟩
    have hst := congrArg (fun H : ConnStampedSubgraph G (Fin m) => H.1.stamp e) hEq
    simp only [toConn, he, ↓reduceDIte, Option.some.injEq] at hst
    exact hst
  have hrank_eq : ∀ σ : EA → Fin m,
      stampedRank F (toConn σ : StampedSubgraph G (Fin m)) = gA := by
    intro σ
    rw [stampedRank_eq_cycleRank_add F (toConn σ)]
    unfold cycleRank gA
    rw [edgeCount_eq_ncard, vertexCount_eq_natCard]
    rfl
  -- Lower bound `selectionZ` by the `g = gA` term
  have hZ_ge_g : specifiedRankSum F A W gA ≤ selectionZ F A R a W := by
    unfold selectionZ
    have hmem : gA ∈ Finset.range (R + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hA_rank)
    have hterm : a gA * specifiedRankSum F A W gA ≤
        ∑ g ∈ Finset.range (R + 1), a g * specifiedRankSum F A W g :=
      Finset.single_le_sum (fun g _ => mul_nonneg (ha0 g)
        (Finset.sum_nonneg fun H _ => by split_ifs <;> [exact hW0 H; exact le_rfl])) hmem
    rwa [haA, one_mul] at hterm
  -- Lower bound `specifiedRankSum` by summing over `Finset.univ.image toConn`
  have hspec_ge : (∑ σ : EA → Fin m, W (toConn σ)) ≤
      specifiedRankSum F A W gA := by
    unfold specifiedRankSum
    calc ∑ σ : EA → Fin m, W (toConn σ)
        = ∑ H ∈ (Finset.univ : Finset (EA → Fin m)).image toConn,
            (if A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G (Fin m)) = gA
             then W H else 0) := by
          rw [Finset.sum_image (fun σ₁ _ σ₂ _ h => htoConn_inj h)]
          apply Finset.sum_congr rfl
          intro σ _
          have hcond : A ≤ (toConn σ).1.sub ∧
              stampedRank F (toConn σ : StampedSubgraph G (Fin m)) = gA :=
            ⟨le_rfl, hrank_eq σ⟩
          simp [hcond]
      _ ≤ ∑ H : ConnStampedSubgraph G (Fin m),
            (if A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G (Fin m)) = gA
             then W H else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun H _ _ => by split_ifs <;> [exact hW0 H; exact le_rfl])
  -- Each `W (toConn σ)` is bounded below by `N^(-ε) * capFactor M w A * edgeWeightProd wl (toConn σ)`
  have hN_exp : N ^ (-ε) = Real.exp (-(ε * Real.log N)) := by
    rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
  have hterm_ge : ∀ σ : EA → Fin m,
      N ^ (-ε) * capFactor M w A * edgeWeightProd wl (toConn σ : StampedSubgraph G (Fin m)) ≤
        W (toConn σ) := by
    intro σ
    unfold W weightP
    have hS_le : penaltyS c B (Real.log N) (toConn σ : StampedSubgraph G (Fin m)) ≤ ε * Real.log N := by
      unfold penaltyS
      have hk : edgeCount (toConn σ : StampedSubgraph G (Fin m)) = A.edgeSet.ncard :=
        edgeCount_eq_ncard _
      have hu : stampVariation (toConn σ : StampedSubgraph G (Fin m)) ≤ 2 * (A.edgeSet.ncard : ℝ) := by
        simpa [hk] using stampVariation_le_two_mul_edgeCount (toConn σ : StampedSubgraph G (Fin m))
      have hu_nn : 0 ≤ stampVariation (toConn σ : StampedSubgraph G (Fin m)) := stampVariation_nonneg _
      have hu_sq : stampVariation (toConn σ : StampedSubgraph G (Fin m)) ^ 2 ≤
          4 * (A.edgeSet.ncard : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ hu_nn hu 2; linarith
      have hdiv : Real.log N * stampVariation (toConn σ : StampedSubgraph G (Fin m)) ^ 2 / B ^ 2 ≤
          4 * Real.log N * (A.edgeSet.ncard : ℝ) ^ 2 / B ^ 2 := by
        have h1 : Real.log N * stampVariation (toConn σ : StampedSubgraph G (Fin m)) ^ 2 ≤
            4 * Real.log N * (A.edgeSet.ncard : ℝ) ^ 2 := by nlinarith
        exact div_le_div_of_nonneg_right h1 (sq_nonneg B)
      rw [hk]; linarith
    have hexp_le : N ^ (-ε) ≤
        Real.exp (-penaltyS c B (Real.log N) (toConn σ : StampedSubgraph G (Fin m))) := by
      rw [hN_exp]
      exact Real.exp_le_exp.mpr (by linarith)
    have hprod_nn : 0 ≤ edgeWeightProd wl (toConn σ : StampedSubgraph G (Fin m)) :=
      edgeWeightProd_nonneg wl hwl _
    have hcap_nn : 0 ≤ capFactor M w A := (capFactor_pos M w A).le
    have h1 := mul_le_mul_of_nonneg_right hexp_le hcap_nn
    exact mul_le_mul_of_nonneg_right h1 hprod_nn
  have hsum_σ : ∑ σ : EA → Fin m, edgeWeightProd wl (toConn σ : StampedSubgraph G (Fin m)) =
      ∏ e ∈ EA, w e := by
    have hEq : ∀ σ : EA → Fin m,
        edgeWeightProd wl (toConn σ : StampedSubgraph G (Fin m)) =
          ∏ e : EA, wl e.1 (σ e) := by
      intro σ
      unfold edgeWeightProd
      have hEF : edgeFinset (toConn σ : StampedSubgraph G (Fin m)) = EA := by
        ext e; simp [EA, mem_edgeFinset, toConn]
      rw [hEF, ← Finset.prod_attach EA]
      apply Finset.prod_congr rfl
      intro ⟨e, he⟩ _
      simp [toConn, he]
    simp_rw [hEq]
    rw [← Fintype.prod_sum (fun (e : EA) (l : Fin m) => wl e.1 l)]
    simp_rw [hsum]
    exact Finset.prod_attach EA w
  have hsum_ge : N ^ (-ε) * (capFactor M w A * ∏ e ∈ EA, w e) ≤ ∑ σ : EA → Fin m, W (toConn σ) := by
    calc N ^ (-ε) * (capFactor M w A * ∏ e ∈ EA, w e)
        = (N ^ (-ε) * capFactor M w A) * ∑ σ : EA → Fin m,
            edgeWeightProd wl (toConn σ : StampedSubgraph G (Fin m)) := by rw [hsum_σ, mul_assoc]
      _ = ∑ σ : EA → Fin m,
            N ^ (-ε) * capFactor M w A * edgeWeightProd wl (toConn σ : StampedSubgraph G (Fin m)) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ σ : EA → Fin m, W (toConn σ) := Finset.sum_le_sum fun σ _ => hterm_ge σ
  exact hsum_ge.trans (hspec_ge.trans hZ_ge_g)

/-- One-edge extension corollary (`eq:boundarysum`, `eq:outside`, `eq:inside`) of Section 2.9:
Given a connected stamped graph `H` of positive weight `W H > 0` with `k(H) + 1 ≤ n`, and a finite
set `S_j` of missing edges `e ∈ G.edgeSet \ H.edgeSet` touching `H.verts` with common rank
increment `j_val` (so adding `e` with any stamp `l` yields a connected stamped graph `H_e(l)` of
rank `g(H) + j_val`, penalty increase `S(H_e(l)) - S(H) ≤ ε log N`, and capacity ratio
`b(H_e) / b(H) ≥ cap_e`), we have
`∑_{e ∈ S_j} cap_e * w_e ≤ N^ε * extensionWeight F W n H j_val`.
When `extensionWeight F W n H j_val ≤ N^{ε - α j_val}`, this gives `≤ N^{2ε - α j_val}`, and in
particular `w_e ≤ N^{2ε}` for fresh-vertex edges (`j_val = 0`, `cap_e = 1`) and
`min(w_e, M) ≤ N^{2ε - α}` for internal edges (`j_val ≥ 1`, `cap_e = min 1 (M / w_e)`). -/
theorem one_edge_extension_boundary_sum
    [DecidableEq V] [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) (n j_val : ℕ)
    {M c B N ε : ℝ} (_hM : 0 < M) (hN : 1 < N)
    (w : Sym2 V → ℝ) {m : ℕ}
    (wl : Sym2 V → Fin m → ℝ) (hwl : ∀ e l, 0 ≤ wl e l)
    (hsum : ∀ e, ∑ l : Fin m, wl e l = w e)
    (H : ConnStampedSubgraph G (Fin m))
    (hWH_pos : 0 < weightP (G := G) M c B (Real.log N) w wl H)
    (hkH : edgeCount (H : StampedSubgraph G (Fin m)) + 1 ≤ n)
    (S_j : Finset (Sym2 V))
    (hS_miss : ∀ e ∈ S_j, e ∉ (H : StampedSubgraph G (Fin m)).sub.edgeSet)
    (extGraph : ∀ e ∈ S_j, Fin m → ConnStampedSubgraph G (Fin m))
    (hext_le : ∀ e (he : e ∈ S_j) l, (H : StampedSubgraph G (Fin m)) ≤ extGraph e he l)
    (hext_edges : ∀ e (he : e ∈ S_j) l,
      edgeFinset (extGraph e he l : StampedSubgraph G (Fin m)) =
        insert e (edgeFinset (H : StampedSubgraph G (Fin m))))
    (hext_stamp : ∀ e (he : e ∈ S_j) l, (extGraph e he l).1.stamp e = l)
    (hext_rank : ∀ e (he : e ∈ S_j) l,
      stampedRank F (extGraph e he l : StampedSubgraph G (Fin m)) =
        stampedRank F (H : StampedSubgraph G (Fin m)) + j_val)
    (cap_e : Sym2 V → ℝ) (hcap_nn : ∀ e ∈ S_j, 0 ≤ cap_e e)
    (hcap_ratio : ∀ e (he : e ∈ S_j) l,
      cap_e e * capFactor M w H.1.sub ≤ capFactor M w (extGraph e he l).1.sub)
    (hpen_inc : ∀ e (he : e ∈ S_j) l,
      penaltyS c B (Real.log N) (extGraph e he l : StampedSubgraph G (Fin m)) -
        penaltyS c B (Real.log N) (H : StampedSubgraph G (Fin m)) ≤ ε * Real.log N) :
    let W := weightP (G := G) M c B (Real.log N) w wl
    ∑ e ∈ S_j, cap_e e * w e ≤ N ^ ε * extensionWeight F W n H j_val := by
  intro W
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hW0 : ∀ H', 0 ≤ W H' := fun H' => weightP_nonneg M c B (Real.log N) w wl hwl H'
  -- Map `p : S_j × Fin m` to `extGraph p.1.1 p.1.2 p.2` and prove injectivity
  let φ : {e // e ∈ S_j} × Fin m → ConnStampedSubgraph G (Fin m) :=
    fun p => extGraph p.1.1 p.1.2 p.2
  have hφ_inj : Function.Injective φ := by
    intro ⟨⟨e₁, he₁⟩, l₁⟩ ⟨⟨e₂, he₂⟩, l₂⟩ hEq
    have hE := congrArg (fun K : ConnStampedSubgraph G (Fin m) =>
      edgeFinset (K : StampedSubgraph G (Fin m))) hEq
    rw [hext_edges e₁ he₁ l₁, hext_edges e₂ he₂ l₂] at hE
    have he₁_not : e₁ ∉ edgeFinset (H : StampedSubgraph G (Fin m)) := by
      rw [mem_edgeFinset]; exact hS_miss e₁ he₁
    have he₂_not : e₂ ∉ edgeFinset (H : StampedSubgraph G (Fin m)) := by
      rw [mem_edgeFinset]; exact hS_miss e₂ he₂
    have he_eq : e₁ = e₂ := by
      have hmem : e₁ ∈ insert e₂ (edgeFinset (H : StampedSubgraph G (Fin m))) := by
        rw [← hE]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hmem with rfl | hH
      · rfl
      · exact absurd hH he₁_not
    subst he_eq
    have hl := congrArg (fun K : ConnStampedSubgraph G (Fin m) => K.1.stamp e₁) hEq
    simp only [φ, hext_stamp, Option.some.injEq] at hl
    subst hl
    rfl
  -- Lower bound each `W (φ p) / W H` by `N^(-ε) * cap_e e * wl e l`
  have hN_exp : N ^ (-ε) = Real.exp (-(ε * Real.log N)) := by
    rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
  have hterm : ∀ p : {e // e ∈ S_j} × Fin m,
      N ^ (-ε) * (cap_e p.1.1 * wl p.1.1 p.2) ≤ W (φ p) / W H := by
    intro ⟨⟨e, he⟩, l⟩
    rw [le_div_iff₀ hWH_pos]
    unfold W weightP φ
    have hnotH : e ∉ edgeFinset (H : StampedSubgraph G (Fin m)) := by
      rw [mem_edgeFinset]; exact hS_miss e he
    have hprod_eq : edgeWeightProd wl (extGraph e he l : StampedSubgraph G (Fin m)) =
        wl e l * edgeWeightProd wl (H : StampedSubgraph G (Fin m)) := by
      unfold edgeWeightProd
      rw [hext_edges e he l, Finset.prod_insert hnotH, hext_stamp e he l]
      congr 1
      apply Finset.prod_congr rfl
      intro e' he'
      have he'_mem : (H : StampedSubgraph G (Fin m)).stamp e' ≠ none :=
        (H.1.stamp_support e').mpr (mem_edgeFinset.mp he')
      rw [(hext_le e he l).2 e' he'_mem]
    have hexp_le : N ^ (-ε) * Real.exp (-penaltyS c B (Real.log N) (H : StampedSubgraph G (Fin m))) ≤
        Real.exp (-penaltyS c B (Real.log N) (extGraph e he l : StampedSubgraph G (Fin m))) := by
      rw [hN_exp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hpen_inc e he l])
    have hcap := hcap_ratio e he l
    have hprod_nn : 0 ≤ edgeWeightProd wl (H : StampedSubgraph G (Fin m)) :=
      edgeWeightProd_nonneg wl hwl _
    have hwl_nn : 0 ≤ wl e l := hwl e l
    have hcap_nn' : 0 ≤ cap_e e := hcap_nn e he
    have hcapH_nn : 0 ≤ capFactor M w H.1.sub := (capFactor_pos M w H.1.sub).le
    rw [hprod_eq]
    calc N ^ (-ε) * (cap_e e * wl e l) *
          (Real.exp (-penaltyS c B (Real.log N) (H : StampedSubgraph G (Fin m))) *
            capFactor M w H.1.sub * edgeWeightProd wl (H : StampedSubgraph G (Fin m)))
        = (N ^ (-ε) * Real.exp (-penaltyS c B (Real.log N) (H : StampedSubgraph G (Fin m)))) *
          (cap_e e * capFactor M w H.1.sub) *
          (wl e l * edgeWeightProd wl (H : StampedSubgraph G (Fin m))) := by ring
      _ ≤ Real.exp (-penaltyS c B (Real.log N) (extGraph e he l : StampedSubgraph G (Fin m))) *
          capFactor M w (extGraph e he l).1.sub *
          (wl e l * edgeWeightProd wl (H : StampedSubgraph G (Fin m))) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hwl_nn hprod_nn)
          exact mul_le_mul hexp_le hcap (mul_nonneg hcap_nn' hcapH_nn) (Real.exp_pos _).le
  -- Sum over `p : {e // e ∈ S_j} × Fin m` inside `extensionWeight F W n H j_val`
  have hsum_le : N ^ (-ε) * (∑ e ∈ S_j, cap_e e * w e) ≤ extensionWeight F W n H j_val := by
    have hLHS : N ^ (-ε) * (∑ e ∈ S_j, cap_e e * w e) =
        ∑ p : {e // e ∈ S_j} × Fin m, N ^ (-ε) * (cap_e p.1.1 * wl p.1.1 p.2) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      conv_lhs => rw [← Finset.sum_attach S_j]
      apply Finset.sum_congr rfl
      intro ⟨e, he⟩ _
      rw [← hsum e, Finset.mul_sum, Finset.mul_sum]
    rw [hLHS]
    unfold extensionWeight
    calc ∑ p : {e // e ∈ S_j} × Fin m, N ^ (-ε) * (cap_e p.1.1 * wl p.1.1 p.2)
        ≤ ∑ p : {e // e ∈ S_j} × Fin m, W (φ p) / W H :=
          Finset.sum_le_sum fun p _ => hterm p
      _ = ∑ H' ∈ (Finset.univ : Finset ({e // e ∈ S_j} × Fin m)).image φ,
            (if (H : StampedSubgraph G (Fin m)) ≤ H' ∧
                edgeCount (H' : StampedSubgraph G (Fin m)) ≤ n ∧
                stampedRank F (H' : StampedSubgraph G (Fin m)) =
                  stampedRank F (H : StampedSubgraph G (Fin m)) + j_val
             then W H' / W H else 0) := by
          rw [Finset.sum_image (fun p₁ _ p₂ _ h => hφ_inj h)]
          apply Finset.sum_congr rfl
          intro ⟨⟨e, he⟩, l⟩ _
          have hnotH : e ∉ edgeFinset (H : StampedSubgraph G (Fin m)) := by
            rw [mem_edgeFinset]; exact hS_miss e he
          have hk_le : edgeCount (extGraph e he l : StampedSubgraph G (Fin m)) ≤ n := by
            rw [edgeCount_eq_card_edgeFinset, hext_edges e he l, Finset.card_insert_of_notMem hnotH,
              ← edgeCount_eq_card_edgeFinset]
            exact hkH
          have hcond : (H : StampedSubgraph G (Fin m)) ≤ extGraph e he l ∧
              edgeCount (extGraph e he l : StampedSubgraph G (Fin m)) ≤ n ∧
              stampedRank F (extGraph e he l : StampedSubgraph G (Fin m)) =
                stampedRank F (H : StampedSubgraph G (Fin m)) + j_val :=
            ⟨hext_le e he l, hk_le, hext_rank e he l⟩
          simp [φ, hcond]
      _ ≤ ∑ H' : ConnStampedSubgraph G (Fin m),
            (if (H : StampedSubgraph G (Fin m)) ≤ H' ∧
                edgeCount (H' : StampedSubgraph G (Fin m)) ≤ n ∧
                stampedRank F (H' : StampedSubgraph G (Fin m)) =
                  stampedRank F (H : StampedSubgraph G (Fin m)) + j_val
             then W H' / W H else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun H' _ _ => by split_ifs <;> [exact div_nonneg (hW0 H') hWH_pos.le; exact le_rfl])
  -- Multiply both sides by `N^ε > 0`
  have hmul := mul_le_mul_of_nonneg_left hsum_le (Real.rpow_pos_of_pos hNpos ε).le
  have hcancel : N ^ ε * (N ^ (-ε) * ∑ e ∈ S_j, cap_e e * w e) = ∑ e ∈ S_j, cap_e e * w e := by
    rw [← mul_assoc, ← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero, one_mul]
  rwa [hcancel] at hmul

end Section2
end CoulombR3
