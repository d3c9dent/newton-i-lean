import CoulombR3.Section2.Terminal

open Filter SimpleGraph Set MeasureTheory
open scoped Classical
namespace CoulombR3.Section2
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private lemma layers (w : Sym2 V → ℝ) (H D : G.Subgraph)
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) :
    let f := fun x : ℝ => if 0 < x then
      (((subgraphAbove w H x).edgeSet \ D.edgeSet).ncard : ℝ) else 0
    Integrable f ∧ (∫ x, f x) = ∑ e ∈ (Set.toFinite (H.edgeSet \ D.edgeSet)).toFinset, w e := by
  intro f
  let s := (Set.toFinite (H.edgeSet \ D.edgeSet)).toFinset
  let g := fun e : Sym2 V => (Ioo 0 (w e)).indicator (fun _ => (1 : ℝ))
  have hi : ∀ e ∈ s, Integrable (g e) := by
    intro e _
    exact (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (measure_Ioo_lt_top.ne))
  have hf : f = fun x => ∑ e ∈ s, g e x := by
    funext x
    by_cases hx : 0 < x
    · have hcard : ((subgraphAbove w H x).edgeSet \ D.edgeSet).ncard =
          (s.filter fun e => x < w e).card := by
        rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
        congr 1
        ext e
        simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_sdiff,
          mem_edgeSet_subgraphAbove_iff]
        tauto
      simp only [f, hx, ite_true, hcard, g, Set.indicator, mem_Ioo, true_and, Finset.sum_boole]
    · simp [f,hx,g]
  rw [hf]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun e he => ?_
  have h := hw e ((Set.Finite.mem_toFinset _).mp he).1
  unfold g
  rw [integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo_of_le h]
  simp

theorem kruskal_maximum (w : Sym2 V → ℝ) (H D : G.Subgraph)
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) (hd : D ≤ H) (hv : H.verts ⊆ D.verts)
    (ha : D.coe.IsAcyclic) :
    ∑ e ∈ (Set.toFinite D.edgeSet).toFinset, w e ≤
      ∑ e ∈ (Set.toFinite (kruskalForest w H).edgeSet).toFinset, w e := by
  obtain ⟨hi,he⟩ := layers w H (kruskalForest w H) hw
  obtain ⟨hj,hf⟩ := layers w H D hw
  have hl := integral_mono hi hj (by
    intro x
    dsimp only
    split
    · rw [kruskalForest_chords_above_ncard]
      exact_mod_cast cycleRankAbove_le_forest w (J := H) hv ha x
    · exact le_rfl)
  rw [he,hf] at hl
  have add (K : G.Subgraph) (h : K ≤ H) :
      (∑ e ∈ (Set.toFinite (H.edgeSet \ K.edgeSet)).toFinset, w e) +
      (∑ e ∈ (Set.toFinite K.edgeSet).toFinset, w e) =
      ∑ e ∈ (Set.toFinite H.edgeSet).toFinset, w e := by
    have eq : (Set.toFinite (H.edgeSet \ K.edgeSet)).toFinset =
        (Set.toFinite H.edgeSet).toFinset \ (Set.toFinite K.edgeSet).toFinset := by
      ext; simp
    rw [eq]
    exact Finset.sum_sdiff (by
      intro e he'
      simp only [Set.Finite.mem_toFinset] at *
      exact SimpleGraph.Subgraph.edgeSet_mono h he')
  linarith [add D hd, add _ (kruskalForest_le w H)]

theorem cap_union {M : ℝ} (hm : 0 < M) (w : Sym2 V → ℝ) {H J K : G.Subgraph}
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) (hj : J ≤ H) (hk : K ≤ H)
    (hd : Disjoint J.edgeSet K.edgeSet) :
    capFactor M w H ≤ capFactor M w J * capFactor M w K := by
  obtain ⟨c,hc,hs,h⟩ := negLogCap_allocation M hm w H hw
  unfold capFactor
  rw [← Real.exp_add, ← neg_add, Real.exp_le_exp, neg_le_neg_iff, ← hs]
  refine (add_le_add (h J hj) (h K hk)).trans ?_
  rw [← Finset.sum_union (Finset.disjoint_left.mpr (by
    simp only [Set.Finite.mem_toFinset]
    exact Set.disjoint_left.mp hd))]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hc i)
  simp only [Finset.subset_iff,Finset.mem_union,Set.Finite.mem_toFinset]
  exact fun _ h' => h'.elim (fun he => Subgraph.edgeSet_mono hj he) (fun he => Subgraph.edgeSet_mono hk he)

theorem cap_deletion_union {ι : Type*} [Fintype ι] {M : ℝ} (hM : 0 < M) (w : Sym2 V → ℝ)
    (H : G.Subgraph) (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) (P : ι → Finset (Sym2 V))
    (hs : ∀ j, (P j : Set (Sym2 V)) ⊆ H.edgeSet)
    (hd : Pairwise fun i j => Disjoint (P i) (P j)) :
    ∑ j : ι, (Real.log (capFactor M w H) - Real.log (capFactor M w (H.deleteEdges (P j : Set (Sym2 V)))))
      ≤ Real.log (capFactor M w (H.deleteEdges (⋃ j, (P j : Set (Sym2 V)))ᶜ)) := by
  refine capFactor_deletion hM w H hw P hs hd _ (Subgraph.deleteEdges_le _) ?_
  ext e
  induction e using Sym2.inductionOn with
  | _ v u =>
    simp only [SimpleGraph.Subgraph.mem_edgeSet, Subgraph.deleteEdges_adj, mem_compl_iff, not_not]
    exact and_iff_right_of_imp (fun h => (iUnion_subset hs) h)

theorem tails_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℝ in atTop, ∀ {U : Type} [Fintype U] {A : SimpleGraph U}
      (F : Finset (Sym2 U)) {M B : ℝ}, 0 < M → 2 ≤ B →
      ∀ (w : Sym2 U → ℝ), (∀ e, 0 ≤ w e) → ∀ {m : ℕ} (wl : Sym2 U → Fin m → ℝ),
      (∀ e l, 0 ≤ wl e l) → ∀ (R : ℕ) (D : ℝ), 100 ≤ D →
      (∀ j ≤ R, rankSum F (weightP (G := A) M c B (Real.log N) w wl) j ≤ N ^ (2 : ℝ)) →
      (∑ H : ConnStampedSubgraph A (Fin m),
        if stampedRank F (H : StampedSubgraph A (Fin m)) ≤ R ∧
           D ≤ graphSizeD c B (Real.log N) (H : StampedSubgraph A (Fin m))
        then weightP (G := A) M c B (Real.log N) w wl H else 0)
        ≤ ((R : ℝ) + 1) ^ 2 * N ^ (4 - D ^ 2 / 100) := by
  filter_upwards [eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1/c))] with N hn hl
  intro U _ A F M B hm hb
  have h : 1 ≤ c * Real.log N := by rw [mul_comm]; exact (div_le_iff₀ hc).mp hl
  exact lemma_2_8_tails (G := A) F hm hc (by linarith) hn
    ((div_le_one (by linarith)).mpr h) ((div_le_one (by linarith)).mpr hb)

theorem threshold_two {K : ℕ} (hk : 10 ≤ K) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1/10) (j : ℕ) :
    rankThreshold K δ j ≤ 2 := by
  unfold rankThreshold
  split
  · exact (sub_le_self _ (by positivity)).trans (by linarith)
  · have hj : (K : ℝ) ≤ j := by exact_mod_cast (show K ≤ j by omega)
    have hp := Real.log_nonneg ((one_le_div (by exact_mod_cast (show 0 < K by omega))).mpr hj)
    exact (sub_le_self _ (mul_nonneg (by unfold rankXi; positivity) hp)).trans (by norm_num)

theorem section_2_8 {K : ℕ} (hk : 10 ≤ K) {δ c : ℝ} (hd : 0 < δ) (hd' : δ < 1/10)
    (hc : 0 < c) (hc' : c < 1) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let r := firstRank (K:=K) (by omega) δ (-64)
    ∀ᶠ n : ℕ in atTop, ∀ (F : Finset (Sym2 (Fin n))) {B : ℝ}, 2 ≤ B →
      ∀ (ζ : ℝ) {m : ℕ} (wl : Sym2 (Fin n) → Fin m → ℝ), (∀ e l, 0 ≤ wl e l) →
      let A : SimpleGraph (Fin n) := ⊤
      let w := fun e => ∑ l, wl e l
      let W := weightP (G := A) ((n : ℝ)^ζ) c B (Real.log n) w wl
      (∀ j ≤ r, rankSum F W j ≤ (n : ℝ) ^ rankThreshold K δ j) →
      (∀ j, g ≤ j → j ≤ r → rankSum F W j < (n : ℝ) ^ rankThreshold K δ j) ∧
      ∀ D : ℝ, 100 ≤ D →
      (∑ H : ConnStampedSubgraph A (Fin m),
        if stampedRank F (H : StampedSubgraph A (Fin m)) ≤ r ∧
           D ≤ graphSizeD c B (Real.log n) (H : StampedSubgraph A (Fin m))
        then W H else 0) ≤ ((r : ℝ) + 1) ^ 2 * (n : ℝ) ^ (4 - D ^ 2 / 100) := by
  intro g r
  have t : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (proposition_2_8_terminal hk hd), t.eventually (tails_eventually hc),
    t.eventually (eventually_gt_atTop 1)] with n hp ht hn
  intro F B hb ζ m wl hwl A w W hz
  have hw : ∀ e, 0 ≤ w e := fun e => Finset.sum_nonneg fun l _ => hwl e l
  have hm : 0 < (n : ℝ)^ζ := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨hp (G := A) F hm hc hc'.le (by linarith : 0 < B) w hw wl hwl hz, ?_⟩
  intro D hD
  exact ht (A := A) F hm hb w hw wl hwl r D hD fun j hj =>
    (hz j hj).trans (Real.rpow_le_rpow_of_exponent_le hn.le (threshold_two hk hd hd' j))


theorem kruskal_spans (w : Sym2 V → ℝ) (H : G.Subgraph) (u v : H.verts) :
    (kruskalForest w H).coe.Reachable
      ⟨u.1, by rw [kruskalForest,kruskalFold_verts]; exact u.2⟩
      ⟨v.1, by rw [kruskalForest,kruskalFold_verts]; exact v.2⟩ ↔ H.coe.Reachable u v := by
  have eq : subgraphOfEdgeList H (sortedEdgesDesc w H) = H := by
    refine SimpleGraph.Subgraph.ext rfl ?_
    funext a b; apply propext
    change (H.Adj a b ∧ s(a,b) ∈ sortedEdgesDesc w H) ↔ H.Adj a b
    exact ⟨And.left, fun h => ⟨h,(mem_sortedEdgesDesc_iff _ _ _).mpr h⟩⟩
  refine ((kruskalFold_spec H (sortedEdgesDesc w H)
    (fun e he => (mem_sortedEdgesDesc_iff _ _ e).mp he)).2.2 u v).trans ?_
  have tr : ∀ (J : G.Subgraph), J = H → ∀ (hu : u.1 ∈ J.verts) (hv : v.1 ∈ J.verts),
      J.coe.Reachable ⟨u.1,hu⟩ ⟨v.1,hv⟩ ↔ H.coe.Reachable u v := by
    rintro _ rfl _ _; rfl
  exact tr _ eq u.2 v.2

omit [Fintype V] in
private lemma one_empty (v : V) : (G.singletonSubgraph v).edgeSet = ∅ := by
  ext e
  induction e using Sym2.inductionOn with
  | _ a b => exact iff_of_false (fun h => h) (fun h => h)

private def oneLabel (G : SimpleGraph V) (m : ℕ) (v : V) : ConnStampedSubgraph G (Fin m) :=
  ⟨⟨G.singletonSubgraph v, fun _ => none, by simp⟩,
    SimpleGraph.Subgraph.singletonSubgraph_connected⟩

theorem singleton_mass (F : Finset (Sym2 V)) (M c B L : ℝ) (w : Sym2 V → ℝ)
    {m : ℕ} (wl : Sym2 V → Fin m → ℝ) :
    (∑ H : ConnStampedSubgraph G (Fin m) with H.1.sub.edgeSet = ∅,
      if stampedRank F H.1 = 0 then weightP M c B L w wl H else 0) = (Fintype.card V : ℝ) := by
  have hs1 : (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
  rw [hs1]
  symm
  refine Finset.sum_bij (fun v _ => oneLabel G m v) ?_ ?_ ?_ ?_
  · intro v _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,one_empty v⟩
  · intro v _ u _ h
    have hv : ({v} : Set V) = {u} := congrArg (fun H : ConnStampedSubgraph G (Fin m) => H.1.sub.verts) h
    simpa using hv
  · intro H hh
    obtain ⟨v,hv⟩ := H.2.nonempty
    have he := (Finset.mem_filter.mp hh).2
    exact ⟨v,Finset.mem_univ _,Subtype.ext (eq_of_connected_of_edgeSet_eq_empty_of_verts_eq
      (oneLabel G m v).2 H.2 (one_empty v) he
      (verts_eq_singleton_of_connected_of_edgeSet_eq_empty H.1 H.2 he hv).symm)⟩
  · intro v _
    let H := oneLabel G m v
    have he : H.1.sub.edgeSet = ∅ := one_empty v
    have hv : H.1.sub.verts = {v} := rfl
    have hf : edgeFinset H.1 = ∅ := by ext; simp [mem_edgeFinset,he]
    obtain ⟨_,_,_,hs,_⟩ := stampVariation_edge_allocation H.1
    rw [hf,Finset.sum_empty] at hs
    simp [← show H = oneLabel G m v from rfl, stampedRank,edgeCount,vertexCount,
      distinguishedCount,he,hv,weightP,penaltyS,← hs,capFactor,negLogCap,edgeWeightProd,hf]

end CoulombR3.Section2
