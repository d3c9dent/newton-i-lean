import CoulombR3.Section3.ExternalBounds
open SimpleGraph Set MeasureTheory
open scoped Classical
namespace CoulombR3.Section3
open Section2 Section2.Sync Section2.Reduction.Blocks
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V}
set_option maxHeartbeats 1600000

omit [Fintype V] in
lemma separated_forests (A B : SimpleGraph V) (ha : A.IsAcyclic) (hb : B.IsAcyclic)
    (sep : ∀ x y z, A.Adj x y → ¬ B.Adj x z) : (A ⊔ B).IsAcyclic := by
  intro u p cp
  have q (x y : V) (a : A.Adj x y) {v} (t : (A ⊔ B).Walk x v) :
      ∀ e ∈ t.edges, e ∈ A.edgeSet := by
    induction t generalizing y with
    | nil => simp
    | @cons i j k b t ih =>
      have ij : A.Adj i j := b.resolve_right (sep _ _ _ a)
      intro e he
      rcases List.mem_cons.mp he with rfl|h
      · exact ij
      exact ih _ ij.symm _ h
  have r (x y : V) (a : B.Adj x y) {v} (t : (A ⊔ B).Walk x v) :
      ∀ e ∈ t.edges, e ∈ B.edgeSet := by
    induction t generalizing y with
    | nil => simp
    | @cons i j k b t ih =>
      have ij : B.Adj i j := b.resolve_left (fun h => sep _ _ _ h a)
      intro e he
      rcases List.mem_cons.mp he with rfl|h
      · exact ij
      exact ih _ ij.symm _ h
  cases p with
  | nil => simp at cp
  | @cons x y z a t =>
    by_cases b : A.Adj u y
    · exact ha (Walk.transfer _ _ (q u y b (Walk.cons a t))) (cp.transfer _)
    exact hb (Walk.transfer _ _ (r u y (a.resolve_left b) (Walk.cons a t))) (cp.transfer _)

lemma exterior_integrable (w : Sym2 V → ℝ) (J : G.Subgraph) {M : ℝ} (hM : 0 < M) :
    IntegrableOn (fun x => (cycleRankAbove w J x : ℝ) / x) (Ioi M) := by
      let chJ : Finset (Sym2 V) := (Set.toFinite (J.edgeSet \ (kruskalForest w J).edgeSet)).toFinset
      have hEq : Set.EqOn (fun x => (cycleRankAbove w J x : ℝ) / x)
          (fun x => ∑ e ∈ chJ, (if x < w e then (1 : ℝ) else 0) / x) (Set.Ioi M) := by
        intro x _
        change (cycleRankAbove w J x : ℝ) / x = ∑ e ∈ chJ, (if x < w e then (1 : ℝ) else 0) / x
        rw [← Finset.sum_div]
        congr 1
        rw [← kruskalForest_chords_above_ncard w J x]
        have hcard : ((subgraphAbove w J x).edgeSet \ (kruskalForest w J).edgeSet).ncard =
            (chJ.filter fun e => x < w e).card := by
          rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
          congr 1; ext e
          simp only [chJ, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_sdiff,
            mem_edgeSet_subgraphAbove_iff]
          tauto
        rw [hcard, Finset.sum_boole]
      rw [MeasureTheory.integrableOn_congr_fun hEq measurableSet_Ioi]
      exact integrableOn_finset_sum_Ioi chJ _ M (fun e _ => integrableOn_indicator_inv_Ioi hM)


lemma exterior_cap (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) {M : ℝ} (hm : 0 < M)
    (H D : G.Subgraph) (dis : Disjoint H.edgeSet D.edgeSet)
    (low : ∀ u v, u ∈ H.verts → D.Adj u v → w s(u,v) ≤ M) :
    capFactor M w (H ⊔ D) = capFactor M w H * capFactor M w D := by
  unfold capFactor
  rw [← Real.exp_add, ← neg_add]
  congr 2
  apply le_antisymm
  · have eq (J : G.Subgraph) : negLogCap M w J =
        ∫ x in Ioi M, (cycleRankAbove w (⊤ : J.spanningCoe.Subgraph) x : ℝ) / x := by
      rw [← negLogCap_eq_integral M hm w _ (fun e _ => hw e)]
      exact neg_injective (Real.exp_injective (cap_spanning J w hw hm).symm)
    rw [eq, eq H, eq D, ← integral_add (exterior_integrable w _ hm) (exterior_integrable w _ hm)]
    apply setIntegral_mono_on (exterior_integrable w _ hm)
      ((exterior_integrable w _ hm).add (exterior_integrable w _ hm)) measurableSet_Ioi
    intro x hx
    simp only [Pi.add_apply]
    rw [← add_div, ← Nat.cast_add]
    apply div_le_div_of_nonneg_right _ (hm.trans hx).le
    apply Nat.cast_le.mpr
    rw [rank_above, ← kruskalForest_chords_above_ncard, ← kruskalForest_chords_above_ncard]
    let F := fun J : G.Subgraph => kruskalForest w (⊤ : J.spanningCoe.Subgraph)
    have ac (J : G.Subgraph) : (F J).spanningCoe.IsAcyclic := by
      have h := embed_acyclic (F J) [] (by simpa using kruskalForest_isAcyclic w (⊤ : J.spanningCoe.Subgraph))
      simpa using h
    let K := (F D).spanningCoe ⊓ above D.spanningCoe w x
    have sep : ∀ u v z, (F H).spanningCoe.Adj u v → ¬ K.Adj u z := by
      intro u v z a b
      have h : H.Adj u v := (F H).spanningCoe_le a
      have t := (mem_above (D:=D.spanningCoe) (e:=s(u,z)) (w:=w) (x:=x)).mp b.2
      exact (low u z h.fst_mem t.1).not_gt (lt_trans hx t.2)
    apply le_trans (rank_drop_bound _ _ (separated_forests _ K (ac H) ((ac D).anti inf_le_left) sep))
    apply le_trans _ (Set.ncard_union_le _ _)
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    intro e he
    simp only [Set.mem_sdiff, mem_above, Subgraph.edgeSet_spanningCoe, Subgraph.edgeSet_sup,
      Set.mem_union, edgeSet_sup, K, edgeSet_inf, Set.mem_inter_iff] at he
    simp only [Set.mem_union, Set.mem_sdiff, mem_edgeSet_subgraphAbove_iff, Subgraph.edgeSet_top,
      Subgraph.edgeSet_spanningCoe]
    unfold F at he
    tauto
  · obtain ⟨a,_,ha,sub⟩ := negLogCap_allocation M hm w (H ⊔ D) (fun e _ => hw e)
    rw [← ha]
    apply le_trans (add_le_add (sub H le_sup_left) (sub D le_sup_right))
    have ds : Disjoint (Set.toFinite H.edgeSet).toFinset (Set.toFinite D.edgeSet).toFinset := by
      simpa [Finset.disjoint_left, Set.disjoint_left] using dis
    rw [← Finset.sum_union ds]
    apply le_of_eq
    congr 1
    ext e
    simp [Subgraph.edgeSet_sup]

variable {m : ℕ}
def graft (H D : StampedSubgraph G (Fin m)) : StampedSubgraph G (Fin m) where
  sub := H.sub ⊔ D.sub
  stamp e := if e ∈ H.sub.edgeSet then H.stamp e else D.stamp e
  stamp_support e := by
    by_cases a : e ∈ H.sub.edgeSet <;> simp [a, Subgraph.edgeSet_sup, H.stamp_support, D.stamp_support]

omit [Fintype V] in
lemma graft_left (H D : StampedSubgraph G (Fin m)) : H ≤ graft H D := by
  refine ⟨le_sup_left, fun e h => ?_⟩
  simp [graft, (H.stamp_support e).mp h]

omit [Fintype V] in
lemma graft_right (H D : StampedSubgraph G (Fin m)) (ds : Disjoint H.sub.edgeSet D.sub.edgeSet) :
    D ≤ graft H D := by
  refine ⟨le_sup_right, fun e h => ?_⟩
  have a := Set.disjoint_left.mp ds.symm ((D.stamp_support e).mp h)
  simp [graft, a]

lemma graft_unique (H D E : StampedSubgraph G (Fin m)) (cd : D.IsConnected) (ce : E.IsConnected)
    (nd : D.sub.edgeSet.Nonempty) (ne : E.sub.edgeSet.Nonempty)
    (dd : Disjoint H.sub.edgeSet D.sub.edgeSet) (de : Disjoint H.sub.edgeSet E.sub.edgeSet)
    (eq : graft H D = graft H E) : D = E := by
  have q := congrArg (fun J => J.sub.edgeSet) eq
  simp only [graft,Subgraph.edgeSet_sup] at q
  have e : D.sub.edgeSet = E.sub.edgeSet := by
    ext x
    have t := Set.ext_iff.mp q x
    simp only [Set.mem_union] at t
    exact ⟨fun h => (t.mp (.inr h)).resolve_left (Set.disjoint_left.mp dd.symm h),
      fun h => (t.mpr (.inr h)).resolve_left (Set.disjoint_left.mp de.symm h)⟩
  apply StampedSubgraph.ext
  · have adj : D.sub.Adj = E.sub.Adj := by
      funext i j
      exact propext (Set.ext_iff.mp e s(i,j))
    apply Subgraph.ext _ adj
    rw [verts_eq_support_of_connected_of_edgeSet_nonempty D cd nd,
      verts_eq_support_of_connected_of_edgeSet_nonempty E ce ne]
    ext x
    change (∃ y, D.sub.Adj x y) ↔ ∃ y, E.sub.Adj x y
    rw [adj]
  · funext x
    by_cases h : x ∈ H.sub.edgeSet
    · rw [D.stamp_eq_none_of_not_mem (Set.disjoint_left.mp dd h),
        E.stamp_eq_none_of_not_mem (Set.disjoint_left.mp de h)]
    simpa [graft,h] using congrArg (fun J => J.stamp x) eq

lemma graft_data (H D : StampedSubgraph G (Fin m)) (ds : Disjoint H.sub.edgeSet D.sub.edgeSet) :
    Disjoint (Section2.edgeFinset H) (Section2.edgeFinset D) ∧
    Section2.edgeFinset (graft H D) = Section2.edgeFinset H ∪ Section2.edgeFinset D := by
  constructor
  · simpa [Finset.disjoint_left,Set.disjoint_left,Section2.mem_edgeFinset] using ds
  · ext e
    simp [Section2.mem_edgeFinset,graft,Subgraph.edgeSet_sup]

lemma graft_prod (H D : StampedSubgraph G (Fin m)) (ds : Disjoint H.sub.edgeSet D.sub.edgeSet)
    (wl : Sym2 V → Fin m → ℝ) :
    edgeWeightProd wl (graft H D) = edgeWeightProd wl H * edgeWeightProd wl D := by
  have dat := graft_data H D ds
  unfold edgeWeightProd
  rw [dat.2, Finset.prod_union dat.1]
  congr 1
  · apply Finset.prod_congr rfl
    intro e he
    rw [(graft_left H D).2 e ((H.stamp_support e).mpr ((Section2.mem_edgeFinset ..).mp he))]
  · apply Finset.prod_congr rfl
    intro e he
    rw [(graft_right H D ds).2 e ((D.stamp_support e).mpr ((Section2.mem_edgeFinset ..).mp he))]

abbrev ExteriorStamp (G : SimpleGraph V) (m : ℕ) := ConnStampedSubgraph G (Fin m)

def extendOutside (H D : ExteriorStamp G m) : ExteriorStamp G m :=
  if h : (H.1.sub.verts ∩ D.1.sub.verts).Nonempty then
    ⟨graft H.1 D.1, Subgraph.connected_sup (show H.1.sub.Connected from H.2).preconnected
      (show D.1.sub.Connected from D.2).preconnected h⟩
  else H

omit [Fintype V] in
lemma extendOutside_val (H D : ExteriorStamp G m) (h : (H.1.sub.verts ∩ D.1.sub.verts).Nonempty) :
    (extendOutside H D).1 = graft H.1 D.1 := by simp [extendOutside,h]

theorem exterior_ratio {M c B N ε C : ℝ} (hm : 0 < M) (hc : 0 < c) (hb : 0 < B)
    (hn : 1 < N) (R : ℕ)
    (big : 200*B*(C+68*(R+1:ℝ)) + (C+68*(R+1:ℝ))^2 ≤ ε*B^2)
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (wl : Sym2 V → Fin m → ℝ) (hwl : ∀ e l, 0 ≤ wl e l)
    (H D : ExteriorStamp G m)
    (pos : 0 < weightP M c B (Real.log N) w wl H)
    (ds : Disjoint H.1.sub.edgeSet D.1.sub.edgeSet)
    (meet : (H.1.sub.verts ∩ D.1.sub.verts).Nonempty)
    (low : ∀ u v, u ∈ H.1.sub.verts → D.1.sub.Adj u v → w s(u,v) ≤ M)
    (shared : (H.1.sub.verts ∩ D.1.sub.verts).ncard ≤ R+1)
    (hs : (edgeCount H.1:ℝ) ≤ 100*c*Real.log N) (hd : (edgeCount D.1:ℝ) ≤ 2*c*Real.log N)
    (hv : stampVariation H.1 ≤ 100*B) (hu : stampVariation D.1 ≤ C) :
    capFactor M w D.1.sub * edgeWeightProd wl D.1 ≤
      Real.exp (203*(edgeCount D.1:ℝ)/c + ε*Real.log N) *
      (weightP M c B (Real.log N) w wl (extendOutside H D) / weightP M c B (Real.log N) w wl H) := by
  have dat := graft_data H.1 D.1 ds
  have cost := exterior_join_cost hc hb (Real.log_pos hn) R big _ _ _ (graft_left H.1 D.1)
    (graft_right H.1 D.1 ds) dat.1 dat.2 shared hs hd hv hu
  rw [← mul_div_assoc, le_div_iff₀ pos]
  unfold weightP
  rw [extendOutside_val H D meet, graft_prod _ _ ds, show (graft H.1 D.1).sub =
    H.1.sub ⊔ D.1.sub from rfl, exterior_cap w hw hm _ _ ds low]
  have p := Real.exp_le_exp.mpr (show -penaltyS c B (Real.log N) H.1 ≤
    203*(edgeCount D.1:ℝ)/c + ε*Real.log N + -penaltyS c B (Real.log N) (graft H.1 D.1) by linarith)
  rw [Real.exp_add] at p
  have t := mul_le_mul_of_nonneg_right p (mul_nonneg
    (mul_nonneg (capFactor_pos M w H.1.sub).le (capFactor_pos M w D.1.sub).le)
    (mul_nonneg (edgeWeightProd_nonneg wl hwl H.1) (edgeWeightProd_nonneg wl hwl D.1)))
  convert t using 1 <;> ring

theorem support_sum_relwords {M c B N ε C t : ℝ} (hm : 0 < M) (hc : 0 < c) (hb : 0 < B)
    (hn : 1 < N) (R : ℕ)
    (big : 200*B*(C+68*(R+1:ℝ)) + (C+68*(R+1:ℝ))^2 ≤ ε*B^2)
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (wl : Sym2 V → Fin m → ℝ) (hwl : ∀ e l, 0 ≤ wl e l) (hp : 0 < m)
    (H : ExteriorStamp G m) (F : Finset (Sym2 V)) (n j limit : ℕ)
    (pos : 0 < weightP M c B (Real.log N) w wl H)
    (hs : (edgeCount H.1:ℝ) ≤ 100*c*Real.log N) (hv : stampVariation H.1 ≤ 100*B)
    (hd : (n:ℝ) ≤ 2*c*Real.log N) (hl : edgeCount H.1 + n ≤ limit)
    (hj : j ≤ R) (S : Finset G.Subgraph)
    (good : ∀ D ∈ S, D.Connected ∧ D.edgeSet.Nonempty ∧ D.edgeSet.ncard = n ∧
      Disjoint H.1.sub.edgeSet D.edgeSet ∧ (H.1.sub.verts ∩ D.verts).Nonempty ∧
      (∀ u v, u ∈ H.1.sub.verts → D.Adj u v → w s(u,v) ≤ M) ∧
      exteriorRank F D + (H.1.sub.verts ∩ D.verts).ncard - 1 = j)
    (budget : extensionWeight F (weightP M c B (Real.log N) w wl) limit H j ≤ N^t) :
    ∑ D ∈ S, supportF hp D (capFactor M w D) wl C ≤
      Real.exp (203*(n:ℝ)/c) * N^(ε+t) := by
  let W := weightP (G:=G) M c B (Real.log N) w wl
  let P := Real.exp (203*(n:ℝ)/c + ε*Real.log N)
  let U := Finset.univ.filter fun D : ExteriorStamp G m => D.1.sub ∈ S ∧ stampVariation D.1 ≤ C
  let Q := fun J : ExteriorStamp G m =>
    if H.1 ≤ J.1 ∧ edgeCount J.1 ≤ limit ∧ stampedRank F J.1 = stampedRank F H.1 + j
    then W J / W H else 0
  have inj : Set.InjOn (extendOutside H) ↑U := by
    intro D d E e eq
    have a := good _ (Finset.mem_filter.mp d).2.1
    have b := good _ (Finset.mem_filter.mp e).2.1
    apply Subtype.ext
    apply graft_unique H.1 D.1 E.1 D.2 E.2 a.2.1 b.2.1 a.2.2.2.1 b.2.2.2.1
    rw [← extendOutside_val _ _ a.2.2.2.2.1, ← extendOutside_val _ _ b.2.2.2.2.1, eq]
  have q0 (J : ExteriorStamp G m) : 0 ≤ Q J := by
    unfold Q
    split
    · exact div_nonneg (weightP_nonneg _ _ _ _ _ _ hwl _) pos.le
    · exact le_rfl
  have hsum : ∑ D ∈ U, Q (extendOutside H D) ≤ N^t := by
    rw [← Finset.sum_image inj]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun J _ _ => q0 J)) budget
  have single (D : ExteriorStamp G m) (d : D ∈ U) :
      capFactor M w D.1.sub * edgeWeightProd wl D.1 ≤ P * Q (extendOutside H D) := by
    obtain ⟨mem,hu⟩ := (Finset.mem_filter.mp d).2
    obtain ⟨dc,_,en,ds,meet,low,r⟩ := good D.1.sub mem
    have sz : edgeCount D.1 = n := en
    have shared : (H.1.sub.verts ∩ D.1.sub.verts).ncard ≤ R+1 := by omega
    have ok : H.1 ≤ (extendOutside H D).1 ∧ edgeCount (extendOutside H D).1 ≤ limit ∧
        stampedRank F (extendOutside H D).1 = stampedRank F H.1 + j := by
      rw [extendOutside_val _ _ meet]
      refine ⟨graft_left _ _, ?_, ?_⟩
      · change (H.1.sub ⊔ D.1.sub).edgeSet.ncard ≤ limit
        rw [Subgraph.edgeSet_sup, Set.ncard_union_eq ds, en]
        exact hl
      · change exteriorRank F (H.1.sub ⊔ D.1.sub) = exteriorRank F H.1.sub + j
        rw [exterior_rank_union F _ _ H.2 dc ds meet,r]
    unfold Q
    rw [ite_eq_left ok]
    have a := exterior_ratio hm hc hb hn R big w hw wl hwl H D pos ds meet low shared hs
      (by rw [sz]; exact hd) hv hu
    rw [sz] at a
    exact a
  calc
    _ ≤ ∑ D ∈ S, supportSumF M C w wl D := Finset.sum_le_sum fun D d =>
      supportF_le_connected hp D (good D d).1 M C w wl hwl
    _ = ∑ D ∈ U, capFactor M w D.1.sub * edgeWeightProd wl D.1 := by
      unfold supportSumF U
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro J _
      by_cases h : J.1.sub ∈ S ∧ stampVariation J.1 ≤ C
      · rw [Finset.sum_eq_single_of_mem J.1.sub h.1]
        · simp [h.1,h.2]
        · intro E _ ne
          simp [Ne.symm ne]
      · rw [ite_eq_right h]
        apply Finset.sum_eq_zero
        intro E e
        have a : ¬(J.1.sub = E ∧ stampVariation J.1 ≤ C) := fun k => h ⟨k.1.symm ▸ e,k.2⟩
        simp [a]
    _ ≤ ∑ D ∈ U, P * Q (extendOutside H D) := Finset.sum_le_sum single
    _ ≤ P * N^t := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = _ := by
      unfold P
      rw [Real.exp_add, mul_comm ε, ← Real.rpow_def_of_pos (show 0 < N by linarith),
        mul_assoc, Real.rpow_add (show 0 < N by linarith)]

open Filter

theorem relwords {K : ℕ} {δ α ε ζ : ℝ} (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1/10)
    (ha : 0 < α) (he : 0 < ε) (hz : 2*ε < ζ) (C : ℝ) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let R := firstRank (K:=K) (by omega) δ (-64)
    α*(R:ℝ) < 1 → ∀ᶠ B : ℝ in atTop, ∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
    ∀ (F : Finset (Sym2 V)) (w : Sym2 V → ℝ), (∀ e, 0 < w e) →
    ∀ (wl : Sym2 V → Fin m → ℝ), (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
    ∀ (H : ExteriorStamp G m) (hp : 0 < m),
      let W := weightP (G:=G) (N^ζ) c B (Real.log N) w wl
      let E := extensionWeight F W ⌊300*c*Real.log N⌋₊ H
      0 < W H → stampedRank F H.1 < g → graphSizeD c B (Real.log N) H.1 ≤ 100 →
      (∀ j ≤ R-stampedRank F H.1, E j ≤ cutoff29 N α ε (rankThreshold K δ) (stampedRank F H.1) j) →
      ∀ n : ℕ, n ≤ ⌈c * Real.log N⌉₊ → ∀ j ≤ R-stampedRank F H.1, ∀ S : Finset G.Subgraph,
      (∀ D ∈ S, D.Connected ∧ D.edgeSet.Nonempty ∧ D.edgeSet.ncard = n ∧
        Disjoint H.1.sub.edgeSet D.edgeSet ∧ (H.1.sub.verts ∩ D.verts).Nonempty ∧
        exteriorRank F D + (H.1.sub.verts ∩ D.verts).ncard - 1 = j) →
      let total := ∑ D ∈ S, supportF hp D (capFactor (N^ζ) w D) wl C
      total ≤ Real.exp (203*(n:ℝ)/c)*N^(2*ε-α*j) ∧
      (rankThreshold K δ (stampedRank F H.1 + j) ≤ -60 →
        total ≤ Real.exp (203*(n:ℝ)/c)*N^(ε-20) ) := by
  intro g R ar
  let U := C+68*(R+1:ℝ)
  filter_upwards [boundary_paper29 hk hd hu ha he ar, eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((200*U+U^2)/ε)] with B bound b b'
  have bp : 0 < B := by linarith
  have big : 200*B*U+U^2 ≤ ε*B^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp b') bp.le,
      mul_le_mul_of_nonneg_right b (sq_nonneg U)]
  intro c hc
  filter_upwards [bound c hc, eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/c))] with N bd hn hl
  intro F w hw wl hwl mass H hp W E pos rank sz budget n ns j jr S cond total
  have np : 0 < N := by linarith
  have hm := Real.rpow_pos_of_pos np ζ
  have touch := (bd F hm w hw wl hwl mass H pos rank sz budget).2
  have lc : 1 ≤ c * Real.log N := by rw [mul_comm]; exact (div_le_iff₀ hc).mp hl
  have small : (n:ℝ) ≤ 2*c*Real.log N := by
    have le : (n:ℝ) ≤ (⌈c * Real.log N⌉₊:ℝ) := by exact_mod_cast ns
    linarith [Nat.ceil_lt_add_one (show 0 ≤ c * Real.log N by linarith)]
  obtain ⟨s1,s2⟩ := max_le_iff.mp sz
  have sh : (edgeCount H.1:ℝ) ≤ 100*c*Real.log N := by
    rw [mul_assoc]; exact (div_le_iff₀ (mul_pos hc (Real.log_pos hn))).mp s1
  have lim : edgeCount H.1 + n ≤ ⌊300*c*Real.log N⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith
  have prove (t : ℝ) (et : E j ≤ N^t) : total ≤ Real.exp (203*(n:ℝ)/c)*N^(ε+t) := by
    refine support_sum_relwords hm hc bp hn R big w (fun e => (hw e).le) wl hwl hp H F n j _
      pos sh ((div_le_iff₀ bp).mp s2) small lim (by omega) S ?_ et
    intro D d
    obtain ⟨a,b1,b2,ds,meet,r⟩ := cond D d
    refine ⟨a,b1,b2,ds,meet,?_,r⟩
    intro u v h ad
    have l := touch s(u,v) ⟨Set.disjoint_left.mp ds.symm (show s(u,v) ∈ D.edgeSet from ad),
      u,v,rfl,h,D.adj_sub ad⟩
    have z := Real.rpow_lt_rpow_of_exponent_lt hn hz
    by_cases i : ∀ x ∈ s(u,v), x ∈ H.1.sub.verts
    · have y := (l.1 i).trans (Real.rpow_le_rpow_of_exponent_le hn.le (show 2*ε-α ≤ 2*ε by linarith))
      exact ((min_lt_iff.mp (y.trans_lt z)).resolve_right (lt_irrefl _)).le
    exact (l.2 i).trans z.le
  have cut := cutoff_le29 hn he ha ar (rankThreshold K δ) (stampedRank F H.1) j (by omega)
  constructor
  · rw [show 2*ε-α*j = ε+(ε-α*j) by ring]
    exact prove _ ((budget j jr).trans cut.1)
  · intro low
    exact prove (-20) ((budget j jr).trans (cut.2 low))

end
end CoulombR3.Section3

