import CoulombR3.Section2.Dominant
import CoulombR3.Section2.TerminalPaper
import CoulombR3.Section2.StampPath
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma forest_cap29 {M : ℝ} (hM : 0 < M) (w : Sym2 V → ℝ) (hw : ∀ e, 0 < w e)
    (J D : G.Subgraph) (hv : J.verts ⊆ D.verts) (ha : D.coe.IsAcyclic) :
    ∏ e ∈ (Set.toFinite (J.edgeSet \ D.edgeSet)).toFinset, min 1 (M / w e) ≤ capFactor M w J := by
  let EJch := (Set.toFinite (J.edgeSet \ D.edgeSet)).toFinset
  have hwJ : ∀ e ∈ J.edgeSet, 0 ≤ w e := fun e _ => (hw e).le
  have pp : Real.exp (-(∑ e ∈ EJch, max 0 (Real.log (w e/M)))) =
      ∏ e ∈ EJch, min 1 (M / w e) := by
    rw [← Finset.sum_neg_distrib,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro e he
    rw [Set.Finite.mem_toFinset] at he
    have hwe : 0 < w e := hw e
    by_cases hgt : M < w e
    · have h1 : 1 < w e / M := (one_lt_div hM).mpr hgt
      have hlog : 0 < Real.log (w e / M) := Real.log_pos h1
      rw [max_eq_right hlog.le, Real.exp_neg, Real.exp_log (div_pos hwe hM), inv_div]
      symm; exact min_eq_right ((div_le_one hwe).mpr hgt.le)
    · have hle : w e / M ≤ 1 := (div_le_one hM).mpr (not_lt.mp hgt)
      have hlog : Real.log (w e / M) ≤ 0 := Real.log_nonpos (div_pos hwe hM).le hle
      rw [max_eq_left hlog, neg_zero, Real.exp_zero]
      symm; exact min_eq_left ((one_le_div hwe).mpr (not_lt.mp hgt))
  
  change (∏ e ∈ EJch, min 1 (M / w e)) ≤ _
  rw [← pp,capFactor,Real.exp_le_exp,neg_le_neg_iff,negLogCap_eq_integral M hM w J hwJ]
  have hrhs_int : ∑ e ∈ EJch, max 0 (Real.log (w e / M)) =
      ∫ x in Set.Ioi M, ∑ e ∈ EJch, (if x < w e then (1 : ℝ) else 0) / x := by
    rw [setIntegral_finset_sum_Ioi EJch _ M (fun e _ => integrableOn_indicator_inv_Ioi hM)]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Set.Finite.mem_toFinset] at he
    exact (integral_indicator_inv_Ioi hM (hwJ e he.1)).symm
  rw [hrhs_int]
  have hJ_int : MeasureTheory.IntegrableOn (fun x => (cycleRankAbove w J x : ℝ) / x) (Set.Ioi M) := by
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
  apply MeasureTheory.setIntegral_mono_on hJ_int
    (integrableOn_finset_sum_Ioi EJch _ M (fun e _ => integrableOn_indicator_inv_Ioi hM))
    measurableSet_Ioi
  intro x hx
  have hxpos : 0 < x := lt_trans hM hx
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hxpos.le
  have hcard : ((subgraphAbove w J x).edgeSet \ D.edgeSet).ncard =
      (EJch.filter fun e => x < w e).card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext e
    simp only [EJch, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_sdiff,
      mem_edgeSet_subgraphAbove_iff]
    tauto
  have hle := cycleRankAbove_le_forest w hv ha x
  rw [hcard] at hle
  simpa [Finset.sum_boole] using (Nat.cast_le (α := ℝ).mpr hle)


lemma touch_conn29 (J : G.Subgraph) (hc : J.Connected) {u v : V} (hu : u ∈ J.verts)
    (h : G.Adj u v) : (J ⊔ G.subgraphOfAdj h).Connected := by
  apply Subgraph.connected_sup hc.preconnected (Subgraph.subgraphOfAdj_connected h).preconnected
  exact ⟨u,hu,by simp⟩

lemma touch_verts29 (J : G.Subgraph) {u v : V} (hu : u ∈ J.verts)
    (h : G.Adj u v) : (J ⊔ G.subgraphOfAdj h).verts = insert v J.verts := by
  rw [Subgraph.verts_sup,SimpleGraph.subgraphOfAdj_verts]
  ext x
  simp only [mem_union,mem_insert_iff,mem_singleton_iff]
  by_cases hx : x = u
  · subst x; simp [hu]
  tauto

lemma touch_edges29 (J : G.Subgraph) {u v : V} (h : G.Adj u v) :
    (J ⊔ G.subgraphOfAdj h).edgeSet = insert s(u,v) J.edgeSet := by
  rw [Subgraph.edgeSet_sup, SimpleGraph.edgeSet_subgraphOfAdj]
  ext; simp [or_comm]

lemma leaf29 (D : G.Subgraph) (tree : D.coe.IsTree) {u v : V} (hu : u ∈ D.verts)
    (hv : v ∉ D.verts) (h : G.Adj u v) :
    (D ⊔ G.subgraphOfAdj h).coe.IsAcyclic := by
  have hn : s(u,v) ∉ D.edgeSet := fun he => hv (D.edge_vert (Subgraph.mem_edgeSet.mp he).symm)
  have t : (D ⊔ G.subgraphOfAdj h).coe.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨(touch_conn29 D (Subgraph.connected_iff'.mpr tree.connected) hu h).coe,?_⟩
    have a := (SimpleGraph.isTree_iff_connected_and_card.mp tree).2
    rw [Nat.card_coe_set_eq,coe_edgeSet_ncard,Nat.card_coe_set_eq] at a
    rw [Nat.card_coe_set_eq,coe_edgeSet_ncard,Nat.card_coe_set_eq,touch_verts29 D hu,
      touch_edges29,Set.ncard_insert_of_notMem hn,Set.ncard_insert_of_notMem hv,a]
  exact t.isAcyclic

lemma cap_increment29 {M : ℝ} (hm : 0 < M) (w : Sym2 V → ℝ) (hw : ∀ e, 0 < w e)
    (J : G.Subgraph) (conn : J.Connected) {u v : V} (hu : u ∈ J.verts)
    (h : G.Adj u v) (miss : s(u,v) ∉ J.edgeSet) :
    (if v ∈ J.verts then min 1 (M/w s(u,v)) else 1) * capFactor M w J ≤
      capFactor M w (J ⊔ G.subgraphOfAdj h) := by
  let D := kruskalForest w J
  have vd : D.verts = J.verts := kruskalFold_verts _ _
  have ac : D.coe.IsAcyclic := kruskalForest_isAcyclic _ _
  have nn : s(u,v) ∉ D.edgeSet := fun he => miss (Subgraph.edgeSet_mono (kruskalForest_le w J) he)
  rw [capFactor_eq_prod M hm w J (fun e _ => hw e)]
  by_cases hv : v ∈ J.verts
  · refine le_trans ?_ (forest_cap29 hm w hw _ D (by
      rw [touch_verts29 J hu,vd,insert_eq_of_mem hv]) ac)
    have eq : (Set.toFinite ((J ⊔ G.subgraphOfAdj h).edgeSet \ D.edgeSet)).toFinset =
        insert s(u,v) (Set.toFinite (J.edgeSet \ D.edgeSet)).toFinset := by
      ext e; simp only [Set.Finite.mem_toFinset,Finset.mem_insert,Set.mem_sdiff,touch_edges29,mem_insert_iff]
      by_cases hh : e = s(u,v)
      · subst e; simp [nn]
      tauto
    rw [if_pos hv,eq,Finset.prod_insert (by simp [miss])]
  · have tree : D.coe.IsTree := by
      have co : D.coe.Connected := by
        obtain ⟨x,hx⟩ := conn.nonempty
        haveI : Nonempty D.verts := ⟨⟨x,by rw [vd]; exact hx⟩⟩
        exact ⟨fun a b => (kruskal_spans w J ⟨a.1,by rw [← vd]; exact a.2⟩
          ⟨b.1,by rw [← vd]; exact b.2⟩).mpr (conn.coe.preconnected _ _)⟩
      exact ⟨co,ac⟩
    have ud : u ∈ D.verts := vd.symm ▸ hu
    refine le_trans ?_ (forest_cap29 hm w hw _ (D ⊔ G.subgraphOfAdj h) (by
      rw [touch_verts29 J hu,touch_verts29 D ud,vd]) (leaf29 D tree ud (by rwa [vd]) h))
    have eq : (Set.toFinite ((J ⊔ G.subgraphOfAdj h).edgeSet \ (D ⊔ G.subgraphOfAdj h).edgeSet)).toFinset =
        (Set.toFinite (J.edgeSet \ D.edgeSet)).toFinset := by
      ext e; simp only [Set.Finite.mem_toFinset,Set.mem_sdiff,touch_edges29,mem_insert_iff]
      by_cases hh : e = s(u,v)
      · subst e; simp [miss]
      tauto
    rw [if_neg hv,one_mul,eq]


variable {m : ℕ}

lemma touch_edges_fin29 (X : StampedSubgraph G (Fin m)) {u v : V} (h : G.Adj u v) (l : Fin m) :
    edgeFinset (X.addEdge u v h l) = insert s(u,v) (edgeFinset X) := by
  ext e
  simp only [mem_edgeFinset,Finset.mem_insert,StampedSubgraph.addEdge,touch_edges29,mem_insert_iff]

lemma variation_inc29 (X : StampedSubgraph G (Fin m)) {u v : V} (h : G.Adj u v)
    (hn : s(u,v) ∉ X.sub.edgeSet) (l : Fin m) :
    stampVariation (X.addEdge u v h l) ≤ stampVariation X + 138 := by
  let Y : StampedSubgraph G (Fin m) :=
    ⟨G.subgraphOfAdj h,fun e => if e = s(u,v) then some l else none,by
      intro e; rw [SimpleGraph.edgeSet_subgraphOfAdj]; split <;> simp_all⟩
  have ey : edgeFinset Y = {s(u,v)} := by ext; simp [Y]
  have le : Y ≤ X.addEdge u v h l := by
    refine ⟨le_sup_right,?_⟩
    intro e he
    have : e = s(u,v) := by
      have a := (Y.stamp_support e).mp he
      simpa [Y] using a
    subst e
    simp [Y,StampedSubgraph.addEdge]
  have hd : Disjoint (edgeFinset X) (edgeFinset Y) := by simp [ey,hn]
  have un : edgeFinset (X.addEdge u v h l) = edgeFinset X ∪ edgeFinset Y := by
    rw [touch_edges_fin29,ey]; ext; simp [or_comm]
  have size : (Set.toFinite (X.sub.verts ∩ Y.sub.verts)).toFinset.card ≤ 2 := by
    have sub : (Set.toFinite (X.sub.verts ∩ Y.sub.verts)).toFinset ⊆ ({u,v} : Finset V) := by
      intro a ha
      simpa [Y] using ((Set.Finite.mem_toFinset _).mp ha).2
    exact (Finset.card_le_card sub).trans (by
      by_cases e : u=v <;> simp [e])
  obtain ⟨_,_,_,_,_,_,b⟩ := lemma_2_8_join _ X Y 2 (X.le_addEdge u v h l hn) le hd un size
  have a := stampVariation_le_two_mul_edgeCount Y
  have e : edgeCount Y = 1 := by simp [Y,edgeCount]
  rw [e] at a
  norm_num at a b
  linarith [le_abs_self (stampVariation (X.addEdge u v h l) - stampVariation X - stampVariation Y)]

lemma penalty_inc29 {c B L ε : ℝ} (hc : 0 < c) (hb : 1 ≤ B) (hl : 0 < L)
    (hcl : 1 ≤ c*L) (hbl : 100000 ≤ ε*B) (hl' : 402 ≤ ε*c*L)
    (X : StampedSubgraph G (Fin m)) (hs : graphSizeD c B L X ≤ 100)
    {u v : V} (h : G.Adj u v) (hn : s(u,v) ∉ X.sub.edgeSet) (l : Fin m) :
    penaltyS c B L (X.addEdge u v h l) - penaltyS c B L X ≤ ε*L := by
  have bp : 0 < B := by linarith
  obtain ⟨a,b⟩ := max_le_iff.mp hs
  rw [div_le_iff₀ (by positivity)] at a b
  have e : edgeCount (X.addEdge u v h l) = edgeCount X + 1 := by
    rw [edgeCount,StampedSubgraph.addEdge,touch_edges29,Set.ncard_insert_of_notMem hn]; rfl
  have z := pow_le_pow_left₀ (stampVariation_nonneg _) (variation_inc29 X h hn l) 2
  have p : ((edgeCount X:ℝ)+1)^2/(c^2*L) - (edgeCount X:ℝ)^2/(c^2*L) ≤ ε*L/2 := by
    rw [← sub_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hl' (mul_pos hc hl).le]
  have q : L*stampVariation (X.addEdge u v h l)^2/B^2 - L*stampVariation X^2/B^2 ≤ ε*L/2 := by
    rw [← sub_div,div_le_iff₀ (by positivity)]
    have zz : stampVariation (X.addEdge u v h l)^2 - stampVariation X^2 ≤ 50000*B := by nlinarith
    linarith [mul_le_mul_of_nonneg_left zz hl.le,mul_le_mul_of_nonneg_right hbl (mul_pos bp hl).le]
  rw [penaltyS,penaltyS,e,Nat.cast_add,Nat.cast_one]
  linarith


noncomputable def jump29 (F : Finset (Sym2 V)) (J : G.Subgraph) (e : Sym2 V) : ℕ :=
  (if ∀ x ∈ e, x ∈ J.verts then 1 else 0) + (if e ∈ F then 1 else 0)

noncomputable def factor29 (M : ℝ) (w : Sym2 V → ℝ) (J : G.Subgraph) (e : Sym2 V) :=
  if ∀ x ∈ e, x ∈ J.verts then min 1 (M/w e) else 1

lemma jump_add29 (F : Finset (Sym2 V)) (X : ConnStampedSubgraph G (Fin m))
    {u v : V} (hu : u ∈ X.1.sub.verts) (h : G.Adj u v)
    (hn : s(u,v) ∉ X.1.sub.edgeSet) (l : Fin m) :
    stampedRank F (X.1.addEdge u v h l) = stampedRank F X.1 + jump29 F X.1.sub s(u,v) := by
  have a := vertexCount_le_edgeCount_add_one X
  have e : edgeCount (X.1.addEdge u v h l) = edgeCount X.1 + 1 := by
    rw [edgeCount,StampedSubgraph.addEdge,touch_edges29,Set.ncard_insert_of_notMem hn]; rfl
  have z : distinguishedCount F (X.1.addEdge u v h l) =
      distinguishedCount F X.1 + (if s(u,v) ∈ F then 1 else 0) := by
    unfold distinguishedCount
    rw [StampedSubgraph.addEdge,touch_edges29]
    by_cases hf : s(u,v) ∈ F
    · rw [if_pos hf,show insert s(u,v) X.1.sub.edgeSet ∩ (F:Set (Sym2 V)) =
        insert s(u,v) (X.1.sub.edgeSet ∩ (F:Set (Sym2 V))) by
          ext f; by_cases p : f = s(u,v) <;> simp [p,hf]]
      exact Set.ncard_insert_of_notMem (fun hh => hn hh.1)
    · rw [if_neg hf,add_zero]
      congr 1
      ext f; by_cases p : f = s(u,v) <;> simp [p,hf]
  have b : (∀ x ∈ s(u,v), x ∈ X.1.sub.verts) ↔ v ∈ X.1.sub.verts := by simp [hu]
  rw [stampedRank,stampedRank,e,z,vertexCount,StampedSubgraph.addEdge,touch_verts29 X.1.sub hu,jump29,
    if_congr b rfl rfl]
  unfold vertexCount at *
  by_cases hv : v ∈ X.1.sub.verts
  · rw [insert_eq_of_mem hv,if_pos hv]; omega
  · rw [Set.ncard_insert_of_notMem hv,if_neg hv]; omega

end CoulombR3.Section2




