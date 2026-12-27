import CoulombR3.Section2.DominantTrees
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ}
local notation "C" => ConnStampedSubgraph G (Fin m)

def pieces29 (A : C) (p : C × C) : Prop :=
  p.1.1 ≤ A.1 ∧ p.2.1 ≤ A.1 ∧ Disjoint (edgeFinset p.1.1) (edgeFinset p.2.1) ∧
  edgeFinset A.1 = edgeFinset p.1.1 ∪ edgeFinset p.2.1

lemma recover29 {A B' : C} {p : C × C} (ha : pieces29 A p) (hb : pieces29 B' p)
    (hEdge_ne : A.1.sub.edgeSet.Nonempty) : A = B' := by
  obtain ⟨ja,ka,_,ua⟩ := ha
  obtain ⟨jb,kb,_,ub⟩ := hb
  have hEdge_eq : A.1.sub.edgeSet = B'.1.sub.edgeSet := by
    ext e
    rw [← mem_edgeFinset, ← mem_edgeFinset, ua,ub]
  have hverts_eq : A.1.sub.verts = B'.1.sub.verts := by
    rw [verts_eq_support_of_connected_of_edgeSet_nonempty A.1 A.2 hEdge_ne,
      verts_eq_support_of_connected_of_edgeSet_nonempty B'.1 B'.2 (hEdge_eq ▸ hEdge_ne)]
    ext v
    simp only [SimpleGraph.Subgraph.mem_support]
    constructor
    · rintro ⟨w, hvw⟩
      have hm : s(v, w) ∈ B'.1.sub.edgeSet := hEdge_eq ▸ SimpleGraph.Subgraph.mem_edgeSet.mpr hvw
      exact ⟨w, SimpleGraph.Subgraph.mem_edgeSet.mp hm⟩
    · rintro ⟨w, hvw⟩
      have hm : s(v, w) ∈ A.1.sub.edgeSet := hEdge_eq.symm ▸ SimpleGraph.Subgraph.mem_edgeSet.mpr hvw
      exact ⟨w, SimpleGraph.Subgraph.mem_edgeSet.mp hm⟩
  have hsub_eq : A.1.sub = B'.1.sub := by
    refine SimpleGraph.Subgraph.ext hverts_eq ?_
    funext u v; apply propext
    change s(u, v) ∈ A.1.sub.edgeSet ↔ s(u, v) ∈ B'.1.sub.edgeSet
    rw [hEdge_eq]
  have hst_eq : A.1.stamp = B'.1.stamp := by
    funext e
    by_cases he : e ∈ edgeFinset (A : StampedSubgraph G (Fin m))
    · rw [ua, Finset.mem_union] at he
      rcases he with h1 | h2
      · have hne1 : p.1.1.stamp e ≠ none := (p.1.1.stamp_support e).mpr (mem_edgeFinset.mp h1)
        rw [ja.2 e hne1, jb.2 e hne1]
      · have hne2 : p.2.1.stamp e ≠ none := (p.2.1.stamp_support e).mpr (mem_edgeFinset.mp h2)
        rw [ka.2 e hne2, kb.2 e hne2]
    · have heA : e ∉ A.1.sub.edgeSet := fun h => he (mem_edgeFinset.mpr h)
      have heB : e ∉ B'.1.sub.edgeSet := by rwa [← hEdge_eq]
      rw [A.1.stamp_eq_none_of_not_mem heA, B'.1.stamp_eq_none_of_not_mem heB]
  exact Subtype.ext (StampedSubgraph.ext hsub_eq hst_eq)

lemma submass29 {M c B L : ℝ} (hm : 0 < M) (hl : 0 < L) (w : Sym2 V → ℝ)
    (hw : ∀ e, 0 ≤ w e) (wl : Sym2 V → Fin m → ℝ) (hw' : ∀ e l, 0 ≤ wl e l)
    (H H₁ H₂ : C) (hp : pieces29 H (H₁,H₂)) (hu : stampVariation H.1 = 0) :
    weightP M c B L w wl H ≤ weightP M c B L w wl H₁ * weightP M c B L w wl H₂ := by
  obtain ⟨h1H,h2H,hdisj,hunion⟩ := hp
  change H₁.1 ≤ H.1 at h1H
  change H₂.1 ≤ H.1 at h2H
  change Disjoint (edgeFinset H₁.1) (edgeFinset H₂.1) at hdisj
  change edgeFinset H.1 = edgeFinset H₁.1 ∪ edgeFinset H₂.1 at hunion
  have zero (X : C) (hx : X.1 ≤ H.1) : stampVariation X.1 = 0 :=
    le_antisymm ((stampVariation_mono hx).trans hu.le) (stampVariation_nonneg _)
  have ec (X : C) : edgeCount X.1 = (edgeFinset X.1).card :=
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)
  have pen : Real.exp (-penaltyS c B L H.1) ≤
      Real.exp (-penaltyS c B L H₁.1) * Real.exp (-penaltyS c B L H₂.1) := by
    rw [← Real.exp_add, Real.exp_le_exp, ← neg_add, neg_le_neg_iff]
    simp only [penaltyS,hu,zero _ h1H,zero _ h2H,ec,hunion,Finset.card_union_of_disjoint hdisj,
      Nat.cast_add,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,add_zero,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [show (0:ℝ) ≤ (edgeFinset H₁.1).card * ((edgeFinset H₂.1).card:ℝ) by positivity]
  have cap := cap_union hm w (fun e _ => hw e) h1H.1 h2H.1 (Set.disjoint_left.mpr
    fun _ a b => Finset.disjoint_left.mp hdisj (mem_edgeFinset.mpr a) (mem_edgeFinset.mpr b))
  have hprod_eq : edgeWeightProd wl (H : StampedSubgraph G (Fin m)) =
      edgeWeightProd wl (H₁ : StampedSubgraph G (Fin m)) *
      edgeWeightProd wl (H₂ : StampedSubgraph G (Fin m)) := by
    unfold edgeWeightProd
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    · apply Finset.prod_congr rfl
      intro e he
      have he1 : e ∈ H₁.1.sub.edgeSet := mem_edgeFinset.mp he
      rw [h1H.2 e ((H₁.1.stamp_support e).mpr he1)]
    · apply Finset.prod_congr rfl
      intro e he
      have he2 : e ∈ H₂.1.sub.edgeSet := mem_edgeFinset.mp he
      rw [h2H.2 e ((H₂.1.stamp_support e).mpr he2)]
  unfold weightP
  rw [hprod_eq]
  have ep (X : C) : 0 ≤ edgeWeightProd wl X.1 := by
    apply Finset.prod_nonneg
    intro e _
    split <;> first | exact zero_le_one | apply hw'
  refine (mul_le_mul_of_nonneg_right (mul_le_mul pen cap (Real.exp_pos _).le
    (by positivity)) (mul_nonneg (ep _) (ep _))).trans_eq ?_
  ring


def flat29 (X : C) := X.1.sub.coe.IsAcyclic ∧ stampVariation X.1 = 0

lemma cut29 (F : Finset (Sym2 V)) (X : C) (hx : flat29 X) (g r : ℕ)
    (hr : 100 ≤ r) (hg : 4*g ≤ r) (hi : r < stampedRank F X.1) :
    X.1.sub.edgeSet.Nonempty ∧ ∃ p : C × C, pieces29 X p ∧
      (flat29 p.1 ∧ g ≤ stampedRank F p.1.1 ∧ stampedRank F p.1.1 < stampedRank F X.1) ∧
      (flat29 p.2 ∧ g ≤ stampedRank F p.2.1 ∧ stampedRank F p.2.1 < stampedRank F X.1) := by
  let μ := fun e : Sym2 V => if e ∈ F then (1:ℝ) else 0
  have eq (Y : C) (hy : Y.1.sub.coe.IsAcyclic) :
      ∑ e ∈ edgeFinset Y.1, μ e = (stampedRank F Y.1 : ℝ) := by
    rw [stampedRank_eq_cycleRank_add F Y]
    have h := hy.ncard_edgeSet_add_card_connectedComponent
    rw [(SimpleGraph.card_connectedComponent_eq_one_iff).mpr Y.2.coe,coe_edgeSet_ncard] at h
    have zz : cycleRank Y.1 = 0 := by
      rw [cycleRank,edgeCount_eq_ncard,vertexCount_eq_natCard]; omega
    rw [zz,zero_add]
    unfold μ distinguishedCount
    rw [Finset.sum_boole,Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 2
    ext; simp [mem_edgeFinset]
  have hd : 100 ≤ ∑ e ∈ edgeFinset X.1, μ e := by
    rw [eq X hx.1]; exact_mod_cast (show 100 ≤ stampedRank F X.1 by omega)
  constructor
  · by_contra! hn
    simp [edgeFinset,hn] at hd
    norm_num at hd
  obtain ⟨J,K,hj,hk,dis,un,a,b⟩ := exists_connected_edge_split X μ
    (by intros; unfold μ; split <;> norm_num) (by intros; unfold μ; split <;> norm_num) hd
  have sub (Y : C) (h : Y.1 ≤ X.1) : flat29 Y :=
    ⟨acyclic_sub29 h.1 hx.1,le_antisymm ((stampVariation_mono h).trans hx.2.le)
      (stampVariation_nonneg _)⟩
  have add := Finset.sum_union dis (f:=μ)
  rw [← un,eq X hx.1,eq J (sub J hj).1,eq K (sub K hk).1] at add
  rw [eq X hx.1,eq J (sub J hj).1,div_le_iff₀ (by norm_num)] at a
  rw [eq X hx.1,eq K (sub K hk).1,div_le_iff₀ (by norm_num)] at b
  norm_cast at add a b
  exact ⟨(J,K),⟨hj,hk,dis,un⟩,⟨sub J hj,by dsimp; omega,by dsimp; omega⟩,
    ⟨sub K hk,by dsimp; omega,by dsimp; omega⟩⟩

lemma rank_window29 (F : Finset (Sym2 V)) (W : C → ℝ) (hw : ∀ X, 0 ≤ W X)
    (s : Finset C) (g r : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hs : ∀ X ∈ s, g ≤ stampedRank F X.1 ∧ stampedRank F X.1 ≤ r)
    (hz : ∀ j, g ≤ j → j ≤ r → rankSum F W j ≤ a) :
    ∑ X ∈ s, W X ≤ ((r:ℝ)+1)*a := by
  let t := Finset.Icc g r
  calc
    _ = ∑ X ∈ s, ∑ j ∈ t, if stampedRank F X.1 = j then W X else 0 := by
      apply Finset.sum_congr rfl
      intro X hx
      simp [t,hs X hx]
    _ ≤ ∑ j ∈ t, a := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨l,u⟩ := Finset.mem_Icc.mp hj
      refine le_trans ?_ (hz j l u)
      unfold rankSum
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
        intro X _ _; split <;> simp [hw])
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ ha
      unfold t
      rw [Nat.card_Icc]
      exact_mod_cast Nat.sub_le (r+1) g


theorem flat_sum29 (F : Finset (Sym2 V)) {M c B L : ℝ} (hm : 0 < M) (hl : 0 < L)
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (wl : Sym2 V → Fin m → ℝ) (hw' : ∀ e l, 0 ≤ wl e l)
    (g r : ℕ) (hr : 100 ≤ r) (hg : 4*g ≤ r) (a : ℝ) (ha : 0 ≤ a)
    (hz : ∀ j ≤ r, rankSum F (weightP (G:=G) M c B L w wl) j ≤ a)
    (hh : ∀ j, g ≤ j → j ≤ r → rankSum F (weightP (G:=G) M c B L w wl) j ≤ 1/(4*(r+1:ℝ))) :
    ∑ X : C with flat29 X, weightP M c B L w wl X ≤ ((r:ℝ)+1)*a + 1 := by
  let W : C → ℝ := weightP M c B L w wl
  have hw0 : ∀ X, 0 ≤ W X := weightP_nonneg M c B L w wl hw'
  let low := fun s : Finset C => s.filter (fun X => stampedRank F X.1 ≤ r)
  let big := fun s : Finset C => s.filter (fun X => ¬stampedRank F X.1 ≤ r)
  let t := fun n : ℕ => Finset.univ.filter (fun X : C =>
    flat29 X ∧ g ≤ stampedRank F X.1 ∧ stampedRank F X.1 < n)
  have bound (s : Finset C) (n : ℕ) (hs : ∀ X ∈ s, flat29 X)
      (hn : ∀ X ∈ big s, ∀ j < stampedRank F X.1, j < n)
      (ht : ∑ X ∈ t n, W X ≤ 1/2) : ∑ X ∈ big s, W X ≤ 1/4 := by
    have ex (X : C) (h : X ∈ big s) :
        ∃ p : C × C, pieces29 X p ∧ p ∈ t n ×ˢ t n := by
      obtain ⟨a1,a2⟩ := Finset.mem_filter.mp h
      obtain ⟨_,p,u,v,z⟩ := cut29 F X (hs X a1) g r hr hg (not_le.mp a2)
      exact ⟨p,u,Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,v.1,v.2.1,hn X h _ v.2.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.1,z.2.1,hn X h _ z.2.2⟩⟩⟩
    let f : C → C × C := fun X => if h : X ∈ big s then (ex X h).choose else (X,X)
    have spec (X : C) (h : X ∈ big s) : pieces29 X (f X) ∧ f X ∈ t n ×ˢ t n := by
      simp only [f,h,↓reduceDIte]
      exact (ex X h).choose_spec
    have inj : Set.InjOn f (big s : Set C) := by
      intro X hx Y hy heq
      have h := (spec Y hy).1
      rw [← heq] at h
      obtain ⟨u,v⟩ := Finset.mem_filter.mp (show X ∈ big s from hx)
      exact recover29 (spec X hx).1 h (cut29 F X (hs X u) g r hr hg (not_le.mp v)).1
    calc
      _ ≤ ∑ X ∈ big s, W (f X).1 * W (f X).2 := by
        apply Finset.sum_le_sum
        intro X hx
        exact submass29 hm hl w hw wl hw' X _ _ (spec X hx).1 (hs X (Finset.mem_filter.mp hx).1).2
      _ = ∑ p ∈ (big s).image f, W p.1 * W p.2 := (Finset.sum_image (f:=fun p : C × C => W p.1 * W p.2) inj).symm
      _ ≤ ∑ p ∈ t n ×ˢ t n, W p.1 * W p.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hp
          exact (spec X hX).2
        · exact fun _ _ _ => mul_nonneg (hw0 _) (hw0 _)
      _ ≤ 1/4 := by
        rw [Finset.sum_product]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        nlinarith [show 0 ≤ ∑ X ∈ t n, W X from Finset.sum_nonneg fun X _ => hw0 X]
  have recb (n : ℕ) : ∑ X ∈ t n, W X ≤ 1/2 := by
    induction n with
    | zero => simp [t]
    | succ n ih =>
      have l := rank_window29 F W hw0 (low (t (n+1))) g r (1/(4*(r+1:ℝ))) (by positivity)
        (fun X hx => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2.1,
          (Finset.mem_filter.mp hx).2⟩) hh
      have b := bound (t (n+1)) n (fun X hx => (Finset.mem_filter.mp hx).2.1)
        (by
          intro X hx j hj
          have u := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2.2
          omega) ih
      have eq : ((r:ℝ)+1)*(1/(4*(r+1:ℝ))) = 1/4 := by field_simp
      rw [eq] at l
      rw [← Finset.sum_filter_add_sum_filter_not (t (n+1)) (fun X => stampedRank F X.1 ≤ r)]
      change (∑ X ∈ low (t (n+1)), W X) + (∑ X ∈ big (t (n+1)), W X) ≤ _
      linarith
  let s := Finset.univ.filter (fun X : C => flat29 X)
  let n := Finset.univ.sup (fun X : C => stampedRank F X.1)
  have b := bound s n (fun X h => (Finset.mem_filter.mp h).2)
    (fun X _ j hj => lt_of_lt_of_le hj (Finset.le_sup (f:=fun Y : C => stampedRank F Y.1)
      (Finset.mem_univ X))) (recb n)
  have l := rank_window29 F W hw0 (low s) 0 r a ha (fun X hx =>
    ⟨Nat.zero_le _,(Finset.mem_filter.mp hx).2⟩) (fun j _ => hz j)
  change ∑ X ∈ s, W X ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not s (fun X => stampedRank F X.1 ≤ r)]
  exact (add_le_add l b).trans (by linarith)


lemma arm_fiber29 {M c B N : ℝ} (hm : 0 < M) (hc : 0 < c) (hn : 1 < N)
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (wl : Sym2 V → Fin m → ℝ)
    (hw' : ∀ e l, 0 ≤ wl e l) (hs : ∀ e, ∑ l, wl e l = w e)
    (D : G.Subgraph) (hD_conn : D.Connected) (ha : D.coe.IsAcyclic)
    (z : D.verts) (depth : ∀ v, D.coe.dist z v ≤ 2) (size : (D.edgeSet.ncard:ℝ) ≤ 2*Real.log N) :
    ∏ e ∈ (Set.toFinite D.edgeSet).toFinset, w e ≤ N ^ (4/c^2) *
      ∑ X : C with flat29 X ∧ X.1.sub = D, weightP M c B (Real.log N) w wl X := by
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

  let W : C → ℝ := weightP M c B (Real.log N) w wl
  have hflat (σ : ED → Fin m) : flat29 (mkSt σ) :=
    ⟨ha,variation_depth_two (mkSt σ).1 ⟨hD_conn.coe,ha⟩ z depth⟩
  have hi : ∑ σ, W (mkSt σ) ≤ ∑ X : C with flat29 X ∧ X.1.sub = D, W X := by
    rw [← Finset.sum_image (f:=W) (g:=mkSt) (fun _ _ _ _ h => hmk_inj h)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro X hx
      obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hflat σ,rfl⟩
    · exact fun X _ _ => weightP_nonneg _ _ _ _ _ _ hw' X
  have np : 0 < N := by linarith
  have lp := Real.log_pos hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (Real.rpow_pos_of_pos np (4/c^2)).le)
  rw [← sum_stampings_edgeWeightProd w wl hs D,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro σ _
  have prod : edgeWeightProd wl (mkSt σ).1 = ∏ e : ED, wl e.1 (σ e) := by
    unfold edgeWeightProd
    change (∏ e ∈ ED, _) = _
    rw [← Finset.prod_coe_sort ED]
    apply Finset.prod_congr rfl
    intro e _
    simp [mkSt,e.2]
  have pen : penaltyS c B (Real.log N) (mkSt σ).1 ≤ Real.log N * (4/c^2) := by
    rw [penaltyS,(hflat σ).2]
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,add_zero]
    change (D.edgeSet.ncard:ℝ)^2 / _ ≤ _
    field_simp
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) size 2]
  have cap : capFactor M w (mkSt σ).1.sub = 1 :=
    capFactor_eq_one_of_isAcyclic hm w D ha (fun e _ => hw e)
  unfold W weightP
  rw [cap,mul_one,prod,← mul_assoc,Real.rpow_def_of_pos np,← Real.exp_add]
  exact le_mul_of_one_le_left (Finset.prod_nonneg fun e _ => hw' _ _) (Real.one_le_exp_iff.mpr (by linarith))

theorem arms29 {K : ℕ} (hk : 10 ≤ K) {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/10) :
    let r := firstRank (K:=K) (by omega) δ (-64)
    ∀ᶠ N : ℝ in atTop, ∀ {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ} (F : Finset (Sym2 V)) {M c B : ℝ}, 0 < M → 0 < c →
      ∀ w : Sym2 V → ℝ, (∀ e, 0 ≤ w e) → ∀ (wl : Sym2 V → Fin m → ℝ),
      (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
      (∀ j ≤ r, rankSum F (weightP (G:=G) M c B (Real.log N) w wl) j ≤ N ^ rankThreshold K δ j) →
      ∀ s : Finset G.Subgraph, (∀ D ∈ s, D.Connected ∧ D.coe.IsAcyclic ∧
        (∃ z, ∀ v, D.coe.dist z v ≤ 2) ∧ (D.edgeSet.ncard:ℝ) ≤ 2*Real.log N) →
      (∑ D ∈ s, ∏ e ∈ (Set.toFinite D.edgeSet).toFinset, w e) ≤ N ^ (5 + 4/c^2) := by
  intro r
  let g := firstRank (K:=K) (by omega) δ (-30)
  obtain ⟨_,hr,hgr⟩ : K < g ∧ 100 ≤ r ∧ 4*g ≤ r := rank_range29 hk hd hu
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop (4*((r:ℝ)+1))] with N hn hn'
  intro V _ G m F M c B hm hc w hw wl hw' hs hz s hs'
  let W : (ConnStampedSubgraph G (Fin m)) → ℝ := weightP M c B (Real.log N) w wl
  have np : 0 < N := by linarith
  have all := flat_sum29 (G:=G) F hm (Real.log_pos hn) w hw wl hw' g r hr hgr (N^(2:ℝ)) (by positivity)
    (fun j hj => (hz j hj).trans (Real.rpow_le_rpow_of_exponent_le hn.le (threshold_two hk hd hu j)))
    (B:=B) (by
      intro j gj jr
      have anti : StrictAnti (rankThreshold K δ) := strictAnti_nat_of_succ_lt
        fun j => sub_pos.mp (rank_step29 hk hd hu j).1
      have ht : rankThreshold K δ g ≤ -30 := (first_spec _ _ _).1
      refine (hz j jr).trans ((Real.rpow_le_rpow_of_exponent_le hn.le
        (show rankThreshold K δ j ≤ -1 by linarith [anti.antitone gj])).trans ?_)
      rw [Real.rpow_neg_one,← one_div]
      exact one_div_le_one_div_of_le (by positivity) hn')
  have bound : ∑ X : (ConnStampedSubgraph G (Fin m)) with flat29 X, W X ≤ N^(5:ℝ) := by
    refine all.trans ?_
    norm_num
    have h2 : 1 ≤ N^2 := one_le_pow₀ hn.le
    have h3 : N ≤ N^3 := by nlinarith [mul_le_mul_of_nonneg_left h2 np.le]
    nlinarith [mul_le_mul_of_nonneg_right (show (r:ℝ)+2 ≤ N^3 by linarith) (sq_nonneg N)]
  rw [add_comm (5:ℝ),Real.rpow_add np]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (Real.rpow_pos_of_pos np _).le)
  let f := fun D : G.Subgraph => ∑ X : (ConnStampedSubgraph G (Fin m)) with flat29 X ∧ X.1.sub = D, W X
  refine le_trans (b:=∑ D ∈ s, N^(4/c^2)*f D) (Finset.sum_le_sum ?_) ?_
  · intro D hD
    obtain ⟨conn,acy,⟨z,d⟩,size⟩ := hs' D hD
    exact arm_fiber29 hm hc hn w hw wl hw' hs D conn acy z d size
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold f
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro X _
  have nn : 0 ≤ W X := weightP_nonneg _ _ _ _ _ _ hw' X
  by_cases h : flat29 X
  · simp [h]; split <;> simp [nn]
  · simp [h]

end CoulombR3.Section2






