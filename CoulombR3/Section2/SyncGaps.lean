import CoulombR3.Section2.SyncCover
open Filter SimpleGraph Set MeasureTheory
open scoped Classical Topology
namespace CoulombR3.Section2.Sync
variable {V : Type} [Fintype V] {D : SimpleGraph V}

variable {n : ℕ}
def gap (t : Fin n → ℝ) (i : Fin (n-1)) :=
  t ⟨i.val+1,by omega⟩ - t ⟨i.val,by omega⟩

def Shortest (d : Fin n → ℝ) (R : ℕ) (J : Finset (Fin n)) :=
  J.card = min R n ∧ ∀ i ∈ J, ∀ j ∉ J, d i ≤ d j

lemma shortest_exists (d : Fin n → ℝ) (R : ℕ) : ∃ J, Shortest d R J := by
  let S := Finset.univ.filter (fun i : Fin n => i.val < R)
  let σ := Tuple.sort d
  refine ⟨S.image σ,?_,?_⟩
  · rw [Finset.card_image_of_injective _ σ.injective]
    refine Finset.card_bij (t:=Finset.range (min R n)) (fun i _ => i.val) ?_ ?_ ?_ |>.trans
      (Finset.card_range _)
    · intro i hi
      exact Finset.mem_range.mpr (lt_min (Finset.mem_filter.mp hi).2 i.isLt)
    · intro i _ j _ h; exact Fin.ext h
    · intro j hj
      obtain ⟨a,b⟩ := lt_min_iff.mp (Finset.mem_range.mp hj)
      exact ⟨⟨j,b⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩,rfl⟩
  intro i hi j hj
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨l,rfl⟩ := σ.surjective j
  have a : k.val < R := (Finset.mem_filter.mp hk).2
  have b : ¬ l.val < R := fun h => hj (Finset.mem_image.mpr
    ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)
  exact Tuple.monotone_sort d (show k ≤ l by omega)

lemma shortest_count {d : Fin n → ℝ} {R : ℕ} {J : Finset (Fin n)} (h : Shortest d R J)
    (x : ℝ) : min R (Finset.univ.filter fun i => d i < x).card ≤ (J.filter fun i => d i < x).card := by
  by_cases z : ∀ i ∈ J, d i < x
  · rw [Finset.filter_true_of_mem z,h.1]
    exact min_le_min_left _ (by simpa using Finset.card_filter_le (s:=Finset.univ) (fun i => d i < x))
  push Not at z
  obtain ⟨i,hi,hx⟩ := z
  refine (min_le_right _ _).trans (Finset.card_le_card ?_)
  intro j hj
  have hj' := (Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨by by_contra ha; linarith [h.2 i hi j ha],hj'⟩

def Sorted (D : SimpleGraph V) (s : Sym2 V → ℝ) (E : Fin n → Sym2 V) :=
  Function.Injective E ∧ (∀ e, e ∈ D.edgeSet ↔ ∃ i, E i = e) ∧ Monotone (s ∘ E)

lemma sorted_exists (D : SimpleGraph V) (s : Sym2 V → ℝ) :
    ∃ E : Fin D.edgeSet.ncard → Sym2 V, Sorted D s E := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card D.edgeSet = D.edgeSet.ncard by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq])).symm
  let f := fun i => s (e i).val
  let σ := Tuple.sort f
  refine ⟨fun i => (e (σ i)).val,fun i j h => σ.injective (e.injective (Subtype.ext h)),?_,
    Tuple.monotone_sort f⟩
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := (σ.trans e).surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩; exact (e (σ i)).property

lemma rank_runs {s : Sym2 V → ℝ} {E : Fin n → Sym2 V} (ho : Sorted D s E)
    (K : SimpleGraph V) (hk : K ≤ D) (B : Finset (Sym2 V)) (δ : ℝ)
    (span : ∀ S, loopSet K S → Disjoint S B → ∀ e ∈ S, ∀ f ∈ S, |s e-s f| < δ) :
    graphNullity K ≤ B.card + (Finset.univ.filter fun i => gap (s ∘ E) i < δ).card := by
  let I := Finset.univ.filter fun i => gap (s ∘ E) i < δ
  let right := fun i : Fin (n-1) => E ⟨i.val+1,by omega⟩
  let cut := B ∪ I.image right
  let L := K.deleteEdges (cut : Set (Sym2 V))
  have ac : L.IsAcyclic := by
    intro u p hp
    let S := p.edges.toFinset
    have loop : loopSet L S := ⟨u,p,hp,rfl⟩
    have mem (e) (he : e ∈ S) : e ∈ K.edgeSet ∧ e ∉ cut := by
      have a := p.edges_subset_edgeSet (List.mem_toFinset.mp he)
      rw [edgeSet_deleteEdges] at a
      exact a
    have no : Disjoint S B := Finset.disjoint_left.mpr fun e a b =>
      (mem e a).2 (Finset.mem_union_left _ b)
    have diam := span S (loop_mono (deleteEdges_le _) loop) no
    have unique (i j : Fin n) (hi : E i ∈ S) (hj : E j ∈ S) : j ≤ i := by
      by_contra! h
      let a : Fin (n-1) := ⟨j.val-1,by omega⟩
      have eq : (⟨a.val+1,by omega⟩ : Fin n) = j := Fin.ext (by dsimp [a]; omega)
      have small : a ∈ I := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        rw [gap,eq]
        have hle := ho.2.2 (show i ≤ (⟨a.val,by omega⟩ : Fin n) by change i.val ≤ j.val-1; omega)
        exact lt_of_le_of_lt (sub_le_sub_left hle _) ((le_abs_self _).trans_lt (diam _ hj _ hi))
      exact (mem _ hj).2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,small,congrArg E eq⟩))
    obtain ⟨e,he,f,hf,hne⟩ := Finset.one_lt_card.mp (show 1 < S.card by have := loop_card loop; omega)
    obtain ⟨i,rfl⟩ := (ho.2.1 e).mp (SimpleGraph.edgeSet_mono hk (mem e he).1)
    obtain ⟨j,rfl⟩ := (ho.2.1 f).mp (SimpleGraph.edgeSet_mono hk (mem f hf).1)
    exact hne (congrArg E (le_antisymm (unique j i hf he) (unique i j he hf)))
  refine (rank_drop_bound K L ac).trans ?_
  have sub : K.edgeSet \ L.edgeSet ⊆ (cut : Set (Sym2 V)) := by
    unfold L; rw [edgeSet_deleteEdges]; grind
  refine (Set.ncard_le_ncard sub (Set.toFinite _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)

theorem strict_span
    {x Δ eps C₁ C₂ : ℝ} (hx : 0 < x) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hΔ_le : Δ ≤ eps / x)
    (heps1 : C₁ * eps ≤ 1 / 4)
    (heps2 : (2 * C₂ * C₁ + 1) * eps < 1 / 2)
    (C : Finset (Sym2 V))
    (h_e τ_e s_e m_e : Sym2 V → ℝ)
    (hh_nn : ∀ e ∈ C, 0 ≤ h_e e)
    (hh_le : ∀ e ∈ C, h_e e ≤ C₁ * Δ)
    (hmτ : ∀ e ∈ C, |m_e e - τ_e e| ≤ C₂ * h_e e)
    (hmm : ∀ e ∈ C, ∀ f ∈ C, |m_e e - m_e f| ≤ Δ)
    (hsurv : ∀ e ∈ C, h_e e ≤ (4 * x)⁻¹ → h_e e + |s_e e - τ_e e| ≤ (4 * x)⁻¹) :
    ∀ e ∈ C, ∀ f ∈ C, |s_e e - s_e f| < 1 / x := by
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
  have hmid : |m_e e - τ_e e| + |m_e e - m_e f| + |m_e f - τ_e f| < 1 / (2 * x) := by
    have hsum : |m_e e - τ_e e| + |m_e e - m_e f| + |m_e f - τ_e f| ≤ (2 * C₂ * C₁ + 1) * Δ := by
      linarith [hmm e he f hf]
    have h1 : (2 * C₂ * C₁ + 1) * Δ ≤ (2 * C₂ * C₁ + 1) * (eps / x) :=
      mul_le_mul_of_nonneg_left hΔ_le (by positivity)
    have h2 : (2 * C₂ * C₁ + 1) * (eps / x) = ((2 * C₂ * C₁ + 1) * eps) / x := by ring
    have h3 : ((2 * C₂ * C₁ + 1) * eps) / x < (1 / 2) / x :=
      div_lt_div_of_pos_right heps2 hx
    have h4 : (1 / 2 : ℝ) / x = 1 / (2 * x) := by field_simp [hx.ne']
    linarith
  have hend : (4 * x)⁻¹ + (4 * x)⁻¹ + 1 / (2 * x) = 1 / x := by
    field_simp [hx.ne']; ring
  linarith [h14 e he, h14 f hf]

lemma loop_above {w : Sym2 V → ℝ} {x : ℝ} {S : Finset (Sym2 V)} (h : loopSet (above D w x) S) :
    loopSet D S ∧ ∀ e ∈ S, x < w e := by
  refine ⟨loop_mono (Subgraph.spanningCoe_le _) h,?_⟩
  obtain ⟨v,p,hp,rfl⟩ := h
  exact fun _ he => (mem_above.mp (p.edges_subset_edgeSet (List.mem_toFinset.mp he))).2

lemma rank_gaps {s : Sym2 V → ℝ} {E : Fin n → Sym2 V} (ho : Sorted D s E)
    {R : ℕ} (hr : graphNullity D ≤ R) {J : Finset (Fin (n-1))}
    (hj : Shortest (gap (s ∘ E)) R J) (hd : ∀ i ∈ J, 0 < gap (s ∘ E) i)
    (w : Sym2 V → ℝ) (B : Finset (Sym2 V)) {x : ℝ} (hx : 0 < x)
    (span : ∀ S, loopSet (above D w x) S → Disjoint S B → ∀ e ∈ S, ∀ f ∈ S, |s e-s f| < 1/x) :
    (cycleRankAbove w (⊤ : D.Subgraph) x : ℝ) ≤ B.card +
      ∑ j ∈ J, if x < (gap (s ∘ E) j)⁻¹ then (1:ℝ) else 0 := by
  have le : above D w x ≤ D := Subgraph.spanningCoe_le _
  have a := (rank_mono le).trans hr
  have b := rank_runs ho _ le B _ span
  have c := shortest_count hj (1/x)
  rw [rank_above,Finset.sum_boole]
  have eq : J.filter (fun i => x < (gap (s ∘ E) i)⁻¹) =
      J.filter (fun i => gap (s ∘ E) i < 1/x) := by
    ext i
    by_cases h : i ∈ J
    · simp only [Finset.mem_filter,h,true_and,← one_div,lt_div_iff₀ (hd i h),lt_div_iff₀ hx,mul_comm]
    · simp [h]
  rw [eq]
  exact_mod_cast (show graphNullity (above D w x) ≤ B.card +
    (J.filter fun i => gap (s ∘ E) i < 1/x).card by omega)


def Single (D : SimpleGraph V) (q : Sym2 V → ℝ → ℝ) (w : Sym2 V → ℝ)
    (k : ℕ) (b ε : ℝ) : Prop :=
  ∃ S, loopSet D S ∧ S.card ≤ k ∧ (∀ e ∈ S, b < w e) ∧
    ∃ h : S.Nonempty, ε < cycleSpan q S h * cycleMinWeight w S h

def Central (q : Sym2 V → ℝ → ℝ) (h τ : Sym2 V → ℝ) (A B : ℝ) (e : Sym2 V) :=
  0 < h e ∧ h e ≤ A*(q e (3/4)-q e (1/4)) ∧
  |q e (1/2) - τ e| ≤ B*h e

lemma span_controls {q : Sym2 V → ℝ → ℝ} (hq : ∀ e, Monotone (q e))
    {S : Finset (Sym2 V)} (ne : S.Nonempty) {e : Sym2 V} (he : e ∈ S) :
    q e (3/4) - q e (1/4) ≤ cycleSpan q S ne ∧
    q e (1/2) ∈ Icc (cycleLeft q S ne) (cycleRight q S ne) := by
  have a : cycleLeft q S ne ≤ q e (1/4) := Finset.inf'_le _ he
  have b : q e (3/4) ≤ cycleRight q S ne := Finset.le_sup' (fun f => q f (3/4)) he
  exact ⟨sub_le_sub b a,a.trans (hq _ (by norm_num)),(hq _ (by norm_num)).trans b⟩

theorem lag_integrated {R k : ℕ} {s : Sym2 V → ℝ} {E : Fin n → Sym2 V}
    (ho : Sorted D s E) (hr : graphNullity D ≤ R) {J : Finset (Fin (n-1))}
    (hj : Shortest (gap (s ∘ E)) R J) {M b ε A B : ℝ}
    (hm : 0 < M) (hb : b ≤ M) (ha : 0 ≤ A) (hc : 0 ≤ B)
    (h1 : A*ε ≤ 1/4) (h2 : (2*B*A+1)*ε < 1/2)
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ D.edgeSet, 0 ≤ w e)
    (q : Sym2 V → ℝ → ℝ) (hq : ∀ e, Monotone (q e))
    (h τ : Sym2 V → ℝ) (central : ∀ e ∈ (above D w M).edgeSet, Central q h τ A B e)
    (small : ∀ S, loopSet (above D w M) S → S.card ≤ k)
    (safe : ¬ Single D q w k b ε) :
    let U := cyclic (above D w M)
    U.card ≤ R*k ∧
      (∏ j ∈ J, min 1 (M * gap (s ∘ E) j)) ≤ capFactor M w (⊤ : D.Subgraph) *
        ∏ e ∈ U, (1 + |s e - τ e| / h e) := by
  intro U
  have top : above D w M ≤ D := Subgraph.spanningCoe_le _
  refine ⟨cyclic_bound _ _ ((rank_mono top).trans hr) small,?_⟩
  have hp (e) (he : e ∈ U) := (central e ((Set.Finite.mem_toFinset _).mp
    (Finset.mem_filter.mp he).1)).1
  have nn (i : Fin (n-1)) : 0 ≤ gap (s ∘ E) i := sub_nonneg.mpr
    (ho.2.2 (by change i.val ≤ i.val+1; omega))
  by_cases hd : ∀ i ∈ J, 0 < gap (s ∘ E) i
  swap
  · push Not at hd
    obtain ⟨i,hi,hi'⟩ := hd
    rw [Finset.prod_eq_zero hi (by rw [le_antisymm hi' (nn i),mul_zero,min_eq_right zero_le_one])]
    refine mul_nonneg (capFactor_pos _ _ _).le (Finset.prod_nonneg ?_)
    intro e he; have := hp e he
    positivity
  refine lemma_2_10_lags_integration hm w _ (by simpa using hw) U h τ s hp J _ (fun j _ => nn j) ?_
  intro x hx
  have xp := hm.trans hx
  let bad := U.filter (fun e => (4*(h e + |s e - τ e|))⁻¹ < x ∧ x ≤ (4*h e)⁻¹)
  rw [Finset.sum_boole]
  apply rank_gaps ho hr hj hd w bad xp
  intro S loop dis
  have le : above D w x ≤ above D w M := by
    intro i j a
    exact ⟨a.1,hx.trans a.2⟩
  have l := loop_mono le loop
  have ne : S.Nonempty := Finset.card_pos.mp (by have := loop_card loop; omega)
  have mem (e) (he : e ∈ S) : e ∈ U := cyclic_iff.mpr ⟨S,l,he⟩
  have ce (e) (he : e ∈ S) := central e ((Set.Finite.mem_toFinset _).mp
    (Finset.mem_filter.mp (mem _ he)).1)
  obtain ⟨base,heavy⟩ := loop_above loop
  have bound : cycleSpan q S ne ≤ ε/x := by
    have low : x ≤ cycleMinWeight w S ne := Finset.le_inf' ne w fun e he => (heavy _ he).le
    rw [le_div_iff₀ xp]
    by_contra! hgt
    exact safe ⟨S,base,small S l,fun e he => hb.trans_lt (hx.trans (heavy _ he)),ne,
      hgt.trans_le (mul_le_mul_of_nonneg_left low (cycleSpan_nonneg q hq _ ne))⟩
  refine strict_span xp ha hc bound h1 h2 S h τ s (fun e => q e (1/2))
    (fun e he => (hp e (mem e he)).le)
    (fun e he => (ce e he).2.1.trans (mul_le_mul_of_nonneg_left (span_controls hq ne he).1 ha))
    (fun e he => (ce e he).2.2) ?_ ?_
  · intro e he f hf
    obtain ⟨a,b⟩ := (span_controls hq ne he).2
    obtain ⟨c,d⟩ := (span_controls hq ne hf).2
    rw [cycleSpan,abs_le]; constructor <;> linarith
  · intro e he hh
    by_contra! hgt
    have ep := hp e (mem _ he)
    refine Finset.disjoint_left.mp dis he (Finset.mem_filter.mpr ⟨mem _ he,?_,?_⟩)
    · rw [inv_lt_comm₀ (by positivity) xp]
      rw [← one_div] at hgt ⊢
      field_simp at hgt ⊢
      linarith
    · rw [le_inv_comm₀ xp (by positivity)]
      rw [← one_div] at hh ⊢
      field_simp at hh ⊢
      linarith

end CoulombR3.Section2.Sync



