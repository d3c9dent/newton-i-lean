import CoulombR3.Section2.ReducePaper
import CoulombR3.Section3.WordsIntegral
open MeasureTheory Set SimpleGraph CoulombR3.Section2 CoulombR3.Section1
open scoped Classical ENNReal
namespace CoulombR3.Section3
open Sync Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1200000
variable {V : Type} [Fintype V] {G : SimpleGraph V}

lemma cap_spanning (D : G.Subgraph) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    {M : ℝ} (hm : 0 < M) :
    capFactor M w (⊤ : D.spanningCoe.Subgraph) = capFactor M w D := by
  unfold capFactor
  rw [negLogCap_eq_integral M hm w _ (fun e _ => hw e),negLogCap_eq_integral M hm w _ (fun e _ => hw e)]
  have eq (x : ℝ) : cycleRankAbove w (⊤ : D.spanningCoe.Subgraph) x = cycleRankAbove w D x := by
    apply le_antisymm
    · rw [rank_above,← kruskalForest_chords_above_ncard]
      have ac := embed_acyclic (kruskalForest w D) [] (by simpa using kruskalForest_isAcyclic w D)
      simp only [List.map_nil,List.not_mem_nil,Set.setOf_false,deleteEdges_empty] at ac
      refine (rank_drop_bound _ _ ac).trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
      intro e he
      rw [Set.mem_sdiff,mem_above,Subgraph.edgeSet_spanningCoe,Subgraph.edgeSet_spanningCoe] at he
      exact ⟨(mem_edgeSet_subgraphAbove_iff ..).mpr he.1,he.2⟩
    · let H := kruskalForest w (⊤ : D.spanningCoe.Subgraph)
      let B := asSub D.spanningCoe_le H
      have hv : B.verts = univ := by
        change H.verts = univ
        exact kruskalFold_verts _ _
      have ac : B.coe.IsAcyclic := kruskalForest_isAcyclic _ _
      rw [← kruskalForest_chords_above_ncard w (⊤ : D.spanningCoe.Subgraph)]
      refine (cycleRankAbove_le_forest w (D:=B) (J:=D) (by rw [hv]; exact subset_univ _) ac x).trans
        (Set.ncard_le_ncard ?_ (Set.toFinite _))
      intro e he
      refine ⟨?_,he.2⟩
      rw [mem_edgeSet_subgraphAbove_iff,Subgraph.edgeSet_top,Subgraph.edgeSet_spanningCoe]
      exact (mem_edgeSet_subgraphAbove_iff ..).mp he.1
  simp_rw [eq]

lemma shortest_words (R n : ℕ) (d : Fin n → ℝ) :
    Shortest d R (shortestGapSet R n d) := by
  refine ⟨card_shortestGapSet ..,?_⟩
  intro i hi j hj
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨b,rfl⟩ := (Tuple.sort d).surjective j
  apply Tuple.monotone_sort d
  have h : ¬ b.val < min R n := fun h => hj (Finset.mem_image.mpr
    ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)
  exact ((Finset.mem_filter.mp ha).2.trans_le (le_of_not_gt h)).le

def LagLaw (D : G.Subgraph) (w h τ : Sym2 V → ℝ) (R : ℕ) (M : ℝ)
    (U : Finset (Sym2 V)) :=
  ∀ {n : ℕ} (s : Sym2 V → ℝ) (E : Fin n → Sym2 V), Sorted D.spanningCoe s E →
    ∀ J, Shortest (gap (s ∘ E)) R J →
    (∏ j ∈ J, min 1 (M * gap (s ∘ E) j)) ≤
      capFactor M w (⊤ : D.spanningCoe.Subgraph) * ∏ e ∈ U, (1 + |s e - τ e| / h e)

lemma words_lags {D : G.Subgraph} {w h_e τ_e : Sym2 V → ℝ} {R : ℕ} {M_cap : ℝ}
    {U : Finset (Sym2 V)} (hw : ∀ e, 0 ≤ w e) (hm : 0 < M_cap)
    (law : LagLaw D w h_e τ_e R M_cap U) (t : (Set.toFinite D.edgeSet).toFinset → ℝ) :
      let D_e := (Set.toFinite D.edgeSet).toFinset
      let eFin : Fin D_e.card ≃ D_e := (Fintype.equivFinOfCardEq (Fintype.card_coe D_e)).symm
      let sv : Fin D_e.card → ℝ := (fun i => t (eFin i)) ∘ Tuple.sort (fun i => t (eFin i))
      let d : Fin (D_e.card - 1) → ℝ := fun p => sv ⟨p.val + 1, by omega⟩ - sv ⟨p.val, by omega⟩
      let s_ext : Sym2 V → ℝ := fun e => if h : e ∈ D_e then t ⟨e, h⟩ else 0
      (∏ p ∈ shortestGapSet R (D_e.card - 1) d, min 1 (M_cap * d p)) ≤
          capFactor M_cap w D * ∏ e ∈ U, (1 + |s_ext e - τ_e e| / h_e e) := by
  intro D_e eFin sv d s_ext
  let f := Tuple.sort (fun i => t (eFin i))
  let E : Fin D_e.card → Sym2 V := fun i => (eFin (f i)).val
  have eq : s_ext ∘ E = sv := by
    funext i
    exact dif_pos (eFin (f i)).2
  have so : Sorted D.spanningCoe s_ext E := by
    refine ⟨Subtype.val_injective.comp (eFin.injective.comp f.injective),?_,?_⟩
    · intro e
      rw [Subgraph.edgeSet_spanningCoe,← Set.Finite.mem_toFinset (Set.toFinite D.edgeSet)]
      constructor
      · intro he
        obtain ⟨i,hi⟩ := (eFin.surjective.comp f.surjective) (⟨e,he⟩ : D_e)
        exact ⟨i,congrArg Subtype.val hi⟩
      rintro ⟨i,rfl⟩
      exact (eFin (f i)).2
    rw [eq]
    exact Tuple.monotone_sort _
  have a := law s_ext E so
  rw [eq] at a
  rw [cap_spanning D w hw hm] at a
  exact a _ (shortest_words R _ d)

end
end CoulombR3.Section3

