import NewtonI.Start.Nullity
import CoulombR3.Section2.ReduceTree
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartHeavy.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


open Reduction
variable {b σ ζ : ℝ} {x : V → Pt} {w : Sym2 V → ℝ}

lemma closed_cut (w : Sym2 V → ℝ) (r : ℝ) :
    ∃ a : ℝ, ∀ e, a < w e ↔ r ≤ w e := by
  let S := Finset.univ.filter fun e => w e < r
  rcases S.eq_empty_or_nonempty with h|h
  · refine ⟨r-1,fun e => ?_⟩
    have k : r ≤ w e := le_of_not_gt (fun t =>
      Finset.notMem_empty e (h ▸ (show e ∈ S from Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩)))
    exact iff_of_true (by linarith) k
  obtain ⟨i,hi,large⟩ := Finset.exists_max_image S w h
  refine ⟨w i,fun e => ⟨fun t => le_of_not_gt fun d =>
    t.not_ge (large e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩)),
    fun t => lt_of_lt_of_le (Finset.mem_filter.mp hi).2 t⟩⟩

lemma degree_eq (D : SimpleGraph V) (v : V) (i j : Fintype (D.neighborSet v)) :
    @SimpleGraph.degree _ D v i = @SimpleGraph.degree _ D v j := by
  rw [Subsingleton.elim i j]

lemma good_degree (hg : Good F N A b σ x) (H : G.Subgraph)
    (he : ∀ e ∈ H.edgeSet, N ^ heavy ≤ W F N A x e) :
    ∀ v, H.coe.degree v ≤ 2 := by
  intro v
  by_contra! h
  rw [←card_neighborFinset_eq_degree] at h
  obtain ⟨i,hi,j,hj,d,hd,ij,id,jd⟩ := Finset.two_lt_card.mp h
  have h' (y : H.verts) (hy : y ∈ H.coe.neighborFinset v) :
      high F N A heavy x v.val y.val := by
    have adj : H.Adj v y := (H.coe.mem_neighborFinset _ _).mp hy
    exact ⟨(H.adj_sub adj).ne,he _ adj⟩
  exact hg.2.2 ⟨v.val,i.val,j.val,d.val,Or.inl
    ⟨fun q => ij (Subtype.ext q),(h' d hd).1.symm,fun q => id (Subtype.ext q.symm),
      fun q => jd (Subtype.ext q.symm),h' i hi,h' j hj,h' d hd⟩⟩

def peakSet (w : Sym2 V → ℝ) (N : ℝ) (S : Finset (Sym2 V)) :=
  S.filter fun e => N ^ heavy ≤ w e

def chords (w : Sym2 V → ℝ) (H : G.Subgraph) := edges H \ edges (kruskalForest w H)

lemma peak_card (H : G.Subgraph) (a : ℝ) (cut : ∀ e, a < w e ↔ N ^ heavy ≤ w e) :
    (peakSet w N (edges H)).card = (subgraphAbove w H a).edgeSet.ncard := by
  rw [←card_edges]
  apply congrArg Finset.card
  ext e
  simp [peakSet,edges,mem_edgeSet_subgraphAbove_iff,cut]

theorem heavy_chords (hg : Good F N A b σ x) (H : G.Subgraph) :
    3 * (peakSet (W F N A x) N (chords (W F N A x) H)).card ≤
      (peakSet (W F N A x) N (edges H)).card := by
  let w := W F N A x
  obtain ⟨a,cut⟩ := closed_cut w (N^heavy)
  let J := subgraphAbove w H a
  have deg := good_degree hg J fun e h => (cut e).mp ((mem_edgeSet_subgraphAbove_iff _ _ _ _).mp h).2
  have eq : peakSet w N (chords w H) =
      (Set.toFinite (J.edgeSet \ (kruskalForest w H).edgeSet)).toFinset := by
    ext e
    simp [peakSet,chords,edges,J,mem_edgeSet_subgraphAbove_iff,cut]
    tauto
  change 3 * (peakSet w N (chords w H)).card ≤ (peakSet w N (edges H)).card
  rw [eq,peak_card _ a cut,←Set.ncard_eq_toFinset_card,kruskalForest_chords_above_ncard,
    ←coe_edgeSet_ncard]
  exact nullity_two J.coe fun v => le_trans (degree_eq _ _ _ _).le (deg v)

end
end NewtonI.Start
