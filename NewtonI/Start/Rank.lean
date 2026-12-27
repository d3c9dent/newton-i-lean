import NewtonI.Start.Heavy
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartRank.lean for the Newtonian initial density. -/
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

def boostCount (w : Sym2 V → ℝ) (N : ℝ) (H : G.Subgraph) :=
  (peakSet w N (edges (kruskalForest w H))).card

def hot (w : Sym2 V → ℝ) (N : ℝ) (H : G.Subgraph) :=
  (peakSet w N (chords w H)).card

def cold (w : Sym2 V → ℝ) (N : ℝ) (H : G.Subgraph) := (chords w H).card - hot w N H

lemma hot_split (w : Sym2 V → ℝ) (N : ℝ) (H : G.Subgraph) :
    hot w N H + boostCount w N H = (peakSet w N (edges H)).card := by
  let T := edges (kruskalForest w H)
  have eq : peakSet w N (chords w H) = peakSet w N (edges H) \ peakSet w N T := by
    ext e
    simp only [peakSet,chords,T,Finset.mem_filter,Finset.mem_sdiff]
    tauto
  rw [hot,eq]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _
    (mono_edges (kruskalForest_le w H)))

lemma hot_cold (w : Sym2 V → ℝ) (N : ℝ) (H : G.Subgraph) :
    hot w N H + cold w N H = (chords w H).card :=
  Nat.add_sub_of_le (Finset.card_le_card (Finset.filter_subset _ _))

lemma chord_count (w : Sym2 V → ℝ) (H : ConnStampedSubgraph G (Fin m))
    (J : Finset (Sym2 V)) :
    (chords w H.1.sub).card ≤ stampedRank J H.1 ∧
    stampedRank J H.1 ≤ (chords w H.1.sub).card + distinguishedCount J H.1 := by
  have t := (spanning w (show H.1.sub.Connected from H.2)).2.2
  rw [chords,t,Reduction.d,stampedRank,edgeCount,vertexCount]
  omega

lemma rank_costs (hg : Good F N A b σ x) (H : ConnStampedSubgraph G (Fin m))
    (J : Finset (Sym2 V)) (hj : ∀ e ∈ H.1.sub.edgeSet, e ∈ J → N ^ heavy ≤ W F N A x e) :
    2 * hot (W F N A x) N H.1.sub ≤ boostCount (W F N A x) N H.1.sub ∧
    stampedRank J H.1 ≤ 2 * boostCount (W F N A x) N H.1.sub + cold (W F N A x) N H.1.sub := by
  let w := W F N A x
  let L := H.1.sub
  have e : distinguishedCount J H.1 ≤ (peakSet w N (edges L)).card := by
    rw [distinguishedCount,← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro f h
    exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr h.1,hj _ h.1 h.2⟩
  have p : 3 * hot w N L ≤ (peakSet w N (edges L)).card := heavy_chords hg L
  have q := hot_split w N L
  have c := hot_cold w N L
  have r := (chord_count w H J).2
  change stampedRank J H.1 ≤ (chords w L).card + _ at r
  change 2 * hot w N L ≤ boostCount w N L ∧ stampedRank J H.1 ≤ 2 * boostCount w N L + cold w N L
  omega

end
end NewtonI.Start
