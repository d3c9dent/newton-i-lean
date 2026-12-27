import CoulombR3.Section3.Count
import CoulombR3.Section3.DiagonalStays
import CoulombR3.Section2.PackTree
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Counting
open Section1 Section2 SimpleGraph
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {m h n : ℕ} {z U : ℝ}


/-! §3.10. The ambient complete graph records exactly the assignments on D. -/
def graph (D : SimpleGraph V) : (⊤ : SimpleGraph V).Subgraph := SimpleGraph.toSubgraph D le_top

abbrev Tags (D : SimpleGraph V) (m : ℕ) := D.edgeSet → Fin m

def tagged (D : SimpleGraph V) (a : Tags D m) : StampedSubgraph (⊤ : SimpleGraph V) (Fin m) where
  sub := graph D
  stamp e := if he : e ∈ D.edgeSet then some (a ⟨e, he⟩) else none
  stamp_support e := by
    change _ ↔ e ∈ D.edgeSet
    split <;> simp_all

def nodes (H : G.Subgraph) : Finset V := Finset.univ.filter (· ∈ H.verts)
@[simp] lemma in_nodes (H : G.Subgraph) (v : V) : v ∈ nodes H ↔ v ∈ H.verts := by simp [nodes]

def core (D : SimpleGraph V) := doublePrune (graph D)
def height (D : SimpleGraph V) := max 1 (nodes (core D)).card
def comparisons (D : SimpleGraph V) := Finset.univ.filter fun v => subDeg (core D) v = 2

lemma pruned_loss (H : G.Subgraph) :
    (Diagonal.edges H).card + (nodes (pruneOnce H)).card ≤
    (Diagonal.edges (pruneOnce H)).card + (nodes H).card := by
  let p := fun v w => H.Adj v w ∧ v ∉ (pruneOnce H).verts
  have e := Diagonal.count_extra (pruneOnce_le H) p (by
    intro v w a b
    by_cases hv : v ∈ (pruneOnce H).verts
    · exact Or.inr ⟨H.symm.symm v w a, fun hw => b ⟨hv,hw,a⟩⟩
    · exact Or.inl ⟨a,hv⟩)
  let b := fun (J : G.Subgraph) v => if v ∈ J.verts then 1 else 0
  have f : ∀ J : G.Subgraph, ∑ v, b J v = (nodes J).card := by
    intro J
    simp [b, Finset.sum_boole, nodes]
  have q : ∑ v, (Diagonal.num p v + b (pruneOnce H) v) ≤ ∑ v, b H v := by
    apply Finset.sum_le_sum
    intro v _
    by_cases hv : v ∈ (pruneOnce H).verts
    · simp [Diagonal.num, p, b, hv, (pruneOnce_le H).1 hv]
    · have h : Diagonal.num p v = subDeg H v := by simp [Diagonal.num,p,hv,subDeg]
      rw [h]
      by_cases hh : v ∈ H.verts
      · have d : subDeg H v < 2 := lt_of_not_ge fun hd => hv ⟨hh,hd⟩
        simp [b,hv,hh]; omega
      · simp [b,hv,hh,subDeg_eq_zero_of_not_mem H hh]
  rw [Finset.sum_add_distrib,f,f] at q
  omega

lemma core_edges (tr : D.IsTree) :
    (nodes (core D)).card ≤ (Diagonal.edges (core D)).card + 1 := by
  have t : (Diagonal.edges (graph D)).card + 1 = (nodes (graph D)).card := by
    have g : Diagonal.edges (graph D) = D.edgeFinset := by
      ext e
      simp only [Diagonal.edges, Set.Finite.mem_toFinset, SimpleGraph.mem_edgeFinset]
      rfl
    have r : nodes (graph D) = Finset.univ := by ext; simp [graph,toSubgraph]
    rw [g,r,Finset.card_univ,tr.card_edgeFinset]
  have p := pruned_loss (graph D)
  have q := pruned_loss (pruneOnce (graph D))
  unfold core doublePrune
  omega

end
end CoulombR3.Section3.Counting
