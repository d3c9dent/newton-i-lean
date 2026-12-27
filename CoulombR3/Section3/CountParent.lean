import CoulombR3.Section3.CountProbability
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Counting
open Section1 Section2 SimpleGraph
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {m h n : ℕ} {z U : ℝ}


/-! A rooted labelled tree is determined by its parent function. -/
def parent (tr : D.IsTree) (r v : V) :=
  if h : 0 < D.dist r v then treeParent D tr r v h else r

@[simp] lemma parent_root (tr : D.IsTree) (r : V) : parent tr r r = r := by simp [parent]

lemma parent_spec (tr : D.IsTree) {r v : V} (ne : v ≠ r) :
    D.Adj v (parent tr r v) ∧ D.dist r (parent tr r v) + 1 = D.dist r v := by
  have p : 0 < D.dist r v := Nat.pos_of_ne_zero (tr.connected.dist_eq_zero_iff.not.mpr ne.symm)
  simp only [parent,p,↓reduceDIte]
  exact treeParent_spec D tr r v p

lemma parent_of_near (tr : D.IsTree) {r v w : V} (adj : D.Adj v w)
    (d : D.dist r w + 1 = D.dist r v) : parent tr r v = w := by
  have p : 0 < D.dist r v := by omega
  simp only [parent,p,↓reduceDIte]
  exact (exists_unique_treeParent D tr r v p).unique (treeParent_spec D tr r v p) ⟨adj,d⟩

lemma from_parent (tr : D.IsTree) (r v w : V) :
    D.Adj v w ↔ v ≠ w ∧ (parent tr r v = w ∨ parent tr r w = v) := by
  constructor
  · intro a
    refine ⟨a.ne,?_⟩
    rcases tr.dist_eq_dist_add_one_of_adj r a with e|e
    · exact Or.inl (parent_of_near tr a e.symm)
    · exact Or.inr (parent_of_near tr a.symm e.symm)
  · rintro ⟨n,e|e⟩
    · have d : v ≠ r := by rintro rfl; simp [n] at e
      exact e ▸ (parent_spec tr d).1
    · have d : w ≠ r := by rintro rfl; simp [n.symm] at e
      exact e ▸ (parent_spec tr d).1.symm

lemma same_parent (tr : D.IsTree) (gr : G.IsTree) (r s : V)
    (eq : parent tr r = parent gr s) : D = G := by
  ext v w
  rw [from_parent tr r,from_parent gr s,eq]

lemma two_neighbors {H : G.Subgraph} {v u w : V}
    (a : H.Adj v u) (b : H.Adj v w) (ne : u ≠ w) :
    v ∈ (pruneOnce H).verts := by
  refine ⟨H.edge_vert a,?_⟩
  rw [←Finset.card_pair ne]
  refine Finset.card_le_card ?_
  intro x hx
  change x ∈ subNhd H v
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩
  · rw [Finset.mem_singleton.mp hx]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩

lemma parent_pair (tr : D.IsTree) {v r : V} (hn : parent tr r v ≠ r) :
    D.Adj (parent tr r v) v ∧ D.Adj (parent tr r v) (parent tr r (parent tr r v)) ∧
    v ≠ parent tr r (parent tr r v) := by
  have ne : v ≠ r := by rintro rfl; simp at hn
  obtain ⟨a,d⟩ := parent_spec tr ne
  obtain ⟨b,e⟩ := parent_spec tr hn
  refine ⟨a.symm,b,fun h => ?_⟩
  have f := congrArg (D.dist r) h
  omega

end
end CoulombR3.Section3.Counting
