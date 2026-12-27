import NewtonI.Net.Adaptive

/-! Newton-I, §3.1. Adapted from CoulombR3.Section1.{Defs,Weights,Net}.
The code scale N is the square of the particle number Z. Interactions are
attractive and the graph can be an arbitrary retained subset. -/
open scoped BigOperators Classical
open MeasureTheory Set
open CoulombR3.Section1 hiding
  GroupSystem TestGroup intervalB intervalB_le
  goodDyadicInterval dyadInterval_subset_J goodDyadicLeaves adaptiveTree
  adaptiveLeaves goodSubLeaves adaptiveLeaves_ne_nil goodSubLeaves_root
  adaptiveLeaves_toFinset_eq_goodSubLeaves adaptiveTree_depths adaptiveFirstLeaf adaptiveLastLeaf
  adaptiveFirstLeaf_left adaptiveLastLeaf_right adaptiveLeaves_last?_eq adaptiveLeaves_head?_eq
  adaptiveLeaves_chain adaptiveLeaves_eq_leafPositions adaptiveTree_leaves_eq_adaptiveLeaves_length adaptiveLeaves_mem_good
  adaptiveLeaves_mem_dyadicNodes adaptiveLeaves_eq_leafPositions_of_tree leafAt_mem_adaptiveLeaves leafAt_good
  leafAt_mem_dyadicNodes leafAt_adjacent leafAt_interval_subset_J tree_depths_eq_leafPositions_map
  leafAt_fst_eq_depths_getD leafScale_sq_mul_intervalB_le stateTokenAt treeToken
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 1600000

noncomputable def adaptiveFirstLeaf {k : ℕ} (TG : TestGroup k) (δ : ℝ) (d m j : ℕ) :
    ℕ × ℕ :=
  (adaptiveLeaves TG δ d m j).headD (0, 0)

noncomputable def adaptiveLastLeaf {k : ℕ} (TG : TestGroup k) (δ : ℝ) (d m j : ℕ) :
    ℕ × ℕ :=
  (adaptiveLeaves TG δ d m j).getLastD (0, 0)

lemma adaptiveFirstLeaf_left {k : ℕ} (TG : TestGroup k) (δ : ℝ) :
    ∀ d m j, dyadicLeft TG.t₁ (adaptiveFirstLeaf TG δ d m j).1
      (adaptiveFirstLeaf TG δ d m j).2 = dyadicLeft TG.t₁ m j := by
  intro d
  induction d with
  | zero =>
      intro m j
      simp [adaptiveFirstLeaf, adaptiveLeaves]
  | succ d ih =>
      intro m j
      by_cases hgood : goodDyadicInterval TG δ m j
      · simp [adaptiveFirstLeaf, adaptiveLeaves, hgood]
      · simp only [adaptiveFirstLeaf]
        rw [adaptiveLeaves, ite_eq_right hgood]
        rw [list_headD_append_of_ne_nil _ _ (adaptiveLeaves_ne_nil TG δ d (m + 1) (2 * j)) (0, 0)]
        have hfirst := ih (m + 1) (2 * j)
        simp only [adaptiveFirstLeaf] at hfirst
        rw [hfirst, dyadicLeft_left_child]

lemma adaptiveLastLeaf_right {k : ℕ} (TG : TestGroup k) (δ : ℝ) :
    ∀ d m j, dyadicRight TG.t₁ (adaptiveLastLeaf TG δ d m j).1
      (adaptiveLastLeaf TG δ d m j).2 = dyadicRight TG.t₁ m j := by
  intro d
  induction d with
  | zero =>
      intro m j
      simp [adaptiveLastLeaf, adaptiveLeaves]
  | succ d ih =>
      intro m j
      by_cases hgood : goodDyadicInterval TG δ m j
      · simp [adaptiveLastLeaf, adaptiveLeaves, hgood]
      · simp only [adaptiveLastLeaf]
        rw [adaptiveLeaves, ite_eq_right hgood]
        rw [list_getLastD_append_of_ne_nil _ _
          (adaptiveLeaves_ne_nil TG δ d (m + 1) (2 * j + 1)) (0, 0)]
        have hlast := ih (m + 1) (2 * j + 1)
        simp only [adaptiveLastLeaf] at hlast
        rw [hlast, dyadicRight_right_child]

lemma adaptiveLeaves_last?_eq {k : ℕ} (TG : TestGroup k) (δ : ℝ) (d m j : ℕ) :
    (adaptiveLeaves TG δ d m j).getLast? = some (adaptiveLastLeaf TG δ d m j) := by
  have h := adaptiveLeaves_ne_nil TG δ d m j
  simp [adaptiveLastLeaf, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]

lemma adaptiveLeaves_head?_eq {k : ℕ} (TG : TestGroup k) (δ : ℝ) (d m j : ℕ) :
    (adaptiveLeaves TG δ d m j).head? = some (adaptiveFirstLeaf TG δ d m j) := by
  have h := adaptiveLeaves_ne_nil TG δ d m j
  simp [adaptiveFirstLeaf, List.head?_eq_some_head h]

lemma adaptiveLeaves_chain {k : ℕ} (TG : TestGroup k) (δ : ℝ) :
    ∀ d m j, List.IsChain
      (fun p q : ℕ × ℕ =>
        dyadicRight TG.t₁ p.1 p.2 = dyadicLeft TG.t₁ q.1 q.2)
      (adaptiveLeaves TG δ d m j) := by
  intro d
  induction d with
  | zero =>
      intro m j
      simp [adaptiveLeaves]
  | succ d ih =>
      intro m j
      by_cases hgood : goodDyadicInterval TG δ m j
      · simp [adaptiveLeaves, hgood]
      · rw [adaptiveLeaves, ite_eq_right hgood]
        apply List.IsChain.append
        · exact ih (m + 1) (2 * j)
        · exact ih (m + 1) (2 * j + 1)
        · intro x hx y hy
          rw [adaptiveLeaves_last?_eq] at hx
          rw [adaptiveLeaves_head?_eq] at hy
          simp at hx hy
          subst hx
          subst hy
          rw [adaptiveLastLeaf_right, adaptiveFirstLeaf_left]
          unfold dyadicRight dyadicLeft
          push_cast
          ring

lemma adaptiveLeaves_eq_leafPositions {k : ℕ} (TG : TestGroup k) (δ : ℝ) :
    ∀ d m j, adaptiveLeaves TG δ d m j =
      DyadicTree.leafPositions (adaptiveTree TG δ d m j) m j := by
  intro d
  induction d with
  | zero =>
      intro m j
      simp [adaptiveLeaves, adaptiveTree, DyadicTree.leafPositions]
  | succ d ih =>
      intro m j
      by_cases hgood : goodDyadicInterval TG δ m j
      · simp [adaptiveLeaves, adaptiveTree, hgood, DyadicTree.leafPositions]
      · simp [adaptiveLeaves, adaptiveTree, hgood, DyadicTree.leafPositions, ih]

lemma adaptiveTree_leaves_eq_adaptiveLeaves_length {k : ℕ} (TG : TestGroup k) (δ : ℝ)
    (D : ℕ) :
    (adaptiveTree TG δ D 0 0).leaves = (adaptiveLeaves TG δ D 0 0).length := by
  have h := congrArg List.length (adaptiveTree_depths (TG := TG) (δ := δ) D 0 0)
  simpa [DyadicTree.length_depths, List.length_map] using h

lemma adaptiveLeaves_mem_good {k : ℕ} (TG : TestGroup k) {δ : ℝ} (hs : 0 < TG.t₁)
    {D : ℕ} (hDgood : ∀ j < 2 ^ D, goodDyadicInterval TG δ D j)
    {p : ℕ × ℕ} (hp : p ∈ adaptiveLeaves TG δ D 0 0) :
    goodDyadicInterval TG δ p.1 p.2 := by
  have hset := adaptiveLeaves_toFinset_eq_goodSubLeaves (TG := TG) (δ := δ) hs
    (D := D) hDgood D 0 0 (by omega) (by norm_num) (Or.inl rfl)
  have hp' : p ∈ (adaptiveLeaves TG δ D 0 0).toFinset := List.mem_toFinset.mpr hp
  rw [hset, goodSubLeaves_root TG hs D] at hp'
  rw [goodDyadicLeaves, Finset.mem_filter] at hp'
  exact hp'.2.1

lemma adaptiveLeaves_mem_dyadicNodes {k : ℕ} (TG : TestGroup k) {δ : ℝ} (hs : 0 < TG.t₁)
    {D : ℕ} (hDgood : ∀ j < 2 ^ D, goodDyadicInterval TG δ D j)
    {p : ℕ × ℕ} (hp : p ∈ adaptiveLeaves TG δ D 0 0) :
    p ∈ dyadicNodes D := by
  have hset := adaptiveLeaves_toFinset_eq_goodSubLeaves (TG := TG) (δ := δ) hs
    (D := D) hDgood D 0 0 (by omega) (by norm_num) (Or.inl rfl)
  have hp' : p ∈ (adaptiveLeaves TG δ D 0 0).toFinset := List.mem_toFinset.mpr hp
  rw [hset, goodSubLeaves_root TG hs D] at hp'
  rw [goodDyadicLeaves, Finset.mem_filter] at hp'
  exact hp'.1

lemma adaptiveLeaves_eq_leafPositions_of_tree {k : ℕ} (TG : TestGroup k) (δ : ℝ)
    {D : ℕ} {T : DyadicTree} (hTree : adaptiveTree TG δ D 0 0 = T) :
    adaptiveLeaves TG δ D 0 0 = DyadicTree.leafPositions T 0 0 := by
  rw [adaptiveLeaves_eq_leafPositions TG δ D 0 0, hTree]

lemma leafAt_mem_adaptiveLeaves {k : ℕ} (TG : TestGroup k) (δ : ℝ)
    {D : ℕ} {T : DyadicTree} (hTree : adaptiveTree TG δ D 0 0 = T)
    (i : Fin T.leaves) :
    DyadicTree.leafAt T i ∈ adaptiveLeaves TG δ D 0 0 := by
  rw [adaptiveLeaves_eq_leafPositions_of_tree TG δ hTree]
  simp [DyadicTree.leafAt]

lemma leafAt_good {k : ℕ} (TG : TestGroup k) {δ : ℝ} (hs : 0 < TG.t₁)
    {D : ℕ} {T : DyadicTree} (hTree : adaptiveTree TG δ D 0 0 = T)
    (hDgood : ∀ j < 2 ^ D, goodDyadicInterval TG δ D j) (i : Fin T.leaves) :
    goodDyadicInterval TG δ (DyadicTree.leafAt T i).1 (DyadicTree.leafAt T i).2 :=
  adaptiveLeaves_mem_good TG hs hDgood (leafAt_mem_adaptiveLeaves TG δ hTree i)

lemma leafAt_mem_dyadicNodes {k : ℕ} (TG : TestGroup k) {δ : ℝ} (hs : 0 < TG.t₁)
    {D : ℕ} {T : DyadicTree} (hTree : adaptiveTree TG δ D 0 0 = T)
    (hDgood : ∀ j < 2 ^ D, goodDyadicInterval TG δ D j) (i : Fin T.leaves) :
    DyadicTree.leafAt T i ∈ dyadicNodes D :=
  adaptiveLeaves_mem_dyadicNodes TG hs hDgood (leafAt_mem_adaptiveLeaves TG δ hTree i)

lemma leafAt_adjacent {k : ℕ} (TG : TestGroup k) (δ : ℝ) {D : ℕ} {T : DyadicTree}
    (hTree : adaptiveTree TG δ D 0 0 = T) {j : ℕ} (hj : j + 1 < T.leaves) :
    dyadicRight TG.t₁ (DyadicTree.leafAt T ⟨j, by omega⟩).1
        (DyadicTree.leafAt T ⟨j, by omega⟩).2 =
      dyadicLeft TG.t₁ (DyadicTree.leafAt T ⟨j + 1, hj⟩).1
        (DyadicTree.leafAt T ⟨j + 1, hj⟩).2 := by
  have hchain : List.IsChain
      (fun p q : ℕ × ℕ => dyadicRight TG.t₁ p.1 p.2 = dyadicLeft TG.t₁ q.1 q.2)
      (DyadicTree.leafPositions T 0 0) := by
    rw [← adaptiveLeaves_eq_leafPositions_of_tree TG δ hTree]
    exact adaptiveLeaves_chain TG δ D 0 0
  have hlen : j + 1 < (DyadicTree.leafPositions T 0 0).length := by
    rw [DyadicTree.leafPositions_length]
    exact hj
  have h := hchain.getElem j hlen
  simpa [DyadicTree.leafAt] using h

lemma leafAt_interval_subset_J {k : ℕ} (TG : TestGroup k) {δ : ℝ} (hs : 0 < TG.t₁)
    {D : ℕ} {T : DyadicTree} (hTree : adaptiveTree TG δ D 0 0 = T)
    (hDgood : ∀ j < 2 ^ D, goodDyadicInterval TG δ D j) (i : Fin T.leaves) :
    dyadInterval TG.t₁ (DyadicTree.leafAt T i).1 (DyadicTree.leafAt T i).2 ⊆ TG.J := by
  have hnode := leafAt_mem_dyadicNodes TG hs hTree hDgood i
  exact dyadInterval_subset_J TG hs (mem_dyadicNodes.mp hnode).2

lemma tree_depths_eq_leafPositions_map {k : ℕ} (TG : TestGroup k) (δ : ℝ)
    {D : ℕ} {T : DyadicTree} (hTree : adaptiveTree TG δ D 0 0 = T) :
    T.depths = (DyadicTree.leafPositions T 0 0).map Prod.fst := by
  rw [← hTree]
  have h := adaptiveTree_depths TG δ D 0 0
  rw [adaptiveLeaves_eq_leafPositions TG δ D 0 0] at h
  exact h

lemma leafAt_fst_eq_depths_getD {k : ℕ} (TG : TestGroup k) (δ : ℝ)
    {D : ℕ} {T : DyadicTree} (hTree : adaptiveTree TG δ D 0 0 = T)
    (i : Fin T.leaves) :
    (DyadicTree.leafAt T i).1 = T.depths.getD i.1 0 := by
  have hdep := tree_depths_eq_leafPositions_map TG δ hTree
  have hlt : i.1 < T.depths.length := by
    rw [DyadicTree.length_depths]
    exact i.2
  rw [hdep]
  have hlt' : i.1 < ((DyadicTree.leafPositions T 0 0).map Prod.fst).length := by
    simp [List.length_map, DyadicTree.leafPositions_length]
  rw [List.getD_eq_getElem _ _ hlt']
  rw [List.getElem_map]
  rfl

lemma leafScale_sq_mul_intervalB_le {k : ℕ} (TG : TestGroup k) {δ CB : ℝ}
    (_hCB : 0 ≤ CB) (_hs : 0 < TG.t₁) (p : ℕ × ℕ)
    (hBbound : intervalB TG.toGroupSystem (dyadicLeft TG.t₁ p.1 p.2)
        (dyadicRight TG.t₁ p.1 p.2) ≤ CB * TG.N ^ 2)
    (hgood : goodDyadicInterval TG δ p.1 p.2) :
    (leafScale TG.t₁ TG.N p) ^ 2 *
        intervalB TG.toGroupSystem (dyadicLeft TG.t₁ p.1 p.2)
          (dyadicRight TG.t₁ p.1 p.2) ≤ max 1 CB := by
  let L := dyadicRight TG.t₁ p.1 p.2 - dyadicLeft TG.t₁ p.1 p.2
  let B := intervalB TG.toGroupSystem (dyadicLeft TG.t₁ p.1 p.2)
    (dyadicRight TG.t₁ p.1 p.2)
  have hLδ : L ≤ δ := hgood.1
  have hLB : L ^ 2 * B ≤ 1 := hgood.2
  by_cases h : TG.N⁻¹ ≤ L
  · have ha : leafScale TG.t₁ TG.N p = L := max_eq_left h
    rw [ha]
    calc L ^ 2 * B ≤ 1 := hLB
      _ ≤ max 1 CB := le_max_left _ _
  · have hle : L ≤ TG.N⁻¹ := le_of_not_ge h
    have ha : leafScale TG.t₁ TG.N p = TG.N⁻¹ := max_eq_right hle
    rw [ha]
    have hNne : TG.N ≠ 0 := ne_of_gt TG.hN
    have hmul := mul_le_mul_of_nonneg_left hBbound (sq_nonneg (TG.N⁻¹))
    have hsimp : (TG.N⁻¹) ^ 2 * (CB * TG.N ^ 2) = CB := by
      field_simp [hNne]
    rw [hsimp] at hmul
    exact hmul.trans (le_max_right _ _)

noncomputable def stateTokenAt {k : ℕ} (TG : TestGroup k) (s N b : ℝ)
    (p : ℕ × ℕ) : StateToken k :=
  let α := dyadicLeft s p.1 p.2
  let a := leafScale s N p
  (posGrid (a * b / 4) (fun i => TG.x i α),
    velGrid (b / 4) (fun i => TG.u i α))

noncomputable def treeToken {k : ℕ} (T : DyadicTree) (s N b : ℝ)
    (TG : TestGroup k) : Fin T.leaves → StateToken k :=
  fun i => stateTokenAt TG s N b (DyadicTree.leafAt T i)

end
end NewtonI.Net
