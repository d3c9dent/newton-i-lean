import CoulombR3.Section3.CoreRankChoose
open Set Filter Function MeasureTheory
open scoped Classical Topology ENNReal
namespace CoulombR3.Section3.TwoChords.CoreGraph
open Section1 Section2 SimpleGraph
noncomputable section
set_option maxHeartbeats 520000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {i j k n : ℕ} {x y z u v w : V} {S T A F : Finset V} {e f : Sym2 V}
    {E H : Finset (Sym2 V)}

lemma Good.ground_edge (h : Good G S x) (a : G.Adj x y) :
    GroundOn (G.edgeFinset.erase s(x,y)) S := by
  intro A sa ne
  by_cases b : (A.erase x).Nonempty
  · obtain ⟨i,hi,j,hj,m⟩ := h.2.2 _ (Finset.erase_subset_erase x sa) b
    obtain ⟨m,n,p⟩ := deleteIncidenceSet_adj.mp m
    exact ⟨i,(Finset.mem_erase.mp hi).2,j,fun e => hj (Finset.mem_erase.mpr ⟨p,e⟩),
      Finset.mem_erase.mpr ⟨by simp [n,p],edge_iff.mpr m⟩⟩
  · have ax (i) (hi : i ∈ A) : i = x :=
      Classical.byContradiction fun e => b ⟨i,Finset.mem_erase.mpr ⟨e,hi⟩⟩
    obtain ⟨i,hi⟩ := ne
    obtain rfl := ax i hi
    obtain ⟨u,v,n,t⟩ := adj_two h.2.1
    obtain ⟨z,az,m⟩ : ∃ z, G.Adj i z ∧ z ≠ y := by
      rcases (t y).mp a with rfl|rfl
      · exact ⟨v,(t _).mpr (.inr rfl),n.symm⟩
      · exact ⟨u,(t _).mpr (.inl rfl),n⟩
    exact ⟨i,hi,z,fun hz => az.ne (ax z hz).symm,Finset.mem_erase.mpr
      ⟨by simp [ m, az.ne.symm], edge_iff.mpr az⟩⟩

lemma Good.slide (h : Good G S x) (a : G.Adj x y) (hy : y ∈ S)
    (d : G.degree y = 2) : Good G S y :=
  (h.ground_edge a).good (Finset.erase_subset _ _) hy d a.symm
    (by rw [Sym2.eq_swap (a := y) (b := x)]; exact Finset.notMem_erase _ _)

lemma Good.pinned (h : Good G S x) (a : G.Adj x y) (hy : y ∉ S) :
    2 ≤ boundary G S := by
  by_contra! d
  exact Finset.notMem_erase _ _ ((h.ground_edge a).essential (Finset.erase_subset _ _)
    ⟨_,h.1⟩ (by omega) a hy)

/-- A rank-one core with at least two free vertices allows moving the
two-test integration to a neighbour of any admissible choice. -/
lemma Good.next (h : Good G S x) (r : Rooted G S 1) (d : Full G S)
    (ne : (S.erase x).Nonempty) : ∃ y, G.Adj x y ∧ Good G S y := by
  by_contra! bad
  have b := r.budget d
  have bp := r.ground.boundary_pos ⟨x,h.1⟩
  have high (i : V) (a : G.Adj x i) (m : i ∈ S) : i ∈ junctions G S := by
    refine Finset.mem_filter.mpr ⟨m,?_⟩
    by_contra! l
    exact bad _ a (h.slide a m (by have := d i m; omega))
  obtain ⟨u,v,n,t⟩ := adj_two h.2.1
  have au := (t u).mpr (.inl rfl)
  have av := (t v).mpr (.inr rfl)
  have out (i : V) (a : G.Adj x i) : i ∉ S := by
    intro m
    have p := Finset.card_pos.mpr (show (junctions G S).Nonempty from ⟨_,high i a m⟩)
    have allin (j : V) (aj : G.Adj x j) : j ∈ S := by
      by_contra q
      have := h.pinned aj q
      omega
    exact n (Finset.card_le_one.mp (by omega : (junctions G S).card ≤ 1)
      _ (high _ au (allin _ au)) _ (high _ av (allin _ av)))
  obtain ⟨i,hi,j,hj,a⟩ := h.2.2 _ (fun _ m => m) ne
  obtain ⟨a,ix,jx⟩ := deleteIncidenceSet_adj.mp a
  have js : j ∉ S := fun q => hj (Finset.mem_erase.mpr ⟨jx,q⟩)
  have sub : ({s(x,u), s(x,v), s(i,j)} : Finset (Sym2 V)) ⊆ border G S :=
    Finset.insert_subset (mem_border au (out _ au)) (Finset.insert_subset
      (mem_border av (out _ av)) (Finset.singleton_subset_iff.mpr (mem_border a js)))
  have m := (Finset.card_le_card sub).trans card_border
  have nuv : s(x,u) ≠ s(x,v) := by simp [n,au.ne.symm]
  have nv : ∀ z, s(x,z) ≠ s(i,j) := fun z => by simp [ix.symm,jx.symm]
  rw [Finset.card_insert_of_notMem (by simp [nuv,nv]), Finset.card_pair (nv _)] at m
  omega

end
end CoulombR3.Section3.TwoChords.CoreGraph
