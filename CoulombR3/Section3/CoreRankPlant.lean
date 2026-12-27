import CoulombR3.Section3.CoreRankBorder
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

/-- A spanning subgraph with one edge per free vertex at most. -/
structure Plant (G : SimpleGraph V) (S : Finset V) (E : Finset (Sym2 V)) : Prop where
  sub : E ⊆ G.edgeFinset
  onSet : GroundOn E S
  card : E.card ≤ S.card

lemma Ground.plant (g : Ground G S) : ∃ E, Plant G S E := by
  obtain ⟨E,s,b,h⟩ := groundOn_exists g
  exact ⟨_,s,b,h⟩

lemma Ground.less (g : Ground G S) (s : A ⊆ S) : Ground G A :=
  fun _ h => g _ (h.trans s)

lemma Plant.grow (p : Plant G (S.erase x) E)
    (hx : x ∈ S) (hy : y ∉ S) (a : G.Adj x y) : Plant G S (insert s(x,y) E) := by
  refine ⟨Finset.insert_subset (edge_iff.mpr a) p.sub, ?_, ?_⟩
  · intro A s ne
    by_cases m : x ∈ A
    · exact ⟨x,m,y,fun t => hy (s t),Finset.mem_insert_self _ _⟩
    obtain ⟨i,hi,j,hj,b⟩ := p.onSet A (Finset.subset_erase.mpr ⟨s,m⟩) ne
    exact ⟨i,hi,j,hj,Finset.mem_insert_of_mem b⟩
  · have c := p.card
    rw [Finset.card_erase_of_mem hx] at c
    have := Finset.card_insert_le s(x,y) E
    have := Finset.card_pos.mpr (show S.Nonempty from ⟨_,hx⟩)
    omega

lemma Ground.stem (g : Ground G S) (jc : (junctions G S).card ≤ 2) (jx : x ∈ junctions G S) (hx : x ∈ S) (hy : y ∉ S) (a : G.Adj x y) :
    ∃ E, Plant G S E ∧ s(x,y) ∈ E ∧
      ∀ z ∈ junctions G S, G.Adj x z → s(x,z) ∈ E := by
  by_cases h : ∃ z ∈ junctions G S, G.Adj x z
  · obtain ⟨z,hz,az⟩ := h
    have m := Finset.mem_erase.mpr ⟨az.ne.symm,(Finset.mem_filter.mp hz).1⟩
    obtain ⟨E,p⟩ := (g.less ((Finset.erase_subset z (S.erase x)).trans
      (Finset.erase_subset _ _))).plant
    have q := (p.grow m (Finset.notMem_erase _ _) az.symm).grow hx hy a
    -- Only one such neighbour can be required when there are two junctions.
    exact ⟨_,q,by simp,fun w hw aw => by
      have eq := pair_unique jc hw jx aw.ne.symm hz jx az.ne.symm
      rw [Sym2.eq_swap (a := x) (b := w), eq]
      simp⟩
  · obtain ⟨E,p⟩ := (g.less (Finset.erase_subset x S)).plant
    exact ⟨_,p.grow hx hy a,by simp,fun w hw aw => (h ⟨_,hw,aw⟩).elim⟩

/-- First plant a connected cluster, even if it has no prescribed neighbour.
The cluster is inserted when the first of its vertices is reached. -/
lemma Ground.cluster (g : Ground G S) (sub : H ⊆ G.edgeFinset)
    (c : H.card < A.card)
    (conn : ∀ T : Finset V, (∃ i ∈ A, i ∈ T) →
      A ⊆ T ∨ ∃ i ∈ T, ∃ j ∉ T, s(i,j) ∈ H) (s : A ⊆ S) :
    ∃ E, Plant G S E ∧ H ⊆ E := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨x,hx,y,hy,a⟩ := g S (fun _ h => h)
      ((Finset.card_pos.mp ((Nat.zero_le _).trans_lt c)).mono s)
    by_cases m : x ∈ A
    · obtain ⟨E,p⟩ := (g.less (Finset.sdiff_subset (t := A))).plant
      refine ⟨insert s(x,y) (H ∪ E), ⟨Finset.insert_subset (edge_iff.mpr a)
        (Finset.union_subset sub p.sub),?_,?_⟩, fun i hi =>
        Finset.mem_insert_of_mem (Finset.mem_union_left _ hi)⟩
      · intro T ht ne
        by_cases t : ∃ i ∈ A, i ∈ T
        · rcases conn T t with q|⟨i,hi,j,hj,b⟩
          · exact ⟨x,q m,y,fun z => hy (ht z),Finset.mem_insert_self _ _⟩
          · exact ⟨i,hi,j,hj,Finset.mem_insert_of_mem (Finset.mem_union_left _ b)⟩
        · obtain ⟨i,hi,j,hj,b⟩ := p.onSet T
            (fun i hi => Finset.mem_sdiff.mpr ⟨ht hi,fun b => t ⟨i,b,hi⟩⟩) ne
          exact ⟨i,hi,j,hj,Finset.mem_insert_of_mem (Finset.mem_union_right _ b)⟩
      · have := p.card
        have := Finset.card_sdiff_add_card_eq_card s
        have := Finset.card_insert_le s(x,y) (H ∪ E)
        have := Finset.card_union_le H E
        omega
    · obtain ⟨E,p,u⟩ := ih (S.erase x) (Finset.erase_ssubset hx)
        (g.less (Finset.erase_subset _ _)) (Finset.subset_erase.mpr ⟨s,m⟩)
      exact ⟨_,p.grow hx hy a,fun _ h => Finset.mem_insert_of_mem (u h)⟩

end
end CoulombR3.Section3.TwoChords.CoreGraph
