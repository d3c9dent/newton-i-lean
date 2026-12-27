import CoulombR3.Section3.LedgerHigh
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open CoreGraph Lag FirstEquality
open SimpleGraph.Walk Reduction.Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E H F : Finset (Sym2 V)}
    {p : G.Walk x y} {q : G.Walk y x} {c : G.Walk x x} {n k : ℕ}
    {τ : Sym2 V → ℝ} {d a b : ℝ}

namespace CoreGraph

lemma cross_walk (p : G.Walk x y) (hx : x ∈ A) (hy : y ∉ A) :
    ∃ i ∈ A, ∃ j ∉ A, G.Adj i j := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons u v w e q ih =>
    by_cases m : v ∈ A
    · exact ih m hy
    exact ⟨u,hx,v,m,e⟩

lemma grounded (c : G.Connected) (m : x ∉ S) : Ground G S := by
  intro A sa ne
  obtain ⟨y,hy⟩ := ne
  exact cross_walk (c y x).some hy (fun t => m (sa t))

lemma GroundOn.card (g : GroundOn E S) : S.card ≤ E.card := by
  induction S using Finset.strongInductionOn generalizing E with
  | _ S ih =>
    by_cases p : S.Nonempty
    · obtain ⟨x,hx,y,hy,m⟩ := g S (fun _ i => i) p
      have h : GroundOn (E.erase s(x,y)) (S.erase x) := by
        intro T sub t
        obtain ⟨i,hi,j,hj,k⟩ := g T (sub.trans (Finset.erase_subset _ _)) t
        have ix := (Finset.mem_erase.mp (sub hi)).1
        have iy : i ≠ y := by rintro rfl;exact hy (Finset.mem_erase.mp (sub hi)).2
        exact ⟨i,hi,j,hj,Finset.mem_erase.mpr ⟨by simp [ix,iy], k⟩⟩
      have l := ih _ (Finset.erase_ssubset hx) h
      rw [← Finset.card_erase_add_one hx, ← Finset.card_erase_add_one m]
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp p]

def outside (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ (i ∈ S ∨ j ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma outside_le : outside G S ≤ G := fun _ _ h => h.1

lemma Ground.out (g : Ground G S) : Ground (outside G S) S := by
  intro T s m
  obtain ⟨i,hi,j,hj,a⟩ := g T s m
  exact ⟨i,hi,j,hj,a, .inl (s hi)⟩

def innerEdges (G : SimpleGraph V) (A : Finset V) :=
  G.edgeFinset \ (outside G Aᶜ).edgeFinset

lemma inner_iff : s(x,y) ∈ innerEdges G A ↔ G.Adj x y ∧ x ∈ A ∧ y ∈ A := by
  simp only [innerEdges, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  change (_ ∧ ¬ (G.Adj x y ∧ (_ ∨ _))) ↔ _
  simp only [Finset.mem_compl]
  tauto

lemma inner_count : (innerEdges G A).card + (outside G Aᶜ).edgeFinset.card =
    G.edgeFinset.card := by
  apply Finset.card_sdiff_add_card_eq_card
  intro e m
  obtain ⟨⟨x,y⟩,rfl⟩ := e.exists_rep
  exact SimpleGraph.mem_edgeFinset.mpr
    (show G.Adj x y from outside_le (show (outside G Aᶜ).Adj x y from
      SimpleGraph.mem_edgeFinset.mp m))

structure Twice (G : SimpleGraph V) : Prop where
  conn : G.Connected
  count : G.edgeFinset.card = Fintype.card V + 1

lemma Twice.inner_bound (h : Twice G) (m : A.Nonempty) :
    (innerEdges G A).card ≤ A.card+1 := by
  obtain ⟨x,hx⟩ := m
  have b := inner_count (G:=G) (A:=A)
  have c := (grounded h.conn (show x ∉ Aᶜ by simpa using hx)).out.on_edges.card
  have d := h.count
  have := Finset.card_add_card_compl A
  omega

lemma Twice.outside_rank (h : Twice G) (m : A.Nonempty)
    (l : (innerEdges G A).card = A.card) : Rooted (outside G Aᶜ) Aᶜ 1 := by
  obtain ⟨x,hx⟩ := m
  refine ⟨(grounded h.conn (show x ∉ Aᶜ by simpa using hx)).out,fun _ _ a => a.2,?_⟩
  have b := inner_count (G:=G) (A:=A)
  have d := h.count
  have := Finset.card_add_card_compl A
  omega

end CoreGraph

end
end CoulombR3.Section3.TwoChords
