import CoulombR3.Section3.CoreRankBase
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

def GroundOn (E : Finset (Sym2 V)) (S : Finset V) : Prop :=
  ∀ A : Finset V, A ⊆ S → A.Nonempty → ∃ i ∈ A, ∃ j ∉ A, s(i,j) ∈ E

lemma edge_iff : s(x,y) ∈ G.edgeFinset ↔ G.Adj x y :=
  mem_edgeFinset.trans (G.mem_edgeSet)

lemma Ground.on_edges (g : Ground G S) : GroundOn G.edgeFinset S := by
  simpa only [Ground, GroundOn, edge_iff] using g

/-- Deleting a vertex that is a leaf already in a grounding subgraph. -/
lemma GroundOn.peel (g : GroundOn E S) (sub : E ⊆ G.edgeFinset)
    (hx : x ∈ S) (h : ∀ i j, s(x,i) ∈ E → s(x,j) ∈ E → i = j) :
    Ground (G.deleteIncidenceSet x) (S.erase x) := by
  intro A sa ne
  have xn : x ∉ A := fun p => (Finset.mem_erase.mp (sa p)).1 rfl
  have ss : A ⊆ S := sa.trans (Finset.erase_subset _ _)
  have out (i : V) (hi : i ∈ A) (j : V) (hj : j ∉ A) (jn : j ≠ x)
      (a : s(i,j) ∈ E) : ∃ i ∈ A, ∃ j ∉ A, (G.deleteIncidenceSet x).Adj i j :=
    ⟨i,hi,j,hj,deleteIncidenceSet_adj.mpr
      ⟨edge_iff.mp (sub a), (Finset.mem_erase.mp (sa hi)).1, jn⟩⟩
  obtain ⟨i, hi, j, hj, a⟩ := g A ss ne
  by_cases je : j = x
  · subst j
    obtain ⟨u, hu, v, hv, b⟩ := g (insert x A) (Finset.insert_subset hx ss)
      (Finset.insert_nonempty _ _)
    simp only [Finset.mem_insert, not_or] at hu hv
    rcases hu with rfl|hu
    · rw [Sym2.eq_swap] at a
      exact (hv.2 (h _ _ b a ▸ hi)).elim
    · exact out _ hu _ hv.2 hv.1 b
  · exact out _ hi _ hj je a

lemma Rooted.erase (r : Rooted G S k) (hx : x ∈ S)
    (g : Ground (G.deleteIncidenceSet x) (S.erase x))
    (hxk : G.degree x + n = k + 1) :
    Rooted (G.deleteIncidenceSet x) (S.erase x) n := by
  refine ⟨g, ?_, ?_⟩
  · intro i j a
    obtain ⟨a, hi, hj⟩ := deleteIncidenceSet_adj.mp a
    exact (r.touch a).imp (fun h => Finset.mem_erase.mpr ⟨hi,h⟩)
      (fun h => Finset.mem_erase.mpr ⟨hj,h⟩)
  · have e : (G.deleteIncidenceSet x).edgeFinset.card =
        G.edgeFinset.card - G.degree x := by
      convert G.card_edgeFinset_deleteIncidenceSet x using 1
      congr!
    suffices h : (G.deleteIncidenceSet x).edgeFinset.card = (S.erase x).card + n by
      convert h using 1
      congr!
    rw [e, r.count, Finset.card_erase_of_mem hx]
    have := Finset.card_pos.mpr (show S.Nonempty from ⟨_,hx⟩)
    omega

lemma Rooted.peel (r : Rooted G S k) (hx : x ∈ S) (d : G.degree x = 1) :
    Rooted (G.deleteIncidenceSet x) (S.erase x) k :=
  r.erase hx (r.ground.on_edges.peel (fun _ h => h) hx
    (fun _ _ a b => unique_adj d.le (edge_iff.mp a) (edge_iff.mp b))) (by omega)

lemma Good.erase (h : Good G S x) (r : Rooted G S (n+1)) :
    Rooted (G.deleteIncidenceSet x) (S.erase x) n :=
  r.erase h.1 h.2.2 (by rw [h.2.1]; omega)

lemma GroundOn.good (g : GroundOn E S) (sub : E ⊆ G.edgeFinset)
    (hx : x ∈ S) (d : G.degree x = 2) (a : G.Adj x y) (m : s(x,y) ∉ E) :
    Good G S x := by
  refine ⟨hx,d,g.peel sub hx ?_⟩
  intro i j hi hj
  have ni : i ≠ y := by rintro rfl; exact m hi
  have nj : j ≠ y := by rintro rfl; exact m hj
  obtain ⟨u,v,_,e⟩ := adj_two d
  have ai := (e i).mp (edge_iff.mp (sub hi))
  have aj := (e j).mp (edge_iff.mp (sub hj))
  have ay := (e y).mp a
  grind

lemma groundOn_exists (g : Ground G S) :
    ∃ E ⊆ G.edgeFinset, GroundOn E S ∧ E.card ≤ S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨x,hx,y,hy,a⟩ := g S (fun _ h => h) hs
      obtain ⟨E,he,h,c⟩ := ih (S.erase x) (Finset.erase_ssubset hx)
        (fun _ s => g _ (s.trans (Finset.erase_subset _ _)))
      refine ⟨insert s(x,y) E, Finset.insert_subset (edge_iff.mpr a) he, ?_, ?_⟩
      · intro A s ne
        by_cases m : x ∈ A
        · exact ⟨x,m,y,fun p => hy (s p),Finset.mem_insert_self _ _⟩
        obtain ⟨i,hi,j,hj,b⟩ := h A (Finset.subset_erase.mpr ⟨s,m⟩) ne
        exact ⟨i,hi,j,hj,Finset.mem_insert_of_mem b⟩
      · rw [Finset.card_erase_of_mem hx] at c
        have := Finset.card_insert_le s(x,y) E
        have := Finset.card_pos.mpr hs
        omega
    · exact ⟨∅,Finset.empty_subset _, fun _ s ne => (hs (ne.mono s)).elim, by simp⟩

end
end CoulombR3.Section3.TwoChords.CoreGraph
