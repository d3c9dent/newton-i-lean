import CoulombR3.Section3.CoreRankPeel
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

def border (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  Sᶜ.biUnion fun x => G.incidenceFinset x

lemma mem_border (a : G.Adj x y) (hy : y ∉ S) : s(x,y) ∈ border G S := by
  rw [Sym2.eq_swap]
  exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_compl.mpr hy,
    mem_incidenceFinset.mpr ((G.mem_incidenceSet _ _).mpr a.symm)⟩

lemma card_border : (border G S).card ≤ boundary G S :=
  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => (G.card_incidenceFinset_eq_degree i).le)

lemma GroundOn.cross (g : GroundOn E S) (s : E ⊆ G.edgeFinset)
    (p : S.Nonempty) : ∃ e ∈ border G S, e ∈ E := by
  obtain ⟨x,_,y,hy,a⟩ := g S (fun _ h => h) p
  exact ⟨_,mem_border (edge_iff.mp (s a)) hy,a⟩

lemma GroundOn.essential (g : GroundOn E S) (s : E ⊆ G.edgeFinset)
    (p : S.Nonempty) (d : boundary G S ≤ 1) (a : G.Adj x y) (hy : y ∉ S) :
    s(x,y) ∈ E := by
  obtain ⟨e,m,h⟩ := g.cross s p
  rwa [Finset.card_le_one.mp (card_border.trans d) _ (mem_border a hy) _ m]

lemma GroundOn.junction (g : GroundOn E S) (s : E ⊆ G.edgeFinset)
    (d : Full G S) (ng : ¬ ∃ i, Good G S i)
    (hx : x ∈ S) (a : G.Adj x y) (e : s(x,y) ∉ E) :
    x ∈ junctions G S := by
  refine Finset.mem_filter.mpr ⟨hx,?_⟩
  by_contra! p
  exact ng ⟨_,g.good s hx (by have := d x hx; omega) a e⟩

lemma Rooted.surplus (r : Rooted G S k) (s : E ⊆ G.edgeFinset)
    (c : E.card ≤ S.card) : k ≤ (G.edgeFinset \ E).card := by
  rw [Finset.card_sdiff_of_subset s, r.count]
  omega

lemma Rooted.extra (r : Rooted G S k) (h : e ∈ G.edgeFinset \ E) :
    ∃ x y, x ∈ S ∧ G.Adj x y ∧ s(x,y) ∉ E ∧ e = s(x,y) := by
  obtain ⟨⟨x,y⟩, rfl⟩ := e.exists_rep
  obtain ⟨a,n⟩ := Finset.mem_sdiff.mp h
  have b := edge_iff.mp a
  rcases r.touch b with hx|hy
  · exact ⟨x,y,hx,b,n,rfl⟩
  · exact ⟨y,x,hy,b.symm,by rwa [Sym2.eq_swap],Sym2.eq_swap⟩

lemma Rooted.one_good (r : Rooted G S 1) (d : Full G S) : ∃ x, Good G S x := by
  by_contra ng
  obtain ⟨E,s,g,c⟩ := groundOn_exists r.ground
  obtain ⟨e,he⟩ := Finset.card_pos.mp (r.surplus s c)
  obtain ⟨x,y,hx,a,n,_⟩ := r.extra he
  have xj := g.junction s d ng hx a n
  have b := r.budget d
  have j := Finset.card_pos.mpr (show (junctions G S).Nonempty from ⟨_,xj⟩)
  have p := r.ground.boundary_pos (r.nonempty (by decide))
  by_cases hy : y ∈ S
  · have yj := g.junction s d ng hy a.symm (by rwa [Sym2.eq_swap])
    exact a.ne (Finset.card_le_one.mp (by omega : (junctions G S).card ≤ 1) _ xj _ yj)
  · exact n (g.essential s ⟨_,hx⟩ (by omega) a hy)

lemma pair_limit (c : S.card ≤ 2) (hx : x ∈ S) (hy : y ∈ S) (n : x ≠ y)
    (hu : u ∈ S) : u = x ∨ u = y := by
  have e := Finset.eq_of_subset_of_card_le (show ({x,y} : Finset V) ⊆ S by
    simp [Finset.insert_subset_iff, hx, hy]) (by rwa [Finset.card_pair n])
  simpa [← e] using hu

lemma pair_unique (c : S.card ≤ 2) (hx : x ∈ S) (hy : y ∈ S) (n : x ≠ y)
    (hu : u ∈ S) (hv : v ∈ S) (m : u ≠ v) : s(x,y) = s(u,v) := by
  have := pair_limit c hx hy n hu
  have := pair_limit c hx hy n hv
  rw [Sym2.eq_iff]
  grind

end
end CoulombR3.Section3.TwoChords.CoreGraph
