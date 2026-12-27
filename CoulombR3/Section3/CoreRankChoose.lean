import CoulombR3.Section3.CoreRankTriangle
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

lemma Plant.spare (p : Plant G S E) (r : Rooted G S 2) :
    ∃ e ∈ G.edgeFinset \ E, ∃ f ∈ G.edgeFinset \ E, e ≠ f :=
  Finset.one_lt_card.mp (r.surplus p.sub p.card)

lemma Rooted.internal_case (r : Rooted G S 2) (c : A.card ≤ 3) (sa : A ⊆ S)
    (h : ∀ E, Plant G S E → G.edgeFinset \ E ⊆ inside A) : False := by
  obtain ⟨E,p⟩ := r.ground.plant
  obtain ⟨e,he,f,hf,n⟩ := p.spare r
  have a := h E p he
  have b := h E p hf
  have g : ({e,f} : Finset (Sym2 V)) ⊆ inside A :=
    Finset.insert_subset a (Finset.singleton_subset_iff.mpr b)
  have l : 2 < A.card := by
    by_contra! d
    exact n (Finset.card_le_one.mp (inside_unique d) _ a _ b)
  obtain ⟨F,q,t⟩ := r.ground.cluster (H := {e,f})
    (Finset.insert_subset (Finset.mem_sdiff.mp he).1
      (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hf).1))
    (Finset.card_le_two.trans_lt l) (inside_join c a b n) sa
  have u : G.edgeFinset \ F ⊆ inside A \ ({e,f} : Finset (Sym2 V)) :=
    fun _ i => Finset.mem_sdiff.mpr ⟨h F q i,fun j => (Finset.mem_sdiff.mp i).2 (t j)⟩
  have v := (r.surplus q.sub q.card).trans (Finset.card_le_card u)
  rw [Finset.card_sdiff_of_subset g, Finset.card_pair n] at v
  have := inside_card c
  omega

lemma three_of_spare (r : Rooted G S 2) (p : Plant G S E)
    (h : G.edgeFinset \ E ⊆ H) (m : e ∈ H) (n : e ∈ E) : 3 ≤ H.card := by
  have q : G.edgeFinset \ E ⊆ H.erase e :=
    fun _ i => Finset.mem_erase.mpr ⟨by rintro rfl; exact (Finset.mem_sdiff.mp i).2 n,h i⟩
  have := (r.surplus p.sub p.card).trans (Finset.card_le_card q)
  rw [Finset.card_erase_of_mem m] at this
  omega

/-- There is a degree-two free vertex whose elimination leaves a grounded
graph of rank one. The two marked vertices remain physically distinct. -/
lemma Rooted.two_good (r : Rooted G S 2) (d : Full G S) (l : (live G S).card ≤ 2) :
    ∃ x, Good G S x := by
  by_contra ng
  have b := r.budget d
  have a := r.ground.boundary_pos (r.nonempty (by decide))
  have spare : ∃ E, Plant G S E ∧ ∃ e ∈ G.edgeFinset \ E, e ∉ inside (junctions G S) := by
    by_contra! h
    exact r.internal_case (A := junctions G S) (by omega) (Finset.filter_subset _ _)
      (fun E p _ m => h E p _ m)
  obtain ⟨F,q,e,m,u⟩ := spare
  obtain ⟨x,y,hx,t,n,rfl⟩ := r.extra m
  have jx := q.onSet.junction q.sub d ng hx t n
  have hy : y ∉ S := fun hy =>
    u (inside_iff.mpr ⟨x,jx,y,q.onSet.junction q.sub d ng hy t.symm
      (by rwa [Sym2.eq_swap (a := y) (b := x)]),t.ne,rfl⟩)
  have nb : ¬ boundary G S ≤ 1 := fun h => n (q.onSet.essential q.sub ⟨_,hx⟩ h t hy)
  have c : (junctions G S).card ≤ 2 := by omega
  obtain ⟨E,p,em,keep⟩ := r.ground.stem c jx hx hy t
  have shape : ∀ z ∈ G.edgeFinset \ E,
      ∃ i ∈ junctions G S, ∃ j ∉ S, G.Adj i j ∧ z = s(i,j) := by
    intro z hz
    obtain ⟨i,j,hi,adj,nn,rfl⟩ := r.extra hz
    have ji := p.onSet.junction p.sub d ng hi adj nn
    refine ⟨i,ji,j,?_,adj,rfl⟩
    intro hj
    have jj := p.onSet.junction p.sub d ng hj adj.symm
      (by rwa [Sym2.eq_swap (a := j) (b := i)])
    rcases pair_limit c ji jj adj.ne jx with rfl|rfl
    · exact nn (keep _ jj adj)
    · rw [Sym2.eq_swap (a := i)] at nn
      exact nn (keep _ ji adj.symm)
  have h : 3 ≤ boundary G S := by
    refine (three_of_spare r p ?_ (mem_border t hy) em).trans card_border
    intro z hz
    obtain ⟨_,_,_,hj,adj,rfl⟩ := shape _ hz
    exact mem_border adj hj
  have out : G.edgeFinset \ E ⊆ (live G S).image (fun i => s(x,i)) := by
    intro z hz
    obtain ⟨i,hi,j,hj,adj,rfl⟩ := shape _ hz
    have := Finset.card_le_one.mp (by omega : (junctions G S).card ≤ 1) i hi x jx
    subst i
    exact Finset.mem_image.mpr ⟨j,live_of_adj hj adj.symm,rfl⟩
  have := (three_of_spare r p out (Finset.mem_image.mpr ⟨y,live_of_adj hy t.symm,rfl⟩)
    em).trans (Finset.card_image_le.trans l)
  omega

end
end CoulombR3.Section3.TwoChords.CoreGraph
