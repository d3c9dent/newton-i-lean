import CoulombR3.Section3.RetainCycle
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

lemma close_path (a : G.Adj y x)
    (ab : p.support.toFinset ∩ q.support.toFinset = {x,y})
    (sat : innerEdges G (p.support.toFinset ∪ q.support.toFinset) =
      insert s(x,y) (p.edges.toFinset ∪ q.edges.toFinset)) :
    (cons a p).IsChordless := by
  refine isChordless_iff_forall_mem_edges.mpr ?_
  intro i j hi hj adj
  have keep (z : V) (m : z ∈ (cons a p).support) : z ∈ p.support.toFinset := by
    simp only [support_cons,List.mem_cons] at m
    rcases m with rfl|m
    · simp
    · exact List.mem_toFinset.mpr m
  have t := keep _ hi
  have t' := keep _ hj
  have yes := inner_iff.mpr ⟨adj,Finset.mem_union_left q.support.toFinset t,
    Finset.mem_union_left _ t'⟩
  rw [sat,Finset.mem_insert,Finset.mem_union,List.mem_toFinset,List.mem_toFinset] at yes
  rw [edges_cons, List.mem_cons, Sym2.eq_swap (a:=y) (b:=x)]
  rcases yes with e|e|e
  · exact .inl e
  · exact .inr e
  have ti := Finset.mem_inter.mpr ⟨t,List.mem_toFinset.mpr (q.fst_mem_support_of_mem_edges e)⟩
  have tj := Finset.mem_inter.mpr ⟨t',List.mem_toFinset.mpr (q.snd_mem_support_of_mem_edges e)⟩
  rw [ab] at ti tj
  exact .inl (pair_unique Finset.card_le_two ti tj adj.ne (by simp) (by simp) a.ne.symm)

structure Ring (G : SimpleGraph V) where
  root : V
  walk : G.Walk root root
  cycle : walk.IsCycle
  clean : walk.IsChordless

def Ring.rim (l : Ring G) := l.walk.support.toFinset
def Ring.arcs (l : Ring G) := l.walk.edges.toFinset

lemma split_at_chord (r : Twice G) (cy : (p.append q).IsCycle)
    (pp : p.IsPath) (pq : q.IsPath) (a : G.Adj x y) (j : s(x,y) ∉ (p.append q).edges) :
    ∃ l k : Ring G, (p.append q).edges.toFinset ⊆ l.arcs ∪ k.arcs ∧
      ∃ e, e ∈ l.arcs ∧ e ∈ k.arcs := by
  have sat := full_with_chord r cy a (p.append q).start_mem_support
    ((mem_support_append_iff p q).mpr (.inl p.end_mem_support)) j
  have ab := intersection a.ne pp pq cy
  have t : (p.append q).support.toFinset = p.support.toFinset ∪ q.support.toFinset := by
    ext; simp [mem_support_append_iff]
  rw [t,edges_append,List.toFinset_append] at sat
  rw [edges_append,List.mem_append,not_or] at j
  have first : (cons a.symm p).IsCycle :=
    (cons_isCycle_iff _ _).mpr ⟨pp,by rw [Sym2.eq_swap (a:=y) (b:=x)];exact j.1⟩
  have second : (cons a q).IsCycle := (cons_isCycle_iff _ _).mpr ⟨pq,j.2⟩
  have fc := close_path a.symm ab sat
  rw [Finset.inter_comm, Finset.pair_comm] at ab
  rw [Finset.union_comm, Sym2.eq_swap (a:=x) (b:=y),
    Finset.union_comm p.edges.toFinset] at sat
  have sc := close_path a ab sat
  refine ⟨⟨_,_,first,fc⟩,⟨_,_,second,sc⟩,?_,s(x,y),?_,?_⟩
  · intro e m
    simp only [edges_append,List.mem_toFinset,List.mem_append] at m
    simp only [Ring.arcs,Finset.mem_union,List.mem_toFinset,edges_cons,List.mem_cons]
    exact m.imp Or.inr Or.inr
  · simp [Ring.arcs,Sym2.eq_swap (a:=x) (b:=y)]
  · simp [Ring.arcs]

/-- A ring already induced or the two induced rings on a direct chord.
They are chosen before any of the times are integrated. -/
theorem choose_rings (r : Twice G) (cy : c.IsCycle) :
    ∃ l k : Ring G, c.edges.toFinset ⊆ l.arcs ∪ k.arcs ∧
      ∃ e, e ∈ l.arcs ∧ e ∈ k.arcs := by
  by_cases h : c.IsChordless
  · let l : Ring G := ⟨x,c,cy,h⟩
    have s : l.arcs.Nonempty := Finset.card_pos.mp (by
      rw [Ring.arcs,cycle_size cy,rim_size cy]
      exact lt_of_lt_of_le (by decide) cy.three_le_length)
    obtain ⟨e,t⟩ := s
    exact ⟨l,l,Finset.subset_union_left,e,t,t⟩
  rw [Walk.IsChordless] at h
  push Not at h
  obtain ⟨e,m⟩ := h
  obtain ⟨⟨u,v⟩,rfl⟩ := e.exists_rep
  obtain ⟨a,j,hu,hv⟩ := Walk.isChord_sym2Mk.mp m
  let w := c.rotate u hu
  have wc : w.IsCycle := cy.rotate hu
  have ve : v ∈ w.support := (c.mem_support_rotate_iff u hu).mpr hv
  have eq := w.take_spec ve
  have fe : w.edges.toFinset = c.edges.toFinset := by
    ext; simpa only [List.mem_toFinset] using (c.rotate_edges u hu).mem_iff
  have both : ((w.takeUntil v ve).append (w.dropUntil v ve)).IsCycle := by rwa [eq]
  rw [← fe,← eq]
  exact split_at_chord r both (wc.isPath_takeUntil ve)
    (both.isPath_of_append_right (not_nil_of_ne a.ne)) a
    (by rw [eq,← List.mem_toFinset,fe,List.mem_toFinset];exact j)

end CoreGraph

end
end CoulombR3.Section3.TwoChords
