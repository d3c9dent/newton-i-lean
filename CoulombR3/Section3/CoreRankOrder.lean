import CoulombR3.Section3.CoreRankSlide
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

lemma live_less :
    live (G.deleteIncidenceSet x) (S.erase x) ⊆ live G S := by
  intro y hy
  obtain ⟨q,m⟩ := mem_live.mp hy
  obtain ⟨z,a⟩ := ((G.deleteIncidenceSet x).degree_pos_iff_exists_adj _).mp m
  obtain ⟨a,n,_⟩ := deleteIncidenceSet_adj.mp a
  exact live_of_adj (fun b => q (Finset.mem_erase.mpr ⟨n,b⟩)) a

lemma end_leaf (d : Full G S) (hy : y ∈ S.erase x)
    (a : (G.deleteIncidenceSet x).degree y = 1) : G.Adj x y := by
  obtain ⟨n,m⟩ := Finset.mem_erase.mp hy
  by_contra t
  have h := d y m
  rw [← G.card_neighborFinset_eq_degree] at h
  obtain ⟨u,hu,v,hv,l⟩ := Finset.one_lt_card.mp h
  have au := (G.mem_neighborFinset _ _).mp hu
  have av := (G.mem_neighborFinset _ _).mp hv
  exact l (unique_adj a.le (deleteIncidenceSet_adj.mpr
    ⟨au,n,by rintro rfl; exact t au.symm⟩) (deleteIncidenceSet_adj.mpr
    ⟨av,n,by rintro rfl; exact t av.symm⟩))

lemma single_pair (h : Good (G.deleteIncidenceSet x) (S.erase x) u)
    (c : (live G S).card ≤ 2) (e : ¬ ((S.erase x).erase u).Nonempty)
    (av : G.Adj x v) (n : u ≠ v) : (G.deleteIncidenceSet x).Adj u v := by
  have sv (z : V) (p : z ≠ x) (q : u ≠ z) : z ∉ S :=
    fun m => e ⟨z,Finset.mem_erase.mpr ⟨q.symm,Finset.mem_erase.mpr ⟨p,m⟩⟩⟩
  have fixed (i : V) (a : (G.deleteIncidenceSet x).Adj u i) : i ∈ live G S := by
    obtain ⟨b,_,p⟩ := deleteIncidenceSet_adj.mp a
    exact live_of_adj (sv _ p b.ne) b.symm
  obtain ⟨i,j,l,b⟩ := adj_two h.2.1
  exact (b v).mpr (pair_limit c (fixed i ((b i).mpr (.inl rfl)))
    (fixed j ((b j).mpr (.inr rfl))) l (live_of_adj (sv _ av.ne.symm n) av.symm))

def Next (D : SimpleGraph V) (T : Finset V) (u v : V) : Prop :=
  (u ∈ T ∧ D.degree u = 1) ∨ (Good D T u ∧ D.Adj u v)

lemma Good.turn (h : Good G S x) (r : Rooted G S 2) (d : Full G S)
    (l : (live G S).card ≤ 2) (n : u ≠ v) (b : ∀ w, G.Adj x w ↔ w = u ∨ w = v) :
    let D := G.deleteIncidenceSet x
    let T := S.erase x
    (∃ y, Good D T y ∧ y ≠ u ∧ y ≠ v) ∨ Next D T u v ∨ Next D T v u := by
  let D := G.deleteIncidenceSet x
  let T := S.erase x
  have rr : Rooted D T 1 := h.erase r
  rcases rr.leaf_or_full with ⟨y,m,a⟩|df
  · rcases (b y).mp (end_leaf d m a) with rfl|rfl
    · exact .inr (.inl (.inl ⟨m,a⟩))
    · exact .inr (.inr (.inl ⟨m,a⟩))
  refine or_iff_not_imp_left.mpr ?_
  intro t
  have forced (y : V) (g : Good D T y) : G.Adj x y := by
    rw [b]
    by_contra! w
    exact t ⟨y,g,w⟩
  have direct (i j : V) (ne : i ≠ j) (aj : G.Adj x j) (g : Good D T i)
      (co : ∀ w, G.Adj x w → w ≠ i → w = j) : Next D T i j := by
    right
    refine ⟨g,?_⟩
    by_cases a : (T.erase i).Nonempty
    · obtain ⟨w,aw,gw⟩ := g.next rr df a
      rwa [← co w (forced w gw) aw.ne.symm]
    · exact single_pair g l a aj ne
  obtain ⟨y,g⟩ := rr.one_good df
  rcases (b y).mp (forced _ g) with rfl|rfl
  · exact .inl (direct _ _ n ((b v).mpr (.inr rfl)) g
      (fun w hw nw => ((b w).mp hw).resolve_left nw))
  · exact .inr (direct _ _ n.symm ((b u).mpr (.inl rfl)) g
      (fun w hw nw => ((b w).mp hw).resolve_right nw))

/-- Elimination order for the two marked trajectories. The last alternative
identifies the direct edge where the speed gain must be retained. -/
theorem order (r : Rooted G S 2) (d : Full G S) (l : (live G S).card ≤ 2) :
    ∃ x u v, Good G S x ∧ u ≠ v ∧ (∀ w, G.Adj x w ↔ w = u ∨ w = v) ∧
    ((∃ y, Good (G.deleteIncidenceSet x) (S.erase x) y ∧ y ≠ u ∧ y ≠ v) ∨
      Next (G.deleteIncidenceSet x) (S.erase x) u v) := by
  obtain ⟨x,h⟩ := r.two_good d l
  obtain ⟨u,v,n,b⟩ := adj_two h.2.1
  rcases h.turn r d l n b with a|a|a
  · exact ⟨_,_,_,h,n,b,.inl a⟩
  · exact ⟨_,_,_,h,n,b,.inr a⟩
  · exact ⟨_,_,_,h,n.symm,fun w => (b w).trans or_comm,.inr a⟩

end
end CoulombR3.Section3.TwoChords.CoreGraph
