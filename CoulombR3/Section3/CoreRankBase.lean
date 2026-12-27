import CoulombR3.Section3.DoubleImproved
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

/-- The variables still integrated are the vertices in S. Every component
touches a fixed vertex, and every remaining test involves a free vertex. -/
def Ground (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ A : Finset V, A ⊆ S → A.Nonempty → ∃ i ∈ A, ∃ j ∉ A, G.Adj i j

structure Rooted (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop where
  ground : Ground G S
  touch : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∨ y ∈ S
  count : G.edgeFinset.card = S.card + k

def Full (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, 2 ≤ G.degree x

def boundary (G : SimpleGraph V) (S : Finset V) := ∑ x ∈ Sᶜ, G.degree x

def live (G : SimpleGraph V) (S : Finset V) :=
  Sᶜ.filter fun x => 0 < G.degree x

def junctions (G : SimpleGraph V) (S : Finset V) :=
  S.filter fun x => 3 ≤ G.degree x

def Good (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  x ∈ S ∧ G.degree x = 2 ∧ Ground (G.deleteIncidenceSet x) (S.erase x)

lemma mem_live : x ∈ live G S ↔ x ∉ S ∧ 0 < G.degree x := by
  simp [live]

lemma live_of_adj (hx : x ∉ S) (h : G.Adj x y) : x ∈ live G S :=
  mem_live.mpr ⟨hx, (G.degree_pos_iff_exists_adj x).mpr ⟨_, h⟩⟩

lemma Ground.pos (g : Ground G S) (hx : x ∈ S) : 0 < G.degree x := by
  obtain ⟨i, hi, j, _, a⟩ := g {x} (Finset.singleton_subset_iff.mpr hx)
    (Finset.singleton_nonempty x)
  rw [Finset.mem_singleton.mp hi] at a
  exact (G.degree_pos_iff_exists_adj x).mpr ⟨_, a⟩

lemma Rooted.nonempty (r : Rooted G S k) (hk : 0 < k) : S.Nonempty := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < G.edgeFinset.card by rw [r.count]; omega)
  obtain ⟨⟨x,y⟩,rfl⟩ := e.exists_rep
  rcases r.touch ((G.mem_edgeSet).mp (mem_edgeFinset.mp he)) with h|h
  · exact ⟨x,h⟩
  · exact ⟨y,h⟩

lemma adj_two (hx : G.degree x = 2) :
    ∃ u v, u ≠ v ∧ ∀ w, G.Adj x w ↔ w = u ∨ w = v := by
  rw [← G.card_neighborFinset_eq_degree] at hx
  obtain ⟨u,v,h,eq⟩ := Finset.card_eq_two.mp hx
  exact ⟨u,v,h,fun w => by simp [← G.mem_neighborFinset, eq]⟩

lemma unique_adj (h : G.degree x ≤ 1) (a : G.Adj x u) (b : G.Adj x v) :
    u = v := by
  rw [← G.card_neighborFinset_eq_degree] at h
  exact Finset.card_le_one.mp h _ ((G.mem_neighborFinset _ _).mpr a)
    _ ((G.mem_neighborFinset _ _).mpr b)

lemma degree_le_boundary (h : x ∉ S) : G.degree x ≤ boundary G S := by
  exact Finset.single_le_sum (f := fun i => G.degree i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_compl.mpr h)

lemma degree_pair_le (hx : x ∉ S) (hy : y ∉ S) (hn : x ≠ y) :
    G.degree x + G.degree y ≤ boundary G S := by
  have sub : ({x,y} : Finset V) ⊆ Sᶜ := by simp [Finset.insert_subset_iff,hx,hy]
  simpa [boundary, hn] using Finset.sum_le_sum_of_subset (f := fun i => G.degree i) sub

lemma Ground.boundary_pos (g : Ground G S) (hs : S.Nonempty) :
    0 < boundary G S := by
  obtain ⟨x,_,y,hy,a⟩ := g S (by exact fun _ h => h) hs
  exact (mem_live.mp (live_of_adj hy a.symm)).2.trans_le (degree_le_boundary hy)

lemma Rooted.budget (r : Rooted G S k) (d : Full G S) :
    (junctions G S).card + boundary G S ≤ 2 * k := by
  have t : 2*S.card + (junctions G S).card ≤ ∑ x ∈ S, G.degree x := by
    calc
      _ = ∑ x ∈ S, (2 + if 3 ≤ G.degree x then 1 else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [junctions, Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun i hi => by have := d i hi; split <;> omega)
  have eq := S.sum_add_sum_compl (fun i => G.degree i)
  have eq' : ∑ i, G.degree i = 2 * G.edgeFinset.card := by
    convert G.sum_degrees_eq_twice_card_edges using 1
    congr!
  rw [eq', r.count] at eq
  unfold boundary
  omega

lemma Rooted.leaf_or_full (r : Rooted G S k) :
    (∃ x ∈ S, G.degree x = 1) ∨ Full G S := by
  by_cases h : ∃ x ∈ S, G.degree x = 1
  · exact .inl h
  exact .inr fun x hx => Nat.succ_le_of_lt (lt_of_le_of_ne (r.ground.pos hx)
    (fun e => h ⟨_,hx,e.symm⟩))

lemma Rooted.zero_leaf (r : Rooted G S 0) (hs : S.Nonempty) : ∃ x ∈ S, G.degree x = 1 := by
  refine r.leaf_or_full.resolve_right fun d => ?_
  have := r.budget d
  have := r.ground.boundary_pos hs
  omega

end
end CoulombR3.Section3.TwoChords.CoreGraph
