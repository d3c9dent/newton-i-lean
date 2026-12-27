import CoulombR3.Section3.CountParent
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Counting
open Section1 Section2 SimpleGraph
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {m h n : ℕ} {z U : ℝ}


def middle (D : SimpleGraph V) := pruneOnce (graph D)

lemma center_exists (tr : D.IsTree) : ∃ r : V,
    ((core D).verts.Nonempty → r ∈ (core D).verts) ∧
    ((middle D).verts.Nonempty → r ∈ (middle D).verts) := by
  by_cases a : (core D).verts.Nonempty
  · obtain ⟨r,hr⟩ := a
    exact ⟨r,fun _ => hr,fun _ => hr.1⟩
  by_cases b : (middle D).verts.Nonempty
  · obtain ⟨r,hr⟩ := b
    exact ⟨r,fun c => (a c).elim,fun _ => hr⟩
  exact ⟨tr.connected.nonempty.some,fun c => (a c).elim,fun c => (b c).elim⟩

def center (tr : D.IsTree) := (center_exists tr).choose
def base (tr : D.IsTree) := insert (center tr) (nodes (core D))
def up (tr : D.IsTree) := parent tr (center tr)

lemma base_card (tr : D.IsTree) : (base tr).card = height D := by
  by_cases h : (core D).verts.Nonempty
  · have a := (in_nodes (core D) _).mpr ((center_exists tr).choose_spec.1 h)
    change center tr ∈ nodes (core D) at a
    rw [base,Finset.insert_eq_of_mem a,height,max_eq_right (Finset.card_pos.mpr ⟨_,a⟩)]
  · have e : nodes (core D) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun v hv => h ⟨v,(in_nodes _ _).mp hv⟩
    simp [base,height,e]

lemma parent_middle (tr : D.IsTree) {v : V} (h : up tr v ≠ center tr) :
    up tr v ∈ (middle D).verts := by
  obtain ⟨a,b,ne⟩ := parent_pair tr (v:=v) (r:=center tr) h
  exact two_neighbors (H:=graph D) (v:=up tr v) a b ne

lemma from_middle (tr : D.IsTree) {v : V} (hv : v ∈ (middle D).verts) :
    up tr v ∈ base tr := by
  by_cases h : up tr v = center tr
  · exact Finset.mem_insert.mpr (.inl h)
  have x := parent_middle tr h
  have y : up tr (up tr v) ∈ (middle D).verts := by
    by_cases a : up tr (up tr v) = center tr
    · rw [a]
      exact (center_exists tr).choose_spec.2 ⟨_,x⟩
    exact parent_middle tr a
  obtain ⟨a,b,ne⟩ := parent_pair tr (v:=v) (r:=center tr) h
  exact Finset.mem_insert.mpr (.inr ((in_nodes _ _).mpr
    (two_neighbors (H:=middle D) (v:=up tr v) (u:=v) (w:=up tr (up tr v))
      ⟨x,hv,a⟩ ⟨x,y,b⟩ ne)))

lemma from_base (tr : D.IsTree) {v : V} (hv : v ∈ base tr) : up tr v ∈ base tr := by
  rcases Finset.mem_insert.mp hv with rfl|h
  · simp [up,base]
  exact from_middle tr ((in_nodes _ _).mp h).1

lemma from_outer (tr : D.IsTree) (v : V) : up tr (up tr v) ∈ base tr := by
  by_cases h : up tr v = center tr
  · exact from_base tr (Finset.mem_insert.mpr (.inl h))
  exact from_middle tr (parent_middle tr h)

end
end CoulombR3.Section3.Counting
