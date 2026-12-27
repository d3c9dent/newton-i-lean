import CoulombR3.Section3.WordsShape

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace

namespace NewtonI.Words
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {E V : Type*} {G : SimpleGraph V}

namespace Route
variable [DecidableEq V] {l R M : ℕ} (W : ForceWalk G l)
variable (Reg B : Set (Sym2 V))

def before (l i : ℕ) := Finset.univ.filter fun j : Fin l => j.val < i
lemma start : before l 0 = ∅ := by simp [before]
lemma finish : before l l = Finset.univ := by ext; simp [before]
lemma step (j : Fin l) : before l (j.val+1) = insert j (before l j.val) := by
  ext i; simp [before,Fin.ext_iff]; omega
lemma fresh (j : Fin l) : j ∉ before l j.val := by simp [before]

def seen (s : Finset (Fin l)) := insert (W.verts 0) (s.biUnion fun i => (W.edges i).toFinset)

lemma seen_iff {x : V} {s : Finset (Fin l)} :
    x ∈ seen W s ↔ x = W.verts 0 ∨ ∃ i ∈ s, x ∈ W.edges i := by
  simp [seen]

lemma saw (j : Fin l) : W.verts j.castSucc ∈ seen W (before l j.val) := by
  rw [seen_iff]
  by_cases h : j.castSucc = 0
  · exact Or.inl (by rw [h])
  refine Or.inr ⟨j.castSucc.pred h,?_,?_⟩
  · have hz : j.val ≠ 0 := fun he => h (Fin.ext he)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [Fin.val_pred,Fin.val_castSucc]
    omega
  simpa only [Fin.succ_pred] using W.hend (j.castSucc.pred h)

def dense (j : Fin l) := ∀ x ∈ W.edges j, x ∈ seen W (before l j.val)
def redundant (j : Fin l) := W.edges j ∈ Reg ∧ dense W j

lemma same (j : Fin l) (h : dense W j) :
    seen W (insert j (before l j.val)) = seen W (before l j.val) := by
  ext x; rw [seen_iff,seen_iff]
  constructor
  · rintro (hx|⟨i,hi,hx⟩)
    · exact Or.inl hx
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact (seen_iff W).mp (h _ hx)
    exact Or.inr ⟨i,hi,hx⟩
  rintro (hx|⟨i,hi,hx⟩)
  · exact Or.inl hx
  exact Or.inr ⟨i,Finset.mem_insert_of_mem hi,hx⟩

lemma add_vertex (j : Fin l) :
    (seen W (insert j (before l j.val))).card ≤ (seen W (before l j.val)).card+1 := by
  obtain ⟨y,hy⟩ := Sym2.mem_iff_exists.mp (W.hstart j)
  apply le_trans _ (Finset.card_insert_le y _)
  apply Finset.card_le_card
  intro x hx
  rw [seen_iff] at hx
  rw [Finset.mem_insert]
  rcases hx with hx|⟨i,hi,hx⟩
  · exact Or.inr ((seen_iff W).mpr (Or.inl hx))
  rcases Finset.mem_insert.mp hi with rfl|hi
  · rw [hy,Sym2.mem_iff] at hx
    exact hx.elim (fun h => Or.inr (h ▸ saw W _)) Or.inl
  exact Or.inr ((seen_iff W).mpr (Or.inr ⟨i,hi,hx⟩))
end Route

end
end NewtonI.Words
