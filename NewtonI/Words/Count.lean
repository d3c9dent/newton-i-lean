import NewtonI.Words.Seen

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

def saved (s : Finset (Fin l)) := (s.image W.edges).filter fun e => e ∉ Reg
def raw (s : Finset (Fin l)) := s.filter fun j => W.edges j ∈ Reg
def lost (s : Finset (Fin l)) := s.filter (redundant W Reg)

lemma repeated (j : Fin l) (h : W.edges j ∈ (before l j.val).image W.edges) : dense W j := by
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
  intro x hx
  exact (seen_iff W).mpr (Or.inr ⟨i,hi,by rwa [he]⟩)

def balance (s : Finset (Fin l)) :=
  (seen W s).card + (lost W Reg s).card ≤ 1 + (raw W Reg s).card + (saved W Reg s).card

lemma advance (j : Fin l) (h : balance W Reg (before l j.val)) :
    balance W Reg (insert j (before l j.val)) := by
  let s := before l j.val
  have hr : j ∉ raw W Reg s := fun hj => fresh j (Finset.mem_filter.mp hj).1
  have hl : j ∉ lost W Reg s := fun hj => fresh j (Finset.mem_filter.mp hj).1
  have hv := add_vertex W j
  unfold balance at h ⊢
  by_cases he : W.edges j ∈ Reg
  · have h₁ : (raw W Reg (insert j s)).card = (raw W Reg s).card + 1 := by
      rw [raw,Finset.filter_insert,ite_eq_left he]; exact Finset.card_insert_of_notMem hr
    have h₂ : saved W Reg (insert j s) = saved W Reg s := by
      rw [saved,Finset.image_insert,Finset.filter_insert,ite_eq_right (not_not.mpr he)]; rfl
    rw [h₁,h₂]
    by_cases hd : dense W j
    · have h₃ : (lost W Reg (insert j s)).card = (lost W Reg s).card + 1 := by
        rw [lost,Finset.filter_insert,ite_eq_left (show redundant W Reg j from ⟨he,hd⟩)]
        exact Finset.card_insert_of_notMem hl
      rw [h₃,same W j hd]
      unfold s
      omega
    have h₃ : lost W Reg (insert j s) = lost W Reg s := by
      rw [lost,Finset.filter_insert,ite_eq_right (show ¬ redundant W Reg j from fun h => hd h.2)]
      rfl
    rw [h₃]; unfold s; omega
  have h₁ : raw W Reg (insert j s) = raw W Reg s := by
    rw [raw,Finset.filter_insert,ite_eq_right he]; rfl
  have h₂ : lost W Reg (insert j s) = lost W Reg s := by
    rw [lost,Finset.filter_insert,ite_eq_right (show ¬ redundant W Reg j from fun h => he h.1)]; rfl
  rw [h₁,h₂]
  by_cases hx : W.edges j ∈ s.image W.edges
  · have h₃ : saved W Reg (insert j s) = saved W Reg s := by
      rw [saved,Finset.image_insert,Finset.insert_eq_of_mem hx]; rfl
    rw [h₃,same W j (repeated W j hx)]
    exact h
  have h₃ : (saved W Reg (insert j s)).card = (saved W Reg s).card + 1 := by
    rw [saved,Finset.image_insert,Finset.filter_insert,ite_eq_left he,
      Finset.card_insert_of_notMem (fun h => hx (Finset.mem_filter.mp h).1)]; rfl
  rw [h₃]; unfold s; omega

lemma balance_all : balance W Reg Finset.univ := by
  have h (i : ℕ) (hi : i ≤ l) : balance W Reg (before l i) := by
    induction i with
    | zero => simp [balance,start,seen,lost,raw,saved]
    | succ i ih =>
      let j : Fin l := ⟨i,by omega⟩
      rw [step j]
      exact advance W Reg j (ih (by omega))
  simpa [finish] using h l le_rfl
end Route

end
end NewtonI.Words
