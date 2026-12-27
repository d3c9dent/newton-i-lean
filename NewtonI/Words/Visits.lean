import NewtonI.Words.Count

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

def visits := Finset.univ.filter fun j => W.edges j ∈ B
def initial (j : Fin l) := ∀ i : Fin l, i < j → W.edges i ≠ W.edges j
def entering :=
  ∀ i j : Fin l, i.val+1 = j.val → W.edges j ∈ B →
    W.edges i ∈ Reg ∧ W.verts i.castSucc ≠ W.verts i.succ

def prior (j : Fin l) : Fin l := ⟨j.val-1,by omega⟩

lemma was {j : Fin l} (h : ¬initial W j) : ∃ i < j, W.edges i = W.edges j := by
  simpa [initial] using h

lemma charge_visit (hd : Disjoint B Reg) (h : entering W Reg B) {j : Fin l}
    (hb : W.edges j ∈ B) (hs : ¬ initial W j) : redundant W Reg (prior j) := by
  obtain ⟨i,hi,he⟩ := was W hs
  let k := prior j
  have heq : k.val+1 = j.val := by unfold k prior; simp; omega
  obtain ⟨hr,hv⟩ := h k j heq hb
  have he' : i < k := by
    have ne : i ≠ k := by
      rintro rfl
      exact Set.disjoint_left.mp hd hb (he ▸ hr)
    omega
  have hv' : W.verts k.succ = W.verts j.castSucc := congrArg W.verts (Fin.ext heq)
  have he₁ : W.edges k = s(W.verts k.castSucc,W.verts k.succ) :=
    Sym2.eq_of_ne_mem hv (W.hstart k) (W.hend k) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
  refine ⟨hr,?_⟩
  change dense W k
  intro x hx
  rw [he₁,Sym2.mem_iff] at hx
  rcases hx with rfl|rfl
  · exact saw W k
  rw [hv',seen_iff]
  exact Or.inr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he'⟩,by rw [he]; exact W.hstart j⟩

omit [DecidableEq V] in
lemma first_inj : Set.InjOn W.edges (↑((visits W B).filter (initial W)) : Set (Fin l)) := by
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((Finset.mem_filter.mp hj).2 _ h he)
  · exact h
  exact False.elim ((Finset.mem_filter.mp hi).2 _ h he.symm)

lemma prior_inj : Set.InjOn prior (↑((visits W B).filter fun j => ¬initial W j) : Set (Fin l)) := by
  intro i hi j hj he
  obtain ⟨u,hu,_⟩ := was W (Finset.mem_filter.mp hi).2
  obtain ⟨v,hv,_⟩ := was W (Finset.mem_filter.mp hj).2
  have he' : i.val - 1 = j.val - 1 := congrArg Fin.val he
  omega

def distinct := Finset.univ.image W.edges
lemma count_visits (hd : Disjoint B Reg) (h : entering W Reg B) :
    (visits W B).card ≤ ((distinct W).filter fun e => e ∈ B).card +
      (lost W Reg Finset.univ).card := by
  rw [← Finset.card_filter_add_card_filter_not (s:=visits W B) (initial W)]
  apply Nat.add_le_add
  · apply Finset.card_le_card_of_injOn W.edges _ (first_inj W B)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
      (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩
  apply Finset.card_le_card_of_injOn prior _ (prior_inj W B)
  intro i hi
  obtain ⟨hi,hj⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,charge_visit W Reg B hd h
    (Finset.mem_filter.mp hi).2 hj⟩
end Route

end
end NewtonI.Words
