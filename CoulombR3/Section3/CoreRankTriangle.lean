import CoulombR3.Section3.CoreRankPlant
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

def inside (S : Finset V) : Finset (Sym2 V) :=
  Finset.univ.filter fun e => ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ e = s(x,y)

lemma inside_iff : e ∈ inside S ↔ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ e = s(x,y) := by
  simp [inside]

lemma inside_unique (c : S.card ≤ 2) : (inside S).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  obtain ⟨x,hx,y,hy,n,rfl⟩ := inside_iff.mp he
  obtain ⟨u,hu,v,hv,m,rfl⟩ := inside_iff.mp hf
  exact pair_unique c hx hy n hu hv m

lemma inside_card (c : S.card ≤ 3) : (inside S).card ≤ 3 := by
  by_cases t : S.card ≤ 2
  · exact (inside_unique t).trans (by decide)
  obtain ⟨i,j,k,_,_,_,rfl⟩ := Finset.card_eq_three.mp (show S.card = 3 by omega)
  refine (Finset.card_le_card (show inside {i,j,k} ⊆ {s(i,j),s(i,k),s(j,k)} from ?_)).trans ?_
  · intro e he
    obtain ⟨x,hx,y,hy,n,rfl⟩ := inside_iff.mp he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
    simp only [Sym2.eq_iff]
    grind
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)

/-- Two different edges between at most three vertices link them all. -/
lemma inside_join (c : S.card ≤ 3) (he : e ∈ inside S) (hf : f ∈ inside S)
    (hn : e ≠ f) (T : Finset V) (hit : ∃ i ∈ S, i ∈ T) :
    S ⊆ T ∨ ∃ i ∈ T, ∃ j ∉ T, s(i,j) ∈ ({e,f} : Finset (Sym2 V)) := by
  by_cases b : S ⊆ T
  · exact .inl b
  obtain ⟨i,hi,it⟩ := hit
  obtain ⟨j,hj,jt⟩ := Finset.not_subset.mp b
  right
  by_contra ng
  have side : ∀ z ∈ ({e,f} : Finset (Sym2 V)),
      z ∈ inside (S ∩ T) ∨ z ∈ inside (S \ T) := by
    intro z hz
    have h : z ∈ inside S := (Finset.insert_subset he (Finset.singleton_subset_iff.mpr hf)) hz
    obtain ⟨x,hx,y,hy,n,rfl⟩ := inside_iff.mp h
    by_cases m : x ∈ T
    · by_cases l : y ∈ T
      · exact .inl (inside_iff.mpr ⟨_,Finset.mem_inter.mpr ⟨hx,m⟩,_,
          Finset.mem_inter.mpr ⟨hy,l⟩,n,rfl⟩)
      · exact (ng ⟨_,m,_,l,hz⟩).elim
    · by_cases l : y ∈ T
      · exact (ng ⟨_,l,_,m,by rwa [Sym2.eq_swap (a := y) (b := x)]⟩).elim
      · exact .inr (inside_iff.mpr ⟨_,Finset.mem_sdiff.mpr ⟨hx,m⟩,_,
          Finset.mem_sdiff.mpr ⟨hy,l⟩,n,rfl⟩)
  have sum : (S ∩ T).card + (S \ T).card = S.card := by
    rw [add_comm, Finset.card_sdiff_add_card_inter]
  have p := Finset.card_pos.mpr (show (S ∩ T).Nonempty from ⟨_,Finset.mem_inter.mpr ⟨hi,it⟩⟩)
  have q := Finset.card_pos.mpr (show (S \ T).Nonempty from ⟨_,Finset.mem_sdiff.mpr ⟨hj,jt⟩⟩)
  have idx {B : Finset V} {z : Sym2 V} (h : z ∈ inside B) : 2 ≤ B.card := by
    obtain ⟨u,hu,v,hv,n,_⟩ := inside_iff.mp h
    exact Finset.one_lt_card.mpr ⟨u,hu,v,hv,n⟩
  rcases side e (by simp) with a|a <;> rcases side f (by simp) with b|b
  · exact hn (Finset.card_le_one.mp (inside_unique (by omega)) _ a _ b)
  · have := idx a; have := idx b; omega
  · have := idx a; have := idx b; omega
  · exact hn (Finset.card_le_one.mp (inside_unique (by omega)) _ a _ b)

end
end CoulombR3.Section3.TwoChords.CoreGraph
