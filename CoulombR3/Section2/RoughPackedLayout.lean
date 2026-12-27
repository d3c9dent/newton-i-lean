import CoulombR3.Section2.RoughCutLayout
import CoulombR3.Section2.RoughPackedCuts

/-! Turn the deepest-first packing list into pin-array coordinates. -/

open Set SimpleGraph

namespace CoulombR3.Section2

private theorem rough_sum_index {ι V : Type*} (f : ι → V) (hf : Function.Injective f) :
    ∃ e : ι ⊕ ↥((Set.range f)ᶜ : Set V) ≃ V, ∀ i, e (.inl i) = f i := by
  classical
  exact ⟨(Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range f)), fun _ => rfl⟩

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}

/-- Given an ordered subfamily of packed segments, select two ordinary
edges per segment and identify their actual indices in the pin array. -/
theorem rough_layout_of_ordered {n : ℕ}
    (S : Fin (n + 1) → RoughOutwardFour U hU root) (H : SimpleGraph V)
    (hm : ∀ {v x y : V}, H.Adj v x → H.Adj v y → x = y)
    (hdeg : ∀ i v, v ∈ (S i).walk.support → U.degree v = 2)
    (hdis : ∀ i j, i ≠ j → Disjoint (S i).walk.support.toFinset (S j).walk.support.toFinset)
    (horder : ∀ i j, i < j → ∀ v ∈ (S i).walk.support,
      ∀ w ∈ (S j).walk.support, v ∉ (treePath U hU root w).support) :
    ∃ (Rest : Type u) (_ : Fintype Rest) (L : RoughCutLayout n Rest U hU root),
      ∀ i, (L.cut i).segment = S i ∧
        ¬ H.Adj ((L.cut i).segment.walk.getVert (L.cut i).first) (L.index (.inl (.inl i))) ∧
        ¬ H.Adj ((L.cut i).segment.walk.getVert (L.cut i).second) (L.index (.inl (.inr i))) := by
  classical
  choose l r hl hr hlt hgap hne using fun i => (S i).ordinary_pins H hm
  let f : Fin (n + 1) ⊕ Fin (n + 1) → V :=
    Sum.elim (fun i => (S i).child (l i)) (fun i => (S i).child (r i))
  have alone (i j : Fin (n + 1)) (u v : Fin 4)
      (e : (S i).child u = (S j).child v) : i = j := by
    by_contra h
    exact (Finset.disjoint_left.mp (hdis i j h)) (List.mem_toFinset.mpr ((S i).child_mem u))
      (List.mem_toFinset.mpr (e ▸ (S j).child_mem v))
  have hf : Function.Injective f := by
    intro x y e
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (alone i j (l i) (l j) e)
      | inr j =>
        have he := alone i j (l i) (r j) e
        subst j
        exact (hne i e).elim
    | inr i =>
      cases y with
      | inl j =>
        have he := alone i j (r i) (l j) e
        subst j
        exact (hne i e.symm).elim
      | inr j => exact congrArg Sum.inr (alone i j (r i) (r j) e)
  let R := ((Set.range f)ᶜ : Set V)
  obtain ⟨e,he⟩ := rough_sum_index f hf
  let L : RoughCutLayout n R U hU root :=
    { cut := fun i => ⟨S i,l i,r i,hlt i,fun k _ _ => hdeg i _ ((S i).walk.getVert_mem_support k)⟩
      index := e
      first_eq := fun i => he (.inl i)
      second_eq := fun i => he (.inr i)
      gap := hgap
      disjoint := hdis
      ordered := horder }
  refine ⟨R, inferInstance, L, fun i => ⟨rfl, ?_, ?_⟩⟩
  · change ¬ H.Adj ((S i).walk.getVert (l i)) (e (.inl (.inl i)))
    rw [he]
    exact hl i
  · change ¬ H.Adj ((S i).walk.getVert (r i)) (e (.inl (.inr i)))
    rw [he]
    exact hr i

/-- The packing list enumerates exactly the selected disjoint bands.
Its list order becomes the slot order of the pin change of variables. -/
theorem rough_layout_of_packing_list {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (S : K → RoughOutwardFour U hU root) (H : SimpleGraph V)
    (hm : ∀ {v x y : V}, H.Adj v x → H.Adj v y → x = y)
    (hdeg : ∀ i v, v ∈ (S i).walk.support → U.degree v = 2)
    (hdis : ∀ i j, i ≠ j → Disjoint (S i).walk.support.toFinset (S j).walk.support.toFinset)
    (l : List K) (hn : l.Nodup) (hu : l.toFinset = Finset.univ)
    (ho : l.Pairwise (fun i j => ∀ v ∈ (S i).walk.support, ∀ w ∈ (S j).walk.support,
      v ∉ (treePath U hU root w).support)) :
    ∃ (n : ℕ) (e : Fin (n + 1) ≃ K)
      (Rest : Type u) (_ : Fintype Rest) (L : RoughCutLayout n Rest U hU root),
      ∀ i, (L.cut i).segment = S (e i) ∧
        ¬ H.Adj ((L.cut i).segment.walk.getVert (L.cut i).first) (L.index (.inl (.inl i))) ∧
        ¬ H.Adj ((L.cut i).segment.walk.getVert (L.cut i).second) (L.index (.inl (.inr i))) := by
  classical
  have hall (x : K) : x ∈ l := List.mem_toFinset.mp (hu.symm ▸ Finset.mem_univ x)
  have hp : 0 < l.length := by
    obtain ⟨x⟩ := ‹Nonempty K›
    obtain ⟨j,hj,_⟩ := List.mem_iff_getElem.mp (hall x)
    omega
  let n := l.length - 1
  have hlen : n + 1 = l.length := Nat.sub_add_cancel hp
  let f (i : Fin (n + 1)) : K := l[i.val]'(hlen ▸ i.isLt)
  have hi : Function.Injective f := by
    intro i j he
    exact Fin.ext (hn.getElem_inj.mp he)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (hall x)
    exact ⟨⟨j,hlen.symm ▸ hj⟩,he⟩
  let e := Equiv.ofBijective f ⟨hi,hs⟩
  obtain ⟨R,instR,L,hL⟩ := rough_layout_of_ordered (fun i => S (e i)) H hm
    (fun i => hdeg (e i)) (fun i j h => hdis (e i) (e j) (fun hh => h (e.injective hh)))
    (fun i j h => List.pairwise_iff_getElem.mp ho i.val j.val (hlen ▸ i.isLt) (hlen ▸ j.isLt) h)
  exact ⟨n,e,R,instR,L,hL⟩

end CoulombR3.Section2
