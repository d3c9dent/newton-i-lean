import CoulombR3.Section2.RoughBandSeparation
import CoulombR3.Section2.RoughFixedCut

open Set SimpleGraph
open scoped BigOperators

namespace CoulombR3.Section2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {U : SimpleGraph V} {hU : U.IsTree} {root : V}

include hU in
private theorem rough_outward_depth {x y : V} (p : U.Walk x y)
    (hout : U.dist root y = U.dist root x + p.length)
    (n : ℕ) (hn : n ≤ p.length) : U.dist root (p.getVert n) = U.dist root x + n := by
  classical
  let path := (treePath U hU root x).append p
  have hlen : path.length = U.dist root y := by
    rw [Walk.length_append,treePath_length,← hout]
  have he := geodesic_getVert_dist U hU root y path hlen
    (i := (treePath U hU root x).length + n) (by simp [path,Walk.length_append,hn])
  change U.dist root (((treePath U hU root x).append p).getVert
    ((treePath U hU root x).length + n)) = _ at he
  rwa [Walk.getVert_append, ite_eq_right (by omega), Nat.add_sub_cancel_left,treePath_length] at he

/-- The fixed set of a rooted subtree is a prefix on each outward walk. -/
theorem rough_fixed_prefix_on_outward {x y : V} (p : U.Walk x y)
    (hout : U.dist root y = U.dist root x + p.length)
    (free : V → Prop)
    (hclosed : ∀ v, ¬ free v → ∀ u ∈ (treePath U hU root v).support, ¬ free u)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) (hfixed : ¬ free (p.getVert j)) :
    ¬ free (p.getVert i) := by
  classical
  let q := p.drop i
  have hq : U.dist root y = U.dist root (p.getVert i) + q.length := by
    rw [rough_outward_depth (hU := hU) p hout i (hij.trans hj)]
    change U.dist root y = U.dist root x + i + (p.drop i).length
    rw [Walk.drop_length,hout]
    omega
  have hv : p.getVert j ∈ q.support := by
    have hh := q.getVert_mem_support (j-i)
    change (p.drop i).getVert (j-i) ∈ q.support at hh
    rwa [Walk.drop_getVert,Nat.add_sub_of_le hij] at hh
  exact hclosed _ hfixed _ (rough_band_start_ancestor U hU q hq hv)

/-- Every four-edge interval of an outward rooted walk gives an actual
outward cut with its entering vertices at the corresponding indices. -/
theorem rough_outward_subsegment {x y : V} (p : U.Walk x y)
    (hout : U.dist root y = U.dist root x + p.length)
    (j : ℕ) (hj : j + 4 ≤ p.length) :
    ∃ S : RoughOutwardFour U hU root,
      S.first = p.getVert j ∧ S.last = p.getVert (j+4) ∧
      (∀ k : Fin 4, S.child k = p.getVert (j + k.val + 1)) ∧
      S.walk.edges ⊆ p.edges := by
  classical
  let q := p.drop j
  let w := q.take 4
  have hdepth := rough_outward_depth (hU := hU) p hout
  have hwlen : w.length = 4 := by
    change ((p.drop j).take 4).length = _
    rw [Walk.take_length,Walk.drop_length]
    omega
  have hend : q.getVert 4 = p.getVert (j+4) := Walk.drop_getVert p j 4
  have hrooted : U.dist root (q.getVert 4) = U.dist root (p.getVert j) + 4 := by
    rw [hend, hdepth (j+4) hj,hdepth j (by omega)]
    omega
  refine ⟨⟨p.getVert j,q.getVert 4,w,hwlen,hrooted⟩,rfl,hend,?_,?_⟩
  · intro k
    change ((p.drop j).take 4).getVert (k.val+1) = _
    rw [Walk.take_getVert,Walk.drop_getVert,min_eq_right (show k.val+1 ≤ 4 by omega)]
    congr 1
  · change ((p.drop j).take 4).edges ⊆ p.edges
    rw [Walk.edges_take,Walk.edges_drop]
    exact (List.take_sublist ..).subset.trans (List.drop_sublist ..).subset

/-- Four free entering vertices on an outward branch imply that its
last four edges are all free when fixed vertices form a rooted prefix. -/
theorem rough_exterior_suffix {n : ℕ} (fixed : ℕ → Prop) [DecidablePred fixed]
    (hprefix : ∀ i j, i ≤ j → j < n → fixed j → fixed i)
    (hcount : 4 ≤ ((Finset.range n).filter (fun i => ¬ fixed i)).card) :
    4 ≤ n ∧ ∀ i, n-4 ≤ i → i < n → ¬ fixed i := by
  have hn : 4 ≤ n := hcount.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_range n))
  refine ⟨hn,?_⟩
  intro i hlo hhi hfi
  have hsub : (Finset.range n).filter (fun i => ¬ fixed i) ⊆ Finset.Ico (i+1) n := by
    intro k hk
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hk
    have hk' := Finset.mem_range.mp h₁
    apply Finset.mem_Ico.mpr
    refine ⟨?_,hk'⟩
    by_contra! hh
    exact h₂ (hprefix k i (by omega) hhi hfi)
  have hh := hcount.trans (Finset.card_le_card hsub)
  rw [Nat.card_Ico] at hh
  omega

/-- Eight exterior edges split across two outward branches produce a
four-edge exterior segment, with two ordinary entering pins. -/
theorem rough_exterior_choose_pairs
    {x y₁ y₂ : V} (p : (i : Fin 2) → U.Walk x (Fin.cases y₁ (fun _ => y₂) i))
    (hout : ∀ i, U.dist root (Fin.cases y₁ (fun _ => y₂) i) = U.dist root x + (p i).length)
    (free : V → Prop) [DecidablePred free]
    (hclosed : ∀ v, ¬ free v → ∀ u ∈ (treePath U hU root v).support, ¬ free u)
    (hcount : 8 ≤ ∑ i : Fin 2,
      ((Finset.range (p i).length).filter (fun k => free ((p i).getVert (k+1)))).card)
    (H : SimpleGraph V) (hm : ∀ {v x y : V}, H.Adj v x → H.Adj v y → x = y) :
    ∃ (i : Fin 2) (S : RoughOutwardFour U hU root) (j k : Fin 4),
      S.last = Fin.cases y₁ (fun _ => y₂) i ∧
      (∀ l : Fin 4, free (S.child l)) ∧ S.walk.edges ⊆ (p i).edges ∧
      ¬ H.Adj (S.walk.getVert j) (S.child j) ∧
      ¬ H.Adj (S.walk.getVert k) (S.child k) ∧
      j.val < k.val ∧ k.val ≤ j.val+2 := by
  classical
  let c (i : Fin 2) := ((Finset.range (p i).length).filter (fun k =>
    free ((p i).getVert (k+1)))).card
  have hi : ∃ i, 4 ≤ c i := by
    by_contra! h
    change 8 ≤ ∑ i : Fin 2, c i at hcount
    rw [Fin.sum_univ_two] at hcount
    have h₀ := h 0
    have h₁ := h 1
    omega
  obtain ⟨i,hi⟩ := hi
  let n := (p i).length
  obtain ⟨hn,hsuf⟩ := rough_exterior_suffix (n := n) (fun j => ¬ free ((p i).getVert (j+1)))
    (fun j k hj hk => rough_fixed_prefix_on_outward (p i) (hout i) free hclosed (by omega) (by omega))
    (by simpa only [not_not] using hi)
  have hj : n-4+4 ≤ n := by omega
  obtain ⟨S,_,hS,hChild,hEdges⟩ := rough_outward_subsegment (hU := hU) (p i) (hout i) (n-4) hj
  obtain ⟨j,k,hj',hk',hjk,hgap,_⟩ := S.ordinary_pins H hm
  refine ⟨i,S,j,k,?_,?_,hEdges,hj',hk',hjk,hgap⟩
  · rwa [show n-4+4 = (p i).length by omega,Walk.getVert_length] at hS
  · intro l
    rw [hChild]
    exact not_not.mp (hsuf (n-4+l.val) (by omega) (by have := l.isLt; omega))

universe u

/-- Use exactly the two chosen exterior pin coordinates in the
single-cut layout. Only the interior vertices that will be discarded
need the degree-two condition. -/
theorem rough_exterior_single_layout
    {V : Type u} [Fintype V] [DecidableEq V]
    {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}
    (S : RoughOutwardFour U hU root) (i j : Fin 4)
    (hij : i.val < j.val) (hgap : j.val ≤ i.val+2)
    (hdeg : ∀ k, i.val < k → k ≤ j.val → U.degree (S.walk.getVert k) = 2) :
    ∃ (Rest : Type u) (_ : Fintype Rest) (L : RoughCutLayout 0 Rest U hU root),
      L.cut 0 = ⟨S,i,j,hij,hdeg⟩ ∧
      L.index (.inl (.inl 0)) = S.child i ∧ L.index (.inl (.inr 0)) = S.child j := by
  classical
  have hne : S.child i ≠ S.child j := by
    intro h
    have hh := congrArg (U.dist root) h
    change U.dist root (S.walk.getVert (i.val+1)) = U.dist root (S.walk.getVert (j.val+1)) at hh
    rw [S.walk_root_depth (by omega),S.walk_root_depth (by omega)] at hh
    omega
  let f : Fin 1 ⊕ Fin 1 → V := Sum.elim (fun _ => S.child i) (fun _ => S.child j)
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact (hne h).elim
    · exact (hne h.symm).elim
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  let Rest := ↥((Set.range f)ᶜ : Set V)
  let e := (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl Rest)).trans
    (Equiv.sumCompl (· ∈ Set.range f))
  let L : RoughCutLayout 0 Rest U hU root :=
    { cut := fun _ => ⟨S,i,j,hij,hdeg⟩
      index := e
      first_eq := fun _ => rfl
      second_eq := fun _ => rfl
      gap := fun _ => hgap
      disjoint := fun i j h => (h (Fin.ext (by have := i.isLt; have := j.isLt; omega))).elim
      ordered := fun i j h => by have hi : i.val < j.val := h; omega }
  exact ⟨Rest,inferInstance,L,rfl,rfl,rfl⟩

end CoulombR3.Section2
