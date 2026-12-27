import CoulombR3.Section2.RoughGoodGroups
import CoulombR3.Section2.RoughPackedCuts

open Set SimpleGraph

namespace CoulombR3.Section2

private theorem sigma_rebuild {G : Type*} {F : G → Type*}
    (x : Sigma F) {j : G} (h : x.1 = j) : x = ⟨j,h ▸ x.2⟩ := by
  subst j
  cases x
  rfl

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A fixed packing chooses every ordinary pair once. The shell
certificate is local to each group, so it also applies to any
all-good selection in the branching argument. -/
theorem rough_packed_layout_groups {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    (centre : G → V) (level : G → ℕ)
    (hpositive : ∀ i, 0 < level i) (hlevel : ∀ i, level i + 4 ≤ 32)
    (hsep : ∀ i j, i ≠ j → 64 < U.dist (centre i) (centre j))
    (hroot : ∀ i, 32 < U.dist (centre i) root)
    (hlo : ∀ i, 1 ≤ (treeLevel U (centre i) (level i)).card)
    (hhi : ∀ i, (treeLevel U (centre i) (level i)).card ≤ 5)
    (hdegree : ∀ i v, level i ≤ U.dist (centre i) v →
      U.dist (centre i) v ≤ level i + 4 → U.degree v = 2)
    (hband : ∀ i v, U.dist (centre i) v = level i →
      ∃ u, U.dist (centre i) u = level i + 4 ∧ ∃ p : U.Walk v u, p.length = 4)
    (H : SimpleGraph V) (hm : ∀ {v x y : V}, H.Adj v x → H.Adj v y → x = y) :
    ∃ (n : ℕ) (Rest : Type u) (_ : Fintype Rest) (L : RoughCutLayout n Rest U hU root)
      (group : Fin (n+1) → G),
      Function.Surjective group ∧
      (∀ j, Fintype.card {i : Fin (n+1) // group i = j} ≤ 5) ∧
      (∀ i, ¬ H.Adj ((L.cut i).segment.walk.getVert (L.cut i).first) (L.index (.inl (.inl i))) ∧
        ¬ H.Adj ((L.cut i).segment.walk.getVert (L.cut i).second) (L.index (.inl (.inr i)))) ∧
      (∀ i v, v ∈ (L.cut i).segment.walk.support →
        level (group i) ≤ U.dist (centre (group i)) v ∧
        U.dist (centre (group i)) v ≤ level (group i) + 4) ∧
      ∀ (D : SimpleGraph V), D ≤ U → ∀ j,
        (∀ i, group i = j → ∃ e ∈ (L.cut i).segment.walk.edges, e ∉ D.edgeSet) →
          ∀ v, level j + 4 ≤ U.dist (centre j) v → ¬ D.Reachable (centre j) v := by
  classical
  let I := Σ j : G, treeLevel U (centre j) (level j)
  have hne (j : G) : Nonempty (treeLevel U (centre j) (level j)) := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (hlo j)
    exact ⟨⟨v,hv⟩⟩
  let j₀ := Classical.choice (inferInstance : Nonempty G)
  letI : Nonempty I := ⟨⟨j₀,Classical.choice (hne j₀)⟩⟩
  obtain ⟨S,hS,hd,hlocal,l,hn,hu,ho⟩ :=
    rough_packed_band_cuts_local U hU root centre level hpositive hlevel hsep hroot hlo hhi hdegree hband
  obtain ⟨n,e,R,instR,L,hL⟩ := rough_layout_of_packing_list S H hm
    (fun i v hv => hdegree i.1 v (hS i v hv).1 (hS i v hv).2) hd l hn hu ho
  let group (i : Fin (n+1)) := (e i).1
  refine ⟨n,R,instR,L,group,?_,?_,fun i => (hL i).2,?_,?_⟩
  · intro j
    obtain ⟨u⟩ := hne j
    obtain ⟨i,hi⟩ := e.surjective ⟨j,u⟩
    exact ⟨i,congrArg Sigma.fst hi⟩
  · intro j
    let f (i : {i : Fin (n+1) // group i = j}) : treeLevel U (centre j) (level j) :=
      i.property ▸ (e i.val).2
    have hf : Function.Injective f := by
      intro i i' hi
      apply Subtype.ext
      apply e.injective
      have he : e i.val = ⟨j,f i⟩ := sigma_rebuild (e i.val) i.property
      have he' : e i'.val = ⟨j,f i'⟩ := sigma_rebuild (e i'.val) i'.property
      rw [he,he',hi]
    exact (Fintype.card_le_of_injective f hf).trans (by simpa using hhi j)
  · intro i v hv
    have hh := congrArg (fun c : RoughOutwardFour U hU root => c.walk.support) (hL i).1
    exact hS (e i) v (hh ▸ hv)
  · intro D hD j hmissing v hv
    apply hlocal D hD j _ v hv
    intro u
    obtain ⟨i,hi⟩ := e.surjective ⟨j,u⟩
    have he := congrArg Sigma.fst hi
    have hg : group i = j := he
    obtain ⟨p,hp,hno⟩ := hmissing i hg
    have hw := congrArg (fun c : RoughOutwardFour U hU root => c.walk.edges) (hL i).1
    rw [hw,hi] at hp
    exact ⟨p,hp,hno⟩

end CoulombR3.Section2
