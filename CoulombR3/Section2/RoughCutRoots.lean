import CoulombR3.Section2.RoughActualGood
import CoulombR3.Section2.RoughPackedLayout

open Set SimpleGraph
open scoped Sym2 BigOperators

namespace CoulombR3.Section2

universe u
open CoulombR3.Section1

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}

/-- Keep exactly the original edges except the incoming edge of each
detached vertex. The depth comparisons choose the incoming endpoint. -/
def roughRemainingGraph (U : SimpleGraph V) (root : V) (detached : Finset V) : SimpleGraph V where
  Adj v w := U.Adj v w ∧ (v ∈ detached → ¬ U.dist root w < U.dist root v) ∧
    (w ∈ detached → ¬ U.dist root v < U.dist root w)
  symm := by
    constructor
    intro v w h
    exact ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless := ⟨fun _ h => U.loopless.irrefl _ h.1⟩

variable {a b : ℝ} (g : RoughVertexForces V a b) (h0 : 0 ∈ Icc a b)

private theorem roughArrayForest_parent_adj (d : Finset V) (pins : V → RoughPin)
    (v p : V) (pin : RoughFrozenPin a b)
    (hp : (roughArrayForest U hU root g h0 d pins).parent v = some (p,pin)) :
    (roughRemainingGraph U root d).Adj v p := by
  change (if v ∈ d then none else
    if h : 0 < U.dist root v then
      some (treeParent U hU root v h,g.pin h0 (treeParent U hU root v h) v (pins v))
    else none) = some (p,pin) at hp
  split at hp
  · contradiction
  · rename_i nd
    split at hp
    · rename_i hd
      have he := congrArg Prod.fst (Option.some.inj hp)
      dsimp only at he
      subst p
      obtain ⟨ha,hr⟩ := treeParent_spec U hU root v hd
      exact ⟨ha, fun ha => (nd ha).elim, fun _ => by omega⟩
    · contradiction

private theorem roughArrayForest_root_mem (d : Finset V) (pins : V → RoughPin) (v : V) :
    (roughArrayForest U hU root g h0 d pins).root v = root ∨
      (roughArrayForest U hU root g h0 d pins).root v ∈ d := by
  let F := roughArrayForest U hU root g h0 d pins
  let w := F.root v
  by_cases hd : w ∈ d
  · exact Or.inr hd
  · left
    have hnone := F.root_isRoot v
    change F.parent w = none at hnone
    have hzero : U.dist root w = 0 := by
      by_contra hn
      have hh : 0 < U.dist root w := Nat.pos_of_ne_zero hn
      simp [F, roughArrayForest, hd, hh] at hnone
    exact (hU.connected.dist_eq_zero_iff.mp hzero).symm

private theorem roughArrayForest_same_root (d : Finset V) (pins pins' : V → RoughPin) (v : V) :
    (roughArrayForest U hU root g h0 d pins).root v =
      (roughArrayForest U hU root g h0 d pins').root v := by
  let F := roughArrayForest U hU root g h0 d pins
  let F' := roughArrayForest U hU root g h0 d pins'
  change F.root v = F'.root v
  conv_lhs => rw [RoughRootedForest.root]
  conv_rhs => rw [RoughRootedForest.root]
  by_cases hd : v ∈ d
  · have h (p : V → RoughPin) : (roughArrayForest U hU root g h0 d p).parent v = none := by
      simp [roughArrayForest, hd]
    have eq₁ : F.parent v = none := h pins
    have eq₂ : F'.parent v = none := h pins'
    rw [eq₁, eq₂]
  · by_cases hv : 0 < U.dist root v
    · let u := treeParent U hU root v hv
      have h (p : V → RoughPin) :
          (roughArrayForest U hU root g h0 d p).parent v = some (u,g.pin h0 u v (p v)) := by
        simp [roughArrayForest, hd, hv, u]
      have eq₁ : F.parent v = some (u,g.pin h0 u v (pins v)) := h pins
      have eq₂ : F'.parent v = some (u,g.pin h0 u v (pins' v)) := h pins'
      rw [eq₁,eq₂]
      change F.root u = F'.root u
      exact roughArrayForest_same_root d pins pins' u
    · have h (p : V → RoughPin) : (roughArrayForest U hU root g h0 d p).parent v = none := by
        simp [roughArrayForest, hd, hv]
      have eq₁ : F.parent v = none := h pins
      have eq₂ : F'.parent v = none := h pins'
      rw [eq₁,eq₂]
termination_by U.dist root v
decreasing_by have := (treeParent_spec U hU root v hv).2; omega

namespace RoughCutLayout

variable {n k : ℕ} {Rest : Type*} [Fintype Rest] (L : RoughCutLayout n Rest U hU root)

abbrev remainingGraph := roughRemainingGraph U root (L.newRoots Finset.univ)

theorem remainingGraph_le : L.remainingGraph ≤ U := fun _ _ h => h.1

theorem remainingGraph_missing (i : Fin (n + 1)) :
    ∃ e ∈ (L.cut i).segment.walk.edges, e ∉ L.remainingGraph.edgeSet := by
  let c := L.cut i
  let S := c.segment
  let j := c.second.val
  let u := S.walk.getVert j
  let v := S.child c.second
  have hj : j < S.walk.length := S.length_eq.symm ▸ c.second.isLt
  have he : s(u,v) ∈ S.walk.edges := by
    apply (S.walk.mk_mem_edges_iff_exists).mpr
    exact ⟨j,hj,rfl⟩
  refine ⟨s(u,v),he,?_⟩
  intro h
  have hv : v ∈ L.newRoots (Finset.univ : Finset (Fin (n + 1))) := by
    change v ∈ Finset.univ.image (fun i => L.index (.inl (.inr i)))
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,L.second_eq i⟩
  have hadj : L.remainingGraph.Adj u v := h
  have hu : U.dist root u < U.dist root v := by
    change U.dist root (S.walk.getVert j) < U.dist root (S.walk.getVert (j+1))
    rw [S.walk_root_depth (by have := c.second.isLt; change j < 4 at this; omega),
      S.walk_root_depth (by have := c.second.isLt; change j < 4 at this; omega)]
    omega
  exact hadj.2.2 hv hu

/-- Reindex the new roots by the designated endpoints and their
complement using separation in the actual cut graph. -/
theorem finalRoots_of_separation (centre opp : Fin k → V)
    (hr : ∀ i, ¬ L.remainingGraph.Reachable (centre i) root)
    (hc : ∀ i j, i ≠ j → ¬ L.remainingGraph.Reachable (centre i) (centre j))
    (ho : ∀ i j, ¬ L.remainingGraph.Reachable (centre i) (opp j)) :
    ∃ (Extra : Type) (_ : Fintype Extra) (r : Fin k ⊕ Extra ≃ Fin (n + 1)),
      (∀ y i, (L.finalForest g h0 r y).root (centre i) = L.index (.inl (.inr (r (.inl i))))) ∧
      ∀ y i j, (L.finalForest g h0 r y).root (centre i) ≠ (L.finalForest g h0 r y).root (opp j) := by
  classical
  let d := L.newRoots Finset.univ
  let F := roughArrayForest U hU root g h0 d (fun _ => (0,0,0))
  have reach (v : V) := F.reachable_root L.remainingGraph
    (roughArrayForest_parent_adj g h0 d (fun _ => (0,0,0))) v
  have hin (i : Fin k) : F.root (centre i) ∈ d := by
    rcases roughArrayForest_root_mem g h0 (root := root) (hU := hU) d (fun _ => (0,0,0)) (centre i) with h | h
    · have hh := reach (centre i)
      change L.remainingGraph.Reachable (centre i) (F.root (centre i)) at hh
      rw [h] at hh
      exact (hr i hh).elim
    · exact h
  have hes (i : Fin k) : ∃ j : Fin (n + 1), L.index (.inl (.inr j)) = F.root (centre i) := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (hin i)
    exact ⟨j,hj⟩
  choose f hf using hes
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    have h := (hf i).symm.trans ((congrArg (fun j => L.index (.inl (.inr j))) he).trans (hf j))
    exact hc i j hn ((reach (centre i)).trans (h ▸ (reach (centre j)).symm))
  let Extra := ↥((Set.range f)ᶜ : Set (Fin (n + 1)))
  let r : Fin k ⊕ Extra ≃ Fin (n + 1) :=
    (Equiv.sumCongr (Equiv.ofInjective f hi) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range f))
  have hfix y v : (L.finalForest g h0 r y).root v = F.root v :=
    roughArrayForest_same_root g h0 d _ _ v
  refine ⟨Extra,inferInstance,r,fun y i => (hfix y _).trans (hf i).symm,?_⟩
  intro y i j he
  rw [hfix,hfix] at he
  exact ho i j ((reach (centre i)).trans (he ▸ (reach (opp j)).symm))

/-- With one cut, separation determines the new root without choosing a
reindexing of any unused roots. -/
theorem singleFinalRoots {Rest₀ : Type*} [Fintype Rest₀]
    (S : RoughCutLayout 0 Rest₀ U hU root) (centre opp : V)
    (hr : ¬ S.remainingGraph.Reachable centre root)
    (ho : ¬ S.remainingGraph.Reachable centre opp) :
    let r := Equiv.sumEmpty (Fin 1) (Fin 0)
    (∀ y, (S.finalForest g h0 r y).root centre = S.index (.inl (.inr 0))) ∧
    (∀ y, (S.finalForest g h0 r y).root centre ≠ (S.finalForest g h0 r y).root opp) := by
  let r := Equiv.sumEmpty (Fin 1) (Fin 0)
  let d := S.newRoots Finset.univ
  let reachable y v :=
    (S.finalForest g h0 r y).reachable_root S.remainingGraph
      (roughArrayForest_parent_adj g h0 d _) v
  constructor
  · intro y
    rcases roughArrayForest_root_mem g h0 (root := root) (hU := hU) d
      (roughDecodePins S.index Finset.univ (assembleFinal r ((fun _ => 0),y))) centre with h | h
    · have hh := reachable y centre
      change S.remainingGraph.Reachable centre ((S.finalForest g h0 r y).root centre) at hh
      change (S.finalForest g h0 r y).root centre = root at h
      rw [h] at hh
      exact (hr hh).elim
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
      have he : j = 0 := Fin.ext (by have := j.isLt; omega)
      rw [he] at hj
      exact hj.symm
  · intro y he
    exact ho ((reachable y centre).trans (he ▸ (reachable y opp).symm))

end RoughCutLayout
/-- The geometric inputs of the joint endpoint estimate follow from
the selected packed bands. This works for any nonempty selected
subfamily satisfying the packing separation. -/
theorem rough_packed_good_geometry
    {V : Type u} [Fintype V] [DecidableEq V]
    (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    {a b : ℝ} (g : RoughVertexForces V a b) (h0 : 0 ∈ Icc a b)
    {k : ℕ} (hk : 0 < k) (centre opp : Fin k → V) (level : Fin k → ℕ)
    (hpositive : ∀ i, 0 < level i) (hlevel : ∀ i, level i + 4 ≤ 32)
    (hsep : ∀ i j, i ≠ j → 64 < U.dist (centre i) (centre j))
    (hr : ∀ i, 32 < U.dist (centre i) root)
    (ho : ∀ i j, 32 < U.dist (centre i) (opp j))
    (hlo : ∀ i, 1 ≤ (treeLevel U (centre i) (level i)).card)
    (hhi : ∀ i, (treeLevel U (centre i) (level i)).card ≤ 5)
    (hdegree : ∀ i v, level i ≤ U.dist (centre i) v →
      U.dist (centre i) v ≤ level i + 4 → U.degree v = 2)
    (hband : ∀ i v, U.dist (centre i) v = level i →
      ∃ u, U.dist (centre i) u = level i + 4 ∧ ∃ p : U.Walk v u, p.length = 4)
    (H : SimpleGraph V) (hm : ∀ {v x y : V}, H.Adj v x → H.Adj v y → x = y) :
    ∃ (n : ℕ) (_ : n + 1 ≤ 5 * k) (Rest : Type u) (_ : Fintype Rest)
      (L : RoughCutLayout n Rest U hU root) (Extra : Type) (_ : Fintype Extra)
      (r : Fin k ⊕ Extra ≃ Fin (n + 1)),
      (∀ i, ¬ H.Adj ((L.cut i).segment.walk.getVert (L.cut i).first) (L.index (.inl (.inl i))) ∧
        ¬ H.Adj ((L.cut i).segment.walk.getVert (L.cut i).second) (L.index (.inl (.inr i)))) ∧
      (∀ y i, (L.finalForest g h0 r y).root (centre i) = L.index (.inl (.inr (r (.inl i))))) ∧
      (∀ y i j, (L.finalForest g h0 r y).root (centre i) ≠ (L.finalForest g h0 r y).root (opp j)) ∧
      (∀ i j, centre i ∉ (L.cut j).segment.discarded (L.cut j).first (L.cut j).second) ∧
      (∀ i j, opp i ∉ (L.cut j).segment.discarded (L.cut j).first (L.cut j).second) := by
  classical
  let K := Σ i : Fin k, treeLevel U (centre i) (level i)
  have hne i : Nonempty (treeLevel U (centre i) (level i)) := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (hlo i)
    exact ⟨⟨v,hv⟩⟩
  let i₀ : Fin k := ⟨0,hk⟩
  letI : Nonempty K := ⟨⟨i₀, Classical.choice (hne i₀)⟩⟩
  obtain ⟨S,hS,hd,hseparate,l,hn,hu,hs⟩ :=
    rough_packed_band_cuts U hU root centre level hpositive hlevel hsep hr hlo hhi hdegree hband
  obtain ⟨n,e,R,instR,L,hL⟩ := rough_layout_of_packing_list S H hm
    (fun i v hv => hdegree i.1 v (hS i v hv).1 (hS i v hv).2) hd l hn hu hs
  have hmissing (i : K) : ∃ f ∈ (S i).walk.edges, f ∉ L.remainingGraph.edgeSet := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [← (hL j).1]
    exact L.remainingGraph_missing j
  have hsep' := hseparate L.remainingGraph L.remainingGraph_le hmissing
  obtain ⟨X,instX,r,hroot,hopp⟩ := L.finalRoots_of_separation g h0 centre opp
    (fun i => hsep' i root ((hlevel i).trans (hr i).le))
    (fun i j hn => hsep' i (centre j) ((hlevel i).trans (by linarith [hsep i j hn])))
    (fun i j => hsep' i (opp j) ((hlevel i).trans (ho i j).le))
  have hn' : n + 1 ≤ 5 * k := by
    have he := Fintype.card_congr e
    rw [Fintype.card_fin] at he
    rw [he]
    change Fintype.card (Σ i : Fin k, treeLevel U (centre i) (level i)) ≤ _
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _i : Fin k, 5 := Finset.sum_le_sum (fun i _ => by simpa using hhi i)
      _ = 5 * k := by simp [Nat.mul_comm]
  have far (j : Fin (n+1)) (v : V) (hv : v ∈ (L.cut j).segment.walk.support) :
      level (e j).1 ≤ U.dist (centre (e j).1) v ∧
      U.dist (centre (e j).1) v ≤ level (e j).1 + 4 := by
    rw [(hL j).1] at hv
    exact hS (e j) v hv
  refine ⟨n,hn',R,instR,L,X,instX,r,fun i => (hL i).2,hroot,hopp,?_,?_⟩
  · rintro i j ⟨q,_,_,hq⟩
    have hf := far j (centre i) (hq ▸ (L.cut j).segment.walk.getVert_mem_support q)
    by_cases hi : (e j).1 = i
    · rw [hi, U.dist_self] at hf
      exact (not_lt_of_ge hf.1) (hpositive i)
    · exact (not_lt_of_ge (hf.2.trans (by linarith [hlevel (e j).1]))) (hsep _ _ hi)
  · rintro i j ⟨q,_,_,hq⟩
    have hf := far j (opp i) (hq ▸ (L.cut j).segment.walk.getVert_mem_support q)
    exact (not_lt_of_ge (hf.2.trans (hlevel (e j).1))) (ho _ i)

end CoulombR3.Section2
