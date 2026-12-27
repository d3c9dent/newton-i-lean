import Mathlib

/-!
# Branches of a tree

Basic definitions and lemmas for the components of `T - v`, used in the tree-splitting
argument of Section 2.7.
-/

open scoped BigOperators
open scoped Classical
open Set
open SimpleGraph

namespace CoulombR3
namespace Section2

variable {W : Type*} [Fintype W] [DecidableEq W]

noncomputable def treeBranch (T : SimpleGraph W) (v w : W) : Set W :=
  ((T.deleteIncidenceSet v).connectedComponentMk w).supp

lemma mem_treeBranch_iff (T : SimpleGraph W) (v w x : W) :
    x ∈ treeBranch T v w ↔ (T.deleteIncidenceSet v).Reachable w x := by
  classical
  rw [treeBranch, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

lemma treeBranch_self (T : SimpleGraph W) (v w : W) :
    w ∈ treeBranch T v w := by
  classical
  exact (mem_treeBranch_iff T v w w).mpr (SimpleGraph.Reachable.refl w)

lemma eq_of_reachable_of_forall_not_adj {G : SimpleGraph W} {v w : W}
    (hno : ∀ u, ¬ G.Adj v u) (hreach : G.Reachable v w) : w = v := by
  classical
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => rfl
  | cons hstep p ih =>
      exact (hno _ hstep).elim

lemma not_mem_treeBranch_of_adj (T : SimpleGraph W) {v w : W} (hvw : T.Adj v w) :
    v ∉ treeBranch T v w := by
  classical
  intro hv
  rw [mem_treeBranch_iff] at hv
  have hno : ∀ u, ¬ (T.deleteIncidenceSet v).Adj v u := by
    intro u
    simp [SimpleGraph.deleteIncidenceSet_adj]
  have hwv : w = v := eq_of_reachable_of_forall_not_adj hno hv.symm
  exact hvw.ne hwv.symm

noncomputable def walk_deleteIncidenceSet_of_not_mem_support {G : SimpleGraph W} {v : W} {u w : W}
    (p : G.Walk u w) (hv : v ∉ p.support) :
    (G.deleteIncidenceSet v).Walk u w := by
  classical
  induction p with
  | nil => exact Walk.nil
  | cons h p ih =>
      rename_i x y z
      have hx : x ≠ v := by
        intro hxv
        subst hxv
        exact hv (by simp)
      have hv' : v ∉ p.support := by
        intro hmem
        exact hv (by simp [hmem])
      have hy : y ≠ v := by
        intro hyv
        subst hyv
        exact hv' p.start_mem_support
      have hS : (G.deleteIncidenceSet v).Adj x y := by
        rw [SimpleGraph.deleteIncidenceSet_adj]
        exact ⟨h, hx, hy⟩
      exact Walk.cons hS (ih hv')

lemma card_connectedComponent_deleteIncidenceSet_of_isTree
    (T : SimpleGraph W) (hT : T.IsTree) (v : W) :
    Nat.card (T.deleteIncidenceSet v).ConnectedComponent = T.degree v + 1 := by
  classical
  let S := T.deleteIncidenceSet v
  have hSacyc : S.IsAcyclic := hT.isAcyclic.anti (SimpleGraph.deleteIncidenceSet_le T v)
  have hS := hSacyc.ncard_edgeSet_add_card_connectedComponent
  have hTcard : T.edgeSet.ncard + 1 = Nat.card W := by
    have h := hT.isAcyclic.ncard_edgeSet_add_card_connectedComponent
    have hc : Nat.card T.ConnectedComponent = 1 :=
      (SimpleGraph.card_connectedComponent_eq_one_iff).mpr hT.connected
    rw [hc] at h
    exact h
  have hSedge : S.edgeSet.ncard = T.edgeSet.ncard - T.degree v := by
    dsimp [S]
    rw [SimpleGraph.edgeSet_deleteIncidenceSet]
    rw [Set.ncard_sdiff (SimpleGraph.incidenceSet_subset T v)]
    rw [SimpleGraph.ncard_incidenceSet]
  have hdeg : T.degree v ≤ T.edgeSet.ncard := by
    rw [← SimpleGraph.ncard_incidenceSet]
    exact Set.ncard_le_ncard (SimpleGraph.incidenceSet_subset T v)
  rw [hSedge] at hS
  dsimp [S] at hS
  omega

lemma supp_connectedComponentMk_deleteIncidenceSet_of_isTree
    (T : SimpleGraph W) (hT : T.IsTree) (v : W) :
    ((T.deleteIncidenceSet v).connectedComponentMk v).supp = {v} := by
  classical
  let S := T.deleteIncidenceSet v
  ext x
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  constructor
  · intro h
    have hreach : S.Reachable x v := SimpleGraph.ConnectedComponent.eq.mp h
    have hno : ∀ u, ¬ S.Adj v u := by
      intro u
      simp [S, SimpleGraph.deleteIncidenceSet_adj]
    have hxv : x = v := eq_of_reachable_of_forall_not_adj hno hreach.symm
    exact hxv
  · intro h
    subst h
    simp

lemma exists_neighbor_of_component_deleteIncidenceSet
    (T : SimpleGraph W) (hT : T.IsTree) (v : W)
    (C : (T.deleteIncidenceSet v).ConnectedComponent)
    (hC : C ≠ (T.deleteIncidenceSet v).connectedComponentMk v) :
    ∃ w, T.Adj v w ∧ C = (T.deleteIncidenceSet v).connectedComponentMk w := by
  classical
  let S := T.deleteIncidenceSet v
  obtain ⟨x, hx⟩ := C.nonempty_supp
  have hxv : x ≠ v := by
    intro hxv
    have hx' : v ∈ C.supp := hxv ▸ hx
    have hEq : S.connectedComponentMk v = C :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff C v).mp hx'
    exact hC hEq.symm
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath v x
  obtain ⟨w, hvw, q, hqEq⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hxv.symm p
  have hpq : (Walk.cons hvw q).IsPath := by simpa [hqEq] using hp
  have hcons := (SimpleGraph.Walk.cons_isPath_iff hvw q).mp hpq
  have hvq : v ∉ q.support := hcons.2
  have hqS : S.Walk w x := walk_deleteIncidenceSet_of_not_mem_support q hvq
  have hSreach : S.Reachable w x := ⟨hqS⟩
  have hCw : S.connectedComponentMk x = C :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp hx
  have hwx : S.connectedComponentMk w = S.connectedComponentMk x :=
    SimpleGraph.ConnectedComponent.sound hSreach
  exact ⟨w, hvw, by rw [← hCw, ← hwx]⟩


lemma treeBranch_pairwise_disjoint_and_cover
    (T : SimpleGraph W) (hT : T.IsTree) (v : W) :
    (∀ ⦃w1 w2 : W⦄, T.Adj v w1 → T.Adj v w2 → w1 ≠ w2 →
      Disjoint (treeBranch T v w1) (treeBranch T v w2)) ∧
    (∀ x : W, x ≠ v → ∃ w : W, T.Adj v w ∧ x ∈ treeBranch T v w) := by
  classical
  let S := T.deleteIncidenceSet v
  let vcomp : S.ConnectedComponent := S.connectedComponentMk v
  let N := T.neighborFinset v
  have hcardTotal : Fintype.card S.ConnectedComponent = T.degree v + 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact card_connectedComponent_deleteIncidenceSet_of_isTree T hT v
  have hcardNonV : Fintype.card {C : S.ConnectedComponent // C ≠ vcomp} = T.degree v := by
    have h := Fintype.card_subtype_compl (fun C : S.ConnectedComponent => C = vcomp)
    rw [h]
    have h1 : Fintype.card {C : S.ConnectedComponent // C = vcomp} = 1 := by
      simp
    rw [h1, hcardTotal]
    omega
  have hcardN : Fintype.card N = T.degree v := by
    rw [Fintype.card_coe]
    simpa [N] using (SimpleGraph.card_neighborFinset_eq_degree (G := T) (v := v))
  let f : N → {C : S.ConnectedComponent // C ≠ vcomp} := fun w =>
    ⟨S.connectedComponentMk w.1, by
      have hw : T.Adj v w.1 := (T.mem_neighborFinset v w.1).mp w.2
      have hvnot : v ∉ treeBranch T v w.1 := not_mem_treeBranch_of_adj T hw
      intro hEq
      have hvmem : v ∈ (S.connectedComponentMk w.1).supp := by
        rw [hEq]
        exact (SimpleGraph.ConnectedComponent.mem_supp_iff vcomp v).mpr rfl
      exact hvnot hvmem⟩
  have hf_surj : Function.Surjective f := by
    intro C
    obtain ⟨w, hvw, hCeq⟩ :=
      exists_neighbor_of_component_deleteIncidenceSet T hT v C.1 C.2
    refine ⟨⟨w, (T.mem_neighborFinset v w).mpr hvw⟩, ?_⟩
    apply Subtype.ext
    exact hCeq.symm
  have hcardEq : Fintype.card N = Fintype.card {C : S.ConnectedComponent // C ≠ vcomp} := by
    rw [hcardN, hcardNonV]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hcardEq⟩
  have hinj : Function.Injective f := hbij.1
  constructor
  · intro w1 w2 hw1 hw2 hne
    have hn1 : (⟨w1, (T.mem_neighborFinset v w1).mpr hw1⟩ : N) ≠
        ⟨w2, (T.mem_neighborFinset v w2).mpr hw2⟩ := by
      intro h
      exact hne (congrArg Subtype.val h)
    have hcompNe : S.connectedComponentMk w1 ≠ S.connectedComponentMk w2 := by
      intro hEq
      apply hn1
      apply hinj
      apply Subtype.ext
      exact hEq
    have hdisj := (SimpleGraph.pairwise_disjoint_supp_connectedComponent S) hcompNe
    simpa [treeBranch, S] using hdisj
  · intro x hxv
    let C : S.ConnectedComponent := S.connectedComponentMk x
    have hCne : C ≠ vcomp := by
      intro hEq
      have hxsupp : x ∈ C.supp := by simp [C, S]
      have hxsupp' : x ∈ vcomp.supp := by simpa [hEq] using hxsupp
      have hvsupp : vcomp.supp = {v} := by
        simpa [vcomp, S] using supp_connectedComponentMk_deleteIncidenceSet_of_isTree T hT v
      have hxeq : x = v := by
        have : x ∈ ({v} : Set W) := by simpa [hvsupp] using hxsupp'
        exact this
      exact hxv hxeq
    obtain ⟨w, hvw, hCw⟩ :=
      exists_neighbor_of_component_deleteIncidenceSet T hT v C hCne
    refine ⟨w, hvw, ?_⟩
    rw [treeBranch]
    rw [show (T.deleteIncidenceSet v).connectedComponentMk w = C from hCw.symm]
    simp [C, S]



lemma treeBranch_eq_edgeCutSide (T : SimpleGraph W) (hT : T.IsTree) {v w : W}
    (hvw : T.Adj v w) :
    treeBranch T v w = ((T.deleteEdges {s(v, w)}).connectedComponentMk w).supp := by
  classical
  let G1 := T.deleteEdges {s(v, w)}
  have hbridge : T.IsBridge s(v, w) :=
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) hvw
  have hnotreach : ¬ G1.Reachable v w := SimpleGraph.isBridge_iff.mp hbridge
  have hdel_le : T.deleteIncidenceSet v ≤ G1 := by
    intro a b hab
    rw [SimpleGraph.deleteIncidenceSet_adj] at hab
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hab.1, ?_⟩
    intro hEq
    have hEq' : s(a, b) = s(v, w) := Set.mem_singleton_iff.mp hEq
    rw [Sym2.eq_iff] at hEq'
    rcases hEq' with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hab.2.1 rfl
    · exact hab.2.2 rfl
  apply Set.Subset.antisymm
  · intro x hx
    have hreach : (T.deleteIncidenceSet v).Reachable w x :=
      (mem_treeBranch_iff T v w x).mp hx
    have hreach' : G1.Reachable w x := (SimpleGraph.Reachable.mono hdel_le) hreach
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff
      (G1.connectedComponentMk w) x).mpr (SimpleGraph.ConnectedComponent.sound hreach' |>.symm)
  · intro x hx
    have hmem : x ∈ (G1.connectedComponentMk w).supp := hx
    have hreach : G1.Reachable w x := by
      have hEqc : G1.connectedComponentMk x = G1.connectedComponentMk w :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff (G1.connectedComponentMk w) x).mp hmem
      exact SimpleGraph.ConnectedComponent.eq.mp hEqc.symm
    obtain ⟨p⟩ := hreach
    by_cases hv : v ∈ p.support
    · have hwalk : G1.Walk w v := p.takeUntil v hv
      have hreachwv : G1.Reachable w v := ⟨hwalk⟩
      exact (hnotreach hreachwv.symm).elim
    · let q : T.Walk w x := p.mapLe (SimpleGraph.deleteEdges_le {s(v, w)})
      have hq : v ∉ q.support := by
        rw [SimpleGraph.Walk.support_mapLe_eq_support]
        exact hv
      have hwalk : (T.deleteIncidenceSet v).Walk w x :=
        walk_deleteIncidenceSet_of_not_mem_support q hq
      exact (mem_treeBranch_iff T v w x).mpr ⟨hwalk⟩


lemma treeBranch_adj_disjoint_and_union (T : SimpleGraph W) (hT : T.IsTree) {v w : W}
    (hvw : T.Adj v w) :
    Disjoint (treeBranch T v w) (treeBranch T w v) ∧
      treeBranch T v w ∪ treeBranch T w v = Set.univ := by
  classical
  let G1 := T.deleteEdges {s(v, w)}
  let cw : G1.ConnectedComponent := G1.connectedComponentMk w
  let cv : G1.ConnectedComponent := G1.connectedComponentMk v
  have hbridge : T.IsBridge s(v, w) :=
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) hvw
  have hnotreach : ¬ G1.Reachable v w := SimpleGraph.isBridge_iff.mp hbridge
  have hcw_ne : cw ≠ cv := by
    intro hEq
    have hreach : G1.Reachable w v := SimpleGraph.ConnectedComponent.eq.mp hEq
    exact hnotreach hreach.symm
  have hG1acyc : G1.IsAcyclic := hT.isAcyclic.anti (SimpleGraph.deleteEdges_le _)
  have hTcard : T.edgeSet.ncard + 1 = Nat.card W := by
    have h := hT.isAcyclic.ncard_edgeSet_add_card_connectedComponent
    have hc : Nat.card T.ConnectedComponent = 1 :=
      (SimpleGraph.card_connectedComponent_eq_one_iff).mpr hT.connected
    rw [hc] at h
    exact h
  have heT : s(v, w) ∈ T.edgeSet := (SimpleGraph.mem_edgeSet T).mpr hvw
  have hTpos : 0 < T.edgeSet.ncard := (Set.ncard_pos (s := T.edgeSet)).mpr ⟨s(v, w), heT⟩
  have hG1edge : G1.edgeSet = T.edgeSet \ {s(v, w)} := by
    dsimp [G1]
    rw [SimpleGraph.edgeSet_deleteEdges]
  have hG1edges : G1.edgeSet.ncard = T.edgeSet.ncard - 1 := by
    rw [hG1edge, Set.ncard_sdiff (Set.singleton_subset_iff.mpr heT), Set.ncard_singleton]
  have hG1acycId := hG1acyc.ncard_edgeSet_add_card_connectedComponent
  rw [hG1edges] at hG1acycId
  have hG1card : Nat.card G1.ConnectedComponent = 2 := by
    omega
  have hcomponents : ({cw, cv} : Set G1.ConnectedComponent) = Set.univ := by
    rw [Set.eq_univ_iff_ncard]
    rw [Set.ncard_pair hcw_ne, hG1card]
  have hcover : cw.supp ∪ cv.supp = Set.univ := by
    ext x
    constructor
    · intro _; simp
    · intro _
      have hxall : x ∈ ⋃ c : G1.ConnectedComponent, c.supp := by
        rw [SimpleGraph.iUnion_connectedComponentSupp]
        exact Set.mem_univ x
      rw [Set.mem_iUnion] at hxall
      obtain ⟨c, hcx⟩ := hxall
      have hc : c = cw ∨ c = cv := by
        have hmem : c ∈ ({cw, cv} : Set G1.ConnectedComponent) := by
          rw [hcomponents]
          exact Set.mem_univ c
        simpa using hmem
      rcases hc with rfl | rfl
      · exact Or.inl hcx
      · exact Or.inr hcx
  have hdisj : Disjoint cw.supp cv.supp := by
    have h := SimpleGraph.pairwise_disjoint_supp_connectedComponent G1
    exact h hcw_ne
  have htree_w : treeBranch T v w = cw.supp := by
    simpa [G1, cw] using treeBranch_eq_edgeCutSide T hT hvw
  have htree_v : treeBranch T w v = cv.supp := by
    have h := treeBranch_eq_edgeCutSide T hT hvw.symm
    rw [Sym2.eq_swap] at h
    simpa [G1, cv] using h
  constructor
  · simpa [htree_w, htree_v] using hdisj
  · simpa [htree_w, htree_v] using hcover



noncomputable def branchSet (T : SimpleGraph W) (v : W) (U : Finset W) : Set W :=
  {v} ∪ ⋃ w ∈ U, treeBranch T v w

lemma branchSet_connected_induce (T : SimpleGraph W) (hT : T.IsTree)
    (v : W) (U : Finset W) (hU : U ⊆ T.neighborFinset v) :
    (T.induce (branchSet T v U)).Connected := by
  classical
  let S := branchSet T v U
  have hvS : v ∈ S := by simp [S, branchSet]
  have hwalk : ∀ x, x ∈ S → ∃ p : T.Walk v x, ∀ y ∈ p.support, y ∈ S := by
    intro x hx
    rcases (by simpa [S, branchSet] using hx : x = v ∨ ∃ w ∈ U, x ∈ treeBranch T v w) with rfl | ⟨w, hwU, hxw⟩
    · exact ⟨Walk.nil, by simp [hvS]⟩
    · have hvw : T.Adj v w := (T.mem_neighborFinset v w).mp (hU hwU)
      have hreach : (T.deleteIncidenceSet v).Reachable w x :=
        (mem_treeBranch_iff T v w x).mp hxw
      obtain ⟨p⟩ := hreach
      let q : T.Walk w x := p.mapLe (SimpleGraph.deleteIncidenceSet_le T v)
      refine ⟨Walk.cons hvw q, ?_⟩
      intro y hy
      simp only [Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hvS
      · have hyq : y ∈ q.support := hy
        have hyp : y ∈ p.support := by
          simpa [q] using hyq
        have hybranch : y ∈ treeBranch T v w := by
          have hreach_y : (T.deleteIncidenceSet v).Reachable w y :=
            Walk.reachable_of_mem_support p.start_mem_support hyp
          exact (mem_treeBranch_iff T v w y).mpr hreach_y
        simp only [S, branchSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
        exact Or.inr ⟨w, hwU, hybranch⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨v, hvS⟩, ?_⟩
  intro x
  obtain ⟨p, hp⟩ := hwalk x.1 x.2
  let q := p.induce S hp
  exact ⟨q.copy (Subtype.ext rfl) (Subtype.ext rfl)⟩


lemma branchSet_union_compl (T : SimpleGraph W) (hT : T.IsTree) (v : W)
    (U : Finset W) (hU : U ⊆ T.neighborFinset v) :
    branchSet T v U ∪ branchSet T v (T.neighborFinset v \ U) = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : x = v
  · subst hx
    exact Or.inl (by simp [branchSet])
  · obtain ⟨w, hvw, hxw⟩ := (treeBranch_pairwise_disjoint_and_cover T hT v).2 x hx
    have hwN : w ∈ T.neighborFinset v := (T.mem_neighborFinset v w).mpr hvw
    by_cases hwU : w ∈ U
    · apply Or.inl
      simp only [branchSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
      exact Or.inr ⟨w, hwU, hxw⟩
    · apply Or.inr
      simp only [branchSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
      exact Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hwN, hwU⟩, hxw⟩

lemma branchSet_inter_compl (T : SimpleGraph W) (hT : T.IsTree) (v : W)
    (U : Finset W) (hU : U ⊆ T.neighborFinset v) :
    branchSet T v U ∩ branchSet T v (T.neighborFinset v \ U) = {v} := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    rcases hx with ⟨hx1, hx2⟩
    by_contra hxv
    rcases (by simpa [branchSet] using hx1 : x = v ∨ ∃ w ∈ U, x ∈ treeBranch T v w) with h | ⟨w1, hw1U, hx1w⟩
    · exact hxv h
    · rcases (by simpa [branchSet] using hx2 : x = v ∨ ∃ w ∈ T.neighborFinset v \ U, x ∈ treeBranch T v w) with h | ⟨w2, hw2NU, hx2w⟩
      · exact hxv h
      · have hw1N : w1 ∈ T.neighborFinset v := hU hw1U
        have hw2N : w2 ∈ T.neighborFinset v := (Finset.mem_sdiff.mp hw2NU).1
        have hw2notU : w2 ∉ U := (Finset.mem_sdiff.mp hw2NU).2
        have hne : w1 ≠ w2 := by
          intro h
          subst h
          exact hw2notU hw1U
        have hvw1 : T.Adj v w1 := (T.mem_neighborFinset v w1).mp hw1N
        have hvw2 : T.Adj v w2 := (T.mem_neighborFinset v w2).mp hw2N
        have hdisj := (treeBranch_pairwise_disjoint_and_cover T hT v).1 hvw1 hvw2 hne
        exact Set.disjoint_left.mp hdisj hx1w hx2w
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨by simp [branchSet], by simp [branchSet]⟩


end Section2
end CoulombR3
