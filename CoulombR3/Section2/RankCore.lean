import CoulombR3.Section2.WeightedGraph
import CoulombR3.Section2.Induced
import CoulombR3.Section2.TreeBranches

/-!
# Graph decomposition and rank estimates for Section 2.7

The uniform propagation theorem is assembled in `RankProjection.lean`.
-/

open scoped BigOperators
open scoped Classical
open Set

namespace CoulombR3
namespace Section2

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The cycle rank `k(H) - |V(H)| + 1` of a stamped subgraph. -/
noncomputable def cycleRank (H : StampedSubgraph G S) : ℕ :=
  edgeCount H + 1 - vertexCount H

lemma stampedRank_eq_cycleRank_add (F : Finset (Sym2 V))
    (H : ConnStampedSubgraph G S) :
    stampedRank F (H : StampedSubgraph G S) =
      cycleRank (H : StampedSubgraph G S) +
        distinguishedCount F (H : StampedSubgraph G S) := by
  have hv := vertexCount_le_edgeCount_add_one H
  unfold stampedRank cycleRank
  omega

lemma penalizedWeight_nonneg {lam0 : ℝ} {W : ConnStampedSubgraph G S → ℝ}
    (hW : ∀ H, 0 ≤ W H) (H : ConnStampedSubgraph G S) :
    0 ≤ penalizedWeight (G := G) (S := S) lam0 W H := by
  unfold penalizedWeight
  exact mul_nonneg (Real.exp_nonneg _) (hW H)

lemma rankSum_nonneg (F : Finset (Sym2 V)) {W : ConnStampedSubgraph G S → ℝ}
    (hW : ∀ H, 0 ≤ W H) (j : ℕ) :
    0 ≤ rankSum F W j := by
  classical
  unfold rankSum
  apply Finset.sum_nonneg
  intro H _
  split_ifs
  · exact hW H
  · exact le_rfl

/-- A finite set of masses below `t` with total at least `t` has a subset with total in
`[t, 2t]`. -/
lemma exists_subset_mass_between {β : Type*} [DecidableEq β] (m : β → ℝ) {t : ℝ}
    (ht : 0 < t) :
    ∀ S : Finset β, (∀ x ∈ S, 0 ≤ m x) → (∀ x ∈ S, m x < t) →
      t ≤ ∑ x ∈ S, m x → ∃ U ⊆ S, t ≤ ∑ x ∈ U, m x ∧ ∑ x ∈ U, m x ≤ 2 * t := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro hnonneg hlt hsum
    simp at hsum
    linarith
  | insert a S ha ih =>
    intro hnonneg hlt hsum
    have ha_lt : m a < t := hlt a (Finset.mem_insert_self a S)
    have hS_nonneg : ∀ x ∈ S, 0 ≤ m x := fun x hx => hnonneg x (Finset.mem_insert_of_mem hx)
    have hS_lt : ∀ x ∈ S, m x < t := fun x hx => hlt x (Finset.mem_insert_of_mem hx)
    by_cases h : t ≤ ∑ x ∈ S, m x
    · obtain ⟨U, hUS, hU1, hU2⟩ := ih hS_nonneg hS_lt h
      exact ⟨U, Finset.Subset.trans hUS (Finset.subset_insert a S), hU1, hU2⟩
    · have hleS : ∑ x ∈ S, m x ≤ t := le_of_not_ge h
      have hsum_ins : t ≤ m a + ∑ x ∈ S, m x := by simpa [Finset.sum_insert ha] using hsum
      have hle : m a + ∑ x ∈ S, m x ≤ 2 * t := by linarith
      refine ⟨insert a S, Finset.Subset.refl _, ?_, ?_⟩
      · simpa [Finset.sum_insert ha] using hsum_ins
      · simpa [Finset.sum_insert ha] using hle

/-- Given nonnegative branch masses each at most `3t` and total at least `4t`, one can select
branches of total in `[t, 3t]` while leaving at least `t`. -/
lemma exists_branch_subset {β : Type*} [DecidableEq β] (S : Finset β) (m : β → ℝ) {t : ℝ}
    (ht : 0 < t) (hnonneg : ∀ x ∈ S, 0 ≤ m x)
    (hsum : 4 * t ≤ ∑ x ∈ S, m x) (hle : ∀ x ∈ S, m x ≤ 3 * t) :
    ∃ U ⊆ S, t ≤ ∑ x ∈ U, m x ∧ ∑ x ∈ U, m x ≤ 3 * t ∧
      t ≤ ∑ x ∈ S \ U, m x := by
  by_cases hbig : ∃ x ∈ S, t ≤ m x
  · rcases hbig with ⟨x, hxS, hx⟩
    refine ⟨{x}, ?_, ?_, ?_, ?_⟩
    · exact Finset.singleton_subset_iff.mpr hxS
    · simpa using hx
    · simpa using hle x hxS
    · have hsub : ({x} : Finset β) ⊆ S := Finset.singleton_subset_iff.mpr hxS
      have hsdiff := Finset.sum_sdiff (s₁ := ({x} : Finset β)) (s₂ := S) hsub (f := m)
      have hsumx : ∑ y ∈ ({x} : Finset β), m y = m x := by simp
      have hmx_le : m x ≤ 3 * t := hle x hxS
      linarith [hsdiff, hsumx, hsum, hmx_le]
  · have hlt : ∀ x ∈ S, m x < t := by
      intro x hx
      exact lt_of_not_ge (fun hx' => hbig ⟨x, hx, hx'⟩)
    have hsum_t : t ≤ ∑ x ∈ S, m x := by linarith
    obtain ⟨U, hUS, hU1, hU2⟩ := exists_subset_mass_between m ht S hnonneg hlt hsum_t
    refine ⟨U, hUS, hU1, ?_, ?_⟩
    · linarith
    · have hsdiff := Finset.sum_sdiff (s₁ := U) (s₂ := S) hUS (f := m)
      linarith [hsdiff, hsum, hU2]

lemma tree_no_all_outgoing (n : ℕ) :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (T : SimpleGraph α) [DecidableRel T.Adj],
      Fintype.card α = n → T.IsTree →
      ∀ (m : α → α → ℝ) (t : ℝ),
        (∀ v w, T.Adj v w → m v w + m w v ≤ 6 * t) →
        ¬ (∀ v, ∃ w, T.Adj v w ∧ 3 * t < m v w) := by
  classical
  induction n with
  | zero =>
      intro α _ _ T _ hcard hT m t h6 hall
      haveI : Nonempty α := hT.connected.nonempty
      have hpos : 0 < Fintype.card α := Fintype.card_pos
      omega
  | succ n ih =>
      intro α _ _ T _ hcard hT m t h6 hall
      by_cases hn : n = 0
      · subst n
        obtain ⟨v0⟩ := hT.connected.nonempty
        obtain ⟨w, hvw, _⟩ := hall v0
        haveI : Subsingleton α := by
          rw [← Fintype.card_le_one_iff_subsingleton]
          omega
        have hsame : v0 = w := Subsingleton.elim v0 w
        exact T.irrefl (hsame ▸ hvw)
      · haveI : Nontrivial α := by
          rw [← Fintype.one_lt_card_iff_nontrivial]
          omega
        obtain ⟨ℓ, hℓdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
        have hℓv : ∃! u, T.Adj ℓ u :=
          (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := T) (v := ℓ)).mp hℓdeg
        obtain ⟨u, hℓu, huniq⟩ := hℓv
        obtain ⟨wℓ, hℓwℓ, hℓarrow⟩ := hall ℓ
        have hwℓ : wℓ = u := huniq wℓ hℓwℓ
        have hℓu_arrow : 3 * t < m ℓ u := by simpa [hwℓ] using hℓarrow
        have huℓ_le : m u ℓ ≤ 3 * t := by
          have hsum := h6 ℓ u hℓu
          linarith
        let s : Set α := {ℓ}ᶜ
        let T' := T.induce s
        have hT' : T'.IsTree := by
          refine ⟨?_, ?_⟩
          · exact hT.connected.induce_compl_singleton_of_degree_eq_one hℓdeg
          · exact hT.isAcyclic.induce s
        have hcard' : Fintype.card {x // x ∈ s} = n := by
          have h1 : Fintype.card {x // x ≠ ℓ} = n := by
            rw [Fintype.card_subtype_compl (fun x : α => x = ℓ)]
            simp
            omega
          simpa [s, Set.mem_compl_iff] using h1
        let m' : {x // x ∈ s} → {x // x ∈ s} → ℝ := fun v w => m v.1 w.1
        have h6' : ∀ v w : {x // x ∈ s}, T'.Adj v w → m' v w + m' w v ≤ 6 * t := by
          intro v w hvw
          exact h6 v.1 w.1 hvw
        have hall' : ∀ v : {x // x ∈ s}, ∃ w : {x // x ∈ s},
            T'.Adj v w ∧ 3 * t < m' v w := by
          intro v
          obtain ⟨w, hvw, hvwarrow⟩ := hall v.1
          have hw_ne : w ≠ ℓ := by
            intro hwℓ
            have hvwℓ : T.Adj v.1 ℓ := by simpa [hwℓ] using hvw
            have hv_eq_u : v.1 = u := huniq v.1 hvwℓ.symm
            have : 3 * t < m u ℓ := by simpa [hv_eq_u, hwℓ] using hvwarrow
            linarith
          refine ⟨⟨w, ?_⟩, ?_, ?_⟩
          · simp [s, hw_ne]
          · exact hvw
          · simpa [m'] using hvwarrow
        exact ih T' hcard' hT' m' t h6' hall'


lemma exists_vertex_all_branches_le_of_tree {α : Type*} [Fintype α] [DecidableEq α]
    (T : SimpleGraph α) [DecidableRel T.Adj] (hT : T.IsTree) (m : α → α → ℝ) (t : ℝ)
    (h6 : ∀ v w, T.Adj v w → m v w + m w v ≤ 6 * t) :
    ∃ v, ∀ w, T.Adj v w → m v w ≤ 3 * t := by
  classical
  by_contra h
  push_neg at h
  exact tree_no_all_outgoing (Fintype.card α) T rfl hT m t h6 h

lemma tree_branch_splitting {α : Type*} [Fintype α] [DecidableEq α]
    (T : SimpleGraph α) [DecidableRel T.Adj] (m : α → α → ℝ) {t : ℝ} (ht : 0 < t)
    (hT : T.IsTree)
    (hnonneg : ∀ v w, T.Adj v w → 0 ≤ m v w)
    (h4 : ∀ v, 4 * t ≤ ∑ w ∈ T.neighborFinset v, m v w)
    (h6 : ∀ v w, T.Adj v w → m v w + m w v ≤ 6 * t) :
    ∃ (v : α) (U : Finset α),
      U ⊆ T.neighborFinset v ∧
      t ≤ ∑ w ∈ U, m v w ∧
      ∑ w ∈ U, m v w ≤ 3 * t ∧
      t ≤ ∑ w ∈ T.neighborFinset v \ U, m v w := by
  obtain ⟨v, hv⟩ := exists_vertex_all_branches_le_of_tree T hT m t h6
  obtain ⟨U, hUS, hU1, hU2, hU3⟩ :=
    exists_branch_subset (T.neighborFinset v) (fun w => m v w) ht
      (by
        intro w hw
        exact hnonneg v w ((T.mem_neighborFinset v w).mp hw))
      (h4 v)
      (by
        intro w hw
        exact hv w ((T.mem_neighborFinset v w).mp hw))
  exact ⟨v, U, hUS, hU1, hU2, hU3⟩

noncomputable def bridgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e => G.IsBridge e)

lemma reachable_eq_of_le_of_adj_reachable {H G : SimpleGraph V} (hle : H ≤ G)
    (hadj : ∀ ⦃u v⦄, G.Adj u v → H.Reachable u v) :
    H.Reachable = G.Reachable := by
  funext u v
  apply propext
  constructor
  · intro h
    exact (SimpleGraph.Reachable.mono hle) h
  · intro h
    obtain ⟨p⟩ := h
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hp p ih => exact (hadj hp).trans ih

theorem card_connectedComponent_deleteEdges_bridgeFinset
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.card (G.deleteEdges ((bridgeFinset G : Finset (Sym2 V)) : Set (Sym2 V))).ConnectedComponent
      = Nat.card G.ConnectedComponent + (bridgeFinset G).card := by
  classical
  let B := bridgeFinset G
  let K := G.deleteEdges (B : Set (Sym2 V))
  have hKG : K ≤ G := by
    dsimp [K]
    exact SimpleGraph.deleteEdges_le _
  obtain ⟨F, hFK, hFac, hFReach⟩ := K.exists_isAcyclic_reachable_eq_le
  have hFG : F ≤ G := hFK.trans hKG
  obtain ⟨T, hFT, hTG, hTac, hTReach⟩ :=
    G.exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic hFG hFac
  have hBsubT : (B : Set (Sym2 V)) ⊆ T.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have heB : s(u, v) ∈ B := by simpa using he
      obtain ⟨heGfib, hbridge⟩ := Finset.mem_filter.mp heB
      have heG : s(u, v) ∈ G.edgeSet := (SimpleGraph.mem_edgeFinset.mp heGfib)
      have hnotreach : ¬ (G.deleteEdges {s(u, v)}).Reachable u v := hbridge
      by_contra heT
      have hadj : G.Adj u v := (SimpleGraph.mem_edgeSet G).mp heG
      have hGreach : G.Reachable u v := hadj.reachable
      have hTreach : T.Reachable u v := by
        rw [hTReach]
        exact hGreach
      have hTdel : T ≤ G.deleteEdges {s(u, v)} := by
        intro x y hxy
        have hxyT : s(x, y) ∈ T.edgeSet := (SimpleGraph.mem_edgeSet T).mpr hxy
        have hne : s(x, y) ≠ s(u, v) := by
          intro hEq
          exact heT (hEq ▸ hxyT)
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hTG hxy, by simpa [hne]⟩
      exact hnotreach ((SimpleGraph.Reachable.mono hTdel) hTreach)
  let H := F ⊔ SimpleGraph.fromEdgeSet (B : Set (Sym2 V))
  have hHT : H ≤ T := by
    apply sup_le
    · exact hFT
    · rw [SimpleGraph.fromEdgeSet_le]
      exact Set.sdiff_subset.trans hBsubT
  have hHac : H.IsAcyclic := hTac.anti hHT
  have hBsubG : (B : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    have heB : e ∈ B := by simpa using he
    exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp heB).1
  have hHReach : H.Reachable = G.Reachable := by
    apply reachable_eq_of_le_of_adj_reachable
    · apply sup_le
      · exact hFG
      · rw [SimpleGraph.fromEdgeSet_le]
        exact Set.sdiff_subset.trans hBsubG
    · intro u v huv
      by_cases heB : s(u, v) ∈ B
      · have hHadj : H.Adj u v := by
          have hle : SimpleGraph.fromEdgeSet (B : Set (Sym2 V)) ≤ H := le_sup_right
          have hfrom : (SimpleGraph.fromEdgeSet (B : Set (Sym2 V))).Adj u v := by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨heB, huv.ne⟩
          exact hle hfrom
        exact hHadj.reachable
      · have heK : s(u, v) ∈ K.edgeSet := by
          dsimp [K]
          rw [SimpleGraph.edgeSet_deleteEdges]
          exact ⟨(SimpleGraph.mem_edgeSet G).mpr huv, by simpa using heB⟩
        have hKreach : K.Reachable u v := ((SimpleGraph.mem_edgeSet K).mp heK).reachable
        have hFreach : F.Reachable u v := by
          rw [hFReach]
          exact hKreach
        exact (SimpleGraph.Reachable.mono (le_sup_left : F ≤ H)) hFreach
  have hBdiff : (B : Set (Sym2 V)) \ Sym2.diagSet = (B : Set (Sym2 V)) := by
    rw [Set.diff_eq]
    ext e
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq, and_iff_left_iff_imp]
    intro heB
    have heG : e ∈ G.edgeSet := hBsubG heB
    exact SimpleGraph.not_isDiag_of_mem_edgeSet G heG
  have hHedge : H.edgeSet = F.edgeSet ∪ (B : Set (Sym2 V)) := by
    dsimp [H]
    rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet, hBdiff]
  have hdisj : Disjoint F.edgeSet (B : Set (Sym2 V)) := by
    rw [Set.disjoint_left]
    intro e heF heB
    have heK : e ∈ K.edgeSet := (SimpleGraph.edgeSet_mono hFK) heF
    dsimp [K] at heK
    rw [SimpleGraph.edgeSet_deleteEdges] at heK
    exact heK.2 heB
  have hHncard : H.edgeSet.ncard = F.edgeSet.ncard + B.card := by
    rw [hHedge, Set.ncard_union_eq hdisj, Set.ncard_coe_finset]
  have hFcount : F.edgeSet.ncard + Nat.card F.ConnectedComponent = Nat.card V :=
    hFac.ncard_edgeSet_add_card_connectedComponent
  have hHcount : H.edgeSet.ncard + Nat.card H.ConnectedComponent = Nat.card V :=
    hHac.ncard_edgeSet_add_card_connectedComponent
  have hcompFK : Nat.card F.ConnectedComponent = Nat.card K.ConnectedComponent := by
    congr 1
    rw [SimpleGraph.ConnectedComponent, SimpleGraph.ConnectedComponent, hFReach]
  have hcompHG : Nat.card H.ConnectedComponent = Nat.card G.ConnectedComponent := by
    congr 1
    rw [SimpleGraph.ConnectedComponent, SimpleGraph.ConnectedComponent, hHReach]
  have h1 : F.edgeSet.ncard + Nat.card K.ConnectedComponent = Nat.card V := by
    rw [← hcompFK]
    exact hFcount
  have h2 : F.edgeSet.ncard + B.card + Nat.card G.ConnectedComponent = Nat.card V := by
    have h2' : H.edgeSet.ncard + Nat.card G.ConnectedComponent = Nat.card V := by
      rw [← hcompHG]
      exact hHcount
    simpa [hHncard, add_assoc] using h2' 
  have hKc : Nat.card K.ConnectedComponent = Nat.card G.ConnectedComponent + B.card := by
    omega
  simpa [K] using hKc

noncomputable def blockGraph (H : StampedSubgraph G S) : SimpleGraph H.sub.verts := by
  classical
  exact H.sub.coe.deleteEdges
    ((bridgeFinset H.sub.coe : Finset (Sym2 H.sub.verts)) : Set (Sym2 H.sub.verts))

lemma edgeCount_eq_coe_edgeSet_ncard (H : StampedSubgraph G S) :
    edgeCount H = H.sub.coe.edgeSet.ncard := by
  classical
  rw [edgeCount]
  have himg := SimpleGraph.Subgraph.image_coe_edgeSet_coe H.sub
  rw [← himg]
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

set_option maxHeartbeats 400000 in
lemma cycleRank_eq_sum_blockCycleRank (H : ConnStampedSubgraph G S) :
    cycleRank (H : StampedSubgraph G S) =
      ∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        ((C.toSimpleGraph).edgeSet.ncard + 1 - Nat.card C) := by
  classical
  let G0 : SimpleGraph H.1.sub.verts := H.1.sub.coe
  let B : Finset (Sym2 H.1.sub.verts) := bridgeFinset G0
  have hblock : blockGraph (H : StampedSubgraph G S) = G0.deleteEdges (B : Set (Sym2 H.1.sub.verts)) := rfl
  have hconn0 : G0.Connected := by
    dsimp [G0]
    have hsubconn : H.1.sub.Connected := H.2
    exact (hsubconn : H.1.sub.coe.Connected)
  have hc0 : Nat.card G0.ConnectedComponent = 1 :=
    (SimpleGraph.card_connectedComponent_eq_one_iff).mpr hconn0
  have hbridge := card_connectedComponent_deleteEdges_bridgeFinset G0
  have hcK : Nat.card (blockGraph (H : StampedSubgraph G S)).ConnectedComponent = 1 + B.card := by
    rw [hblock]
    rw [hbridge, hc0]
  have hBsub : (B : Set (Sym2 H.1.sub.verts)) ⊆ G0.edgeSet := by
    intro e he
    have heB : e ∈ B := by simpa using he
    exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp heB).1
  have hKedge : (blockGraph (H : StampedSubgraph G S)).edgeSet =
      G0.edgeSet \ (B : Set (Sym2 H.1.sub.verts)) := by
    rw [hblock]
    rw [SimpleGraph.edgeSet_deleteEdges]
  have hcardK : (blockGraph (H : StampedSubgraph G S)).edgeSet.ncard =
      edgeCount (H : StampedSubgraph G S) - B.card := by
    rw [hKedge, Set.ncard_sdiff hBsub, Set.ncard_coe_finset]
    rw [show G0.edgeSet.ncard = edgeCount (H : StampedSubgraph G S) from by
      dsimp [G0]
      exact (edgeCount_eq_coe_edgeSet_ncard (H : StampedSubgraph G S)).symm]
  have hBle : B.card ≤ edgeCount (H : StampedSubgraph G S) := by
    have hBcard : B.card = (B : Set (Sym2 H.1.sub.verts)).ncard := by
      simp
    rw [hBcard]
    calc
      (B : Set (Sym2 H.1.sub.verts)).ncard ≤ G0.edgeSet.ncard :=
        Set.ncard_le_ncard hBsub
      _ = edgeCount (H : StampedSubgraph G S) := by
        dsimp [G0]
        exact (edgeCount_eq_coe_edgeSet_ncard (H : StampedSubgraph G S)).symm
  have hleC : ∀ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
      Nat.card C ≤ (C.toSimpleGraph).edgeSet.ncard + 1 := by
    intro C
    have h := (SimpleGraph.ConnectedComponent.connected_toSimpleGraph C).card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_coe_set_eq] at h
  have hsumDiff :
      (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        ((C.toSimpleGraph).edgeSet.ncard + 1 - Nat.card C))
        = (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
            ((C.toSimpleGraph).edgeSet.ncard + 1))
          - ∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent, Nat.card C := by
    apply Finset.sum_tsub_distrib
    intro C _
    exact hleC C
  have hsumEplus :
      (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        ((C.toSimpleGraph).edgeSet.ncard + 1))
        = (blockGraph (H : StampedSubgraph G S)).edgeSet.ncard +
            Nat.card (blockGraph (H : StampedSubgraph G S)).ConnectedComponent := by
    rw [Finset.sum_add_distrib]
    have hE := SimpleGraph.sum_connectedComponent_ncard_edgeSet (blockGraph (H : StampedSubgraph G S))
    have h1 : (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent, (1 : ℕ)) =
        Nat.card (blockGraph (H : StampedSubgraph G S)).ConnectedComponent := by
      rw [Nat.card_eq_fintype_card]
      simp
    rw [hE, h1]
  have hsumV :
      (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent, Nat.card C)
        = Nat.card H.1.sub.verts := by
    have h := SimpleGraph.sum_connectedComponent_ncard_supp (blockGraph (H : StampedSubgraph G S))
    simpa [SimpleGraph.ConnectedComponent.ncard_supp] using h
  have hstmt :
      (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        ((C.toSimpleGraph).edgeSet.ncard + 1 - Nat.card C))
        = cycleRank (H : StampedSubgraph G S) := by
    rw [hsumDiff, hsumEplus, hcardK, hcK, hsumV, ← vertexCount_eq_natCard (H : StampedSubgraph G S)]
    rw [cycleRank]
    omega
  exact hstmt.symm


section Components

variable {W : Type*} [Fintype W] [DecidableEq W]

noncomputable def edgeComponent (G : SimpleGraph W) (e : Sym2 W) : G.ConnectedComponent :=
  G.connectedComponentMk e.out.1

lemma edgeComponent_map (G : SimpleGraph W) (C : G.ConnectedComponent) (e : Sym2 C) :
    edgeComponent G (Sym2.map (fun x : C => (x : W)) e) = C := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
      dsimp [edgeComponent]
      have hmem : (s(a.1, b.1) : Sym2 W).out.1 ∈ s(a.1, b.1) := Sym2.out_fst_mem _
      rw [Sym2.mem_iff] at hmem
      rcases hmem with h | h
      · rw [h]
        exact (SimpleGraph.ConnectedComponent.mem_supp_iff C a.1).mp a.2
      · rw [h]
        exact (SimpleGraph.ConnectedComponent.mem_supp_iff C b.1).mp b.2

lemma ncard_edgeSet_inter_eq_filter_card (G : SimpleGraph W) (P : Set (Sym2 W)) :
    (G.edgeSet ∩ P).ncard = (G.edgeFinset.filter (fun e => e ∈ P)).card := by
  classical
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext e
  simp [SimpleGraph.mem_edgeFinset]

lemma fiber_sum_eq_component_filter (G : SimpleGraph W) (P : Set (Sym2 W)) :
    (G.edgeFinset.filter (fun e => e ∈ P)).card =
      ∑ C : G.ConnectedComponent,
        (C.toSimpleGraph.edgeFinset.filter
          (fun e => Sym2.map (fun x : C => (x : W)) e ∈ P)).card := by
  classical
  let S := G.edgeFinset.filter (fun e => e ∈ P)
  let φ : Sym2 W → G.ConnectedComponent := edgeComponent G
  have hsum : S.card = ∑ C : G.ConnectedComponent,
      (S.filter (fun e => φ e = C)).card := by
    have h := Finset.card_eq_sum_card_fiberwise (s := S) (f := φ) (t := Finset.univ)
      (by intro e he; simp)
    simpa using h
  change S.card = ∑ C : G.ConnectedComponent,
      (C.toSimpleGraph.edgeFinset.filter
        (fun e => Sym2.map (fun x : C => (x : W)) e ∈ P)).card
  rw [hsum]
  apply Finset.sum_congr rfl
  intro C _
  let T := C.toSimpleGraph.edgeFinset.filter
    (fun e => Sym2.map (fun x : C => (x : W)) e ∈ P)
  symm
  apply Finset.card_bij (fun e he => Sym2.map (fun x : C => (x : W)) e)
  · intro e he
    have heT : e ∈ T := he
    rw [Finset.mem_filter] at heT
    obtain ⟨heC, heP⟩ := heT
    have hmemE : e ∈ C.toSimpleGraph.edgeSet := by
      simpa [SimpleGraph.mem_edgeFinset] using heC
    have hmemG : Sym2.map (fun x : C => (x : W)) e ∈ G.edgeSet :=
      C.toSimpleGraph_hom.map_mem_edgeSet hmemE
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨SimpleGraph.mem_edgeFinset.mpr hmemG, by simpa using heP⟩
    · exact edgeComponent_map G C e
  · intro e1 he1 e2 he2 h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨heS, hφ⟩ := he
    rw [Finset.mem_filter] at heS
    obtain ⟨heG, heP⟩ := heS
    have hmemE : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp heG
    have hmem1 : e.out.1 ∈ C.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      dsimp [φ, edgeComponent] at hφ
      exact hφ
    have hadj : G.Adj e.out.1 e.out.2 := by
      have he' : (s(e.out.1, e.out.2) : Sym2 W) ∈ G.edgeSet := by
        simpa [e.out_eq] using hmemE
      exact (SimpleGraph.mem_edgeSet G).mp he'
    have hmem2 : e.out.2 ∈ C.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff C e.out.1).mp hmem1)
    let e' : Sym2 C := s(⟨e.out.1, hmem1⟩, ⟨e.out.2, hmem2⟩)
    refine ⟨e', ?_, ?_⟩
    · rw [Finset.mem_filter]
      have hadj' : C.toSimpleGraph.Adj ⟨e.out.1, hmem1⟩ ⟨e.out.2, hmem2⟩ := by
        rw [SimpleGraph.ConnectedComponent.toSimpleGraph_adj]
        exact hadj
      refine ⟨SimpleGraph.mem_edgeFinset.mpr hadj', ?_⟩
      have hm : Sym2.map (fun x : C => (x : W)) e' = e := by
        simp [e', e.out_eq]
      rw [hm]
      exact heP
    · have hm : Sym2.map (fun x : C => (x : W)) e' = e := by
        simp [e', e.out_eq]
      exact hm

lemma ncard_edgeSet_inter_eq_sum_components (G : SimpleGraph W) (P : Set (Sym2 W)) :
    (G.edgeSet ∩ P).ncard =
      ∑ C : G.ConnectedComponent,
        (C.toSimpleGraph.edgeSet ∩
          {e | Sym2.map (fun x : C => (x : W)) e ∈ P}).ncard := by
  classical
  rw [ncard_edgeSet_inter_eq_filter_card G P]
  rw [fiber_sum_eq_component_filter G P]
  apply Finset.sum_congr rfl
  intro C _
  rw [ncard_edgeSet_inter_eq_filter_card (C.toSimpleGraph)
    {e | Sym2.map (fun x : C => (x : W)) e ∈ P}]
  simp only [Set.mem_setOf_eq]


end Components

noncomputable def blockDistinguished (F : Finset (Sym2 V)) (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) : ℕ := by
  classical
  exact ((C.toSimpleGraph).edgeSet ∩
    {e | Sym2.map (fun y : H.sub.verts => (y : V))
           (Sym2.map (fun x : C => (x : H.sub.verts)) e) ∈ F}).ncard

noncomputable def distinguishedBridgeCount (F : Finset (Sym2 V)) (H : StampedSubgraph G S) : ℕ := by
  classical
  exact ((bridgeFinset H.sub.coe).filter
    (fun e => Sym2.map (fun x : H.sub.verts => (x : V)) e ∈ F)).card

lemma ncard_finset_inter_set {α : Type*} (B : Finset α) (P : Set α) :
    ((B : Set α) ∩ P).ncard = (B.filter (fun e => e ∈ P)).card := by
  classical
  have hset : ((B : Set α) ∩ P) = ((B.filter (fun e => e ∈ P) : Finset α) : Set α) := by
    ext e
    simp
  rw [hset, Set.ncard_coe_finset]

lemma distinguishedCount_eq_ncard_preimage (F : Finset (Sym2 V)) (H : StampedSubgraph G S) :
    distinguishedCount F H =
      ((H.sub.coe).edgeSet ∩
        {e | Sym2.map (fun x : H.sub.verts => (x : V)) e ∈ F}).ncard := by
  classical
  let φ : Sym2 H.sub.verts → Sym2 V := Sym2.map (fun x : H.sub.verts => (x : V))
  have hφ : Function.Injective φ := by
    dsimp [φ]
    exact Sym2.map.injective (f := fun x : H.sub.verts => (x : V)) Subtype.val_injective
  have himg : φ '' (H.sub.coe.edgeSet ∩ φ ⁻¹' (F : Set (Sym2 V))) =
      (H.sub.edgeSet ∩ (F : Set (Sym2 V))) := by
    rw [Set.image_inter_preimage, SimpleGraph.Subgraph.image_coe_edgeSet_coe H.sub]
  have hcard := Set.ncard_image_of_injective
    (H.sub.coe.edgeSet ∩ φ ⁻¹' (F : Set (Sym2 V))) hφ
  rw [himg] at hcard
  have hF : φ ⁻¹' (F : Set (Sym2 V)) = {e | Sym2.map (fun x : H.sub.verts => (x : V)) e ∈ F} := rfl
  rw [hF] at hcard
  rw [distinguishedCount]
  exact hcard

lemma distinguishedCount_eq_sum_blockDistinguished_add_bridges (F : Finset (Sym2 V))
    (H : StampedSubgraph G S) :
    distinguishedCount F H =
      (∑ C : (blockGraph H).ConnectedComponent, blockDistinguished F H C) +
        distinguishedBridgeCount F H := by
  classical
  let G0 : SimpleGraph H.sub.verts := H.sub.coe
  let B : Finset (Sym2 H.sub.verts) := bridgeFinset G0
  let K : SimpleGraph H.sub.verts := blockGraph H
  let P : Set (Sym2 H.sub.verts) :=
    {e | Sym2.map (fun x : H.sub.verts => (x : V)) e ∈ F}
  have hBsub : (B : Set (Sym2 H.sub.verts)) ⊆ G0.edgeSet := by
    intro e he
    have heB : e ∈ B := by simpa using he
    exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp heB).1
  have hKedge : K.edgeSet = G0.edgeSet \ (B : Set (Sym2 H.sub.verts)) := by
    dsimp [K, G0, B]
    rw [blockGraph]
    rw [SimpleGraph.edgeSet_deleteEdges]
  have hsplit : G0.edgeSet ∩ P = ((B : Set (Sym2 H.sub.verts)) ∩ P) ∪ (K.edgeSet ∩ P) := by
    ext e
    constructor
    · intro he
      rcases he with ⟨heG, heP⟩
      by_cases heB : e ∈ B
      · exact Or.inl ⟨heB, heP⟩
      · refine Or.inr ⟨?_, heP⟩
        rw [hKedge]
        exact ⟨heG, heB⟩
    · intro h
      rcases h with ⟨heB, heP⟩ | ⟨heK, heP⟩
      · exact ⟨hBsub heB, heP⟩
      · rw [hKedge] at heK
        exact ⟨heK.1, heP⟩
  have hdisj : Disjoint ((B : Set (Sym2 H.sub.verts)) ∩ P) (K.edgeSet ∩ P) := by
    rw [Set.disjoint_left]
    intro e he1 he2
    have heB := he1.1
    have heK := he2.1
    rw [hKedge] at heK
    exact heK.2 heB
  have hcardSplit : (G0.edgeSet ∩ P).ncard =
      ((B : Set (Sym2 H.sub.verts)) ∩ P).ncard + (K.edgeSet ∩ P).ncard := by
    rw [hsplit]
    exact Set.ncard_union_eq hdisj
  have hdist := distinguishedCount_eq_ncard_preimage F H
  have hbridge : ((B : Set (Sym2 H.sub.verts)) ∩ P).ncard = distinguishedBridgeCount F H := by
    rw [ncard_finset_inter_set]
    dsimp [B, P, distinguishedBridgeCount]
    congr 2
  have hblock : (K.edgeSet ∩ P).ncard =
      ∑ C : K.ConnectedComponent, blockDistinguished F H C := by
    have h := ncard_edgeSet_inter_eq_sum_components K P
    rw [h]
    apply Finset.sum_congr rfl
    intro C _
    congr 1
  rw [hdist, hcardSplit, hbridge, hblock]
  exact add_comm _ _


noncomputable def blockRank (F : Finset (Sym2 V)) (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) : ℕ :=
  ((C.toSimpleGraph).edgeSet.ncard + 1 - Nat.card C) + blockDistinguished F H C

theorem stampedRank_eq_sum_blockRank_add_bridges (F : Finset (Sym2 V))
    (H : ConnStampedSubgraph G S) :
    stampedRank F (H : StampedSubgraph G S) =
      (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        blockRank F (H : StampedSubgraph G S) C) +
        distinguishedBridgeCount F (H : StampedSubgraph G S) := by
  classical
  rw [stampedRank_eq_cycleRank_add]
  rw [cycleRank_eq_sum_blockCycleRank H]
  rw [distinguishedCount_eq_sum_blockDistinguished_add_bridges F (H : StampedSubgraph G S)]
  simp only [blockRank]
  rw [Finset.sum_add_distrib]
  rw [add_assoc]



lemma bridge_mem_of_isTree_le {W : Type*} [Fintype W] [DecidableEq W]
    {G0 T : SimpleGraph W} (hTle : T ≤ G0)
    (hTtree : T.IsTree) (e : Sym2 W) (heG : e ∈ G0.edgeSet) (hbridge : G0.IsBridge e) :
    e ∈ T.edgeSet := by
  classical
  by_contra heT
  induction e using Sym2.ind with
  | _ u v =>
      have hTreach : T.Reachable u v := hTtree.connected u v
      have hTdel : T ≤ G0.deleteEdges {s(u, v)} := by
        intro x y hxy
        have hxyG : G0.Adj x y := hTle hxy
        have hmem : s(x, y) ∈ T.edgeSet := (SimpleGraph.mem_edgeSet T).mpr hxy
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hxyG, ?_⟩
        intro hEq
        exact heT (hEq ▸ hmem)
      have hreach : (G0.deleteEdges {s(u, v)}).Reachable u v :=
        (SimpleGraph.Reachable.mono hTdel) hTreach
      exact (SimpleGraph.isBridge_iff.mp hbridge) hreach

lemma tree_induce_block_connected
    (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hTtree : T.IsTree)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent) :
    (T.induce C.supp).Connected := by
  classical
  let G0 : SimpleGraph H.1.sub.verts := H.1.sub.coe
  let B : Finset (Sym2 H.1.sub.verts) := bridgeFinset G0
  let K : SimpleGraph H.1.sub.verts := blockGraph (H : StampedSubgraph G S)
  let Tnb : SimpleGraph H.1.sub.verts :=
    T.deleteEdges (B : Set (Sym2 H.1.sub.verts))
  have hG0conn : G0.Connected := by
    dsimp [G0]
    have hsubconn : H.1.sub.Connected := H.2
    exact (hsubconn : H.1.sub.coe.Connected)
  have hBsubT : (B : Set (Sym2 H.1.sub.verts)) ⊆ T.edgeSet := by
    intro e he
    have heB : e ∈ B := by simpa using he
    obtain ⟨heGfib, hbridge⟩ := Finset.mem_filter.mp heB
    have heG : e ∈ G0.edgeSet := SimpleGraph.mem_edgeFinset.mp heGfib
    exact bridge_mem_of_isTree_le (G0 := G0) (T := T) hTle hTtree e heG hbridge
  have hTnb_le_T : Tnb ≤ T := by
    dsimp [Tnb]
    exact SimpleGraph.deleteEdges_le _
  have hTnb_le_K : Tnb ≤ K := by
    dsimp [Tnb, K, G0, B]
    exact SimpleGraph.deleteEdges_mono hTle
  have hTcard : T.edgeSet.ncard + 1 = Nat.card H.1.sub.verts := by
    have h := hTtree.isAcyclic.ncard_edgeSet_add_card_connectedComponent
    have hc : Nat.card T.ConnectedComponent = 1 :=
      (SimpleGraph.card_connectedComponent_eq_one_iff).mpr hTtree.connected
    rw [hc] at h
    exact h
  have hTnbEdge : Tnb.edgeSet.ncard = T.edgeSet.ncard - B.card := by
    have hEdge : Tnb.edgeSet = T.edgeSet \ (B : Set (Sym2 H.1.sub.verts)) := by
      dsimp [Tnb]
      rw [SimpleGraph.edgeSet_deleteEdges]
    rw [hEdge, Set.ncard_sdiff hBsubT, Set.ncard_coe_finset]
  have hBle : B.card ≤ T.edgeSet.ncard := by
    have h := Set.ncard_le_ncard hBsubT
    rw [Set.ncard_coe_finset] at h
    exact h
  have hTnbAcyc : Tnb.IsAcyclic := hTtree.isAcyclic.anti hTnb_le_T
  have hTnbComponents : Nat.card Tnb.ConnectedComponent = B.card + 1 := by
    have h := hTnbAcyc.ncard_edgeSet_add_card_connectedComponent
    rw [hTnbEdge] at h
    dsimp [B] at h hTnbEdge hBle ⊢
    rw [Nat.card_coe_set_eq] at hTcard
    omega
  have hKdef : K = G0.deleteEdges (B : Set (Sym2 H.1.sub.verts)) := rfl
  have hKComponents : Nat.card K.ConnectedComponent = B.card + 1 := by
    rw [hKdef, card_connectedComponent_deleteEdges_bridgeFinset G0]
    have hG0comp : Nat.card G0.ConnectedComponent = 1 :=
      (SimpleGraph.card_connectedComponent_eq_one_iff).mpr hG0conn
    rw [hG0comp]
    dsimp [B]
    exact add_comm _ _
  have hcardEq : Fintype.card Tnb.ConnectedComponent = Fintype.card K.ConnectedComponent := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hTnbComponents, hKComponents]
  let φ : Tnb →g K := SimpleGraph.Hom.ofLE hTnb_le_K
  have hsurj : Function.Surjective (SimpleGraph.ConnectedComponent.map φ) :=
    SimpleGraph.ConnectedComponent.surjective_map_ofLE hTnb_le_K
  have hbij : Function.Bijective (SimpleGraph.ConnectedComponent.map φ) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcardEq⟩
  have hinj := hbij.1
  obtain ⟨D, hDmap⟩ := hsurj C
  have hSupp : C.supp = D.supp := by
    apply Set.Subset.antisymm
    · intro x hx
      have hKx : K.connectedComponentMk x = C :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp hx
      let Dx : Tnb.ConnectedComponent := Tnb.connectedComponentMk x
      have hDxmap : (SimpleGraph.ConnectedComponent.map φ) Dx = C := by
        dsimp [Dx]
        simpa [φ] using hKx
      have hDxEq : Dx = D := by
        apply hinj
        rw [hDxmap, hDmap]
      have hxmem : x ∈ Dx.supp := by
        dsimp [Dx]
        simp
      rw [hDxEq] at hxmem
      exact hxmem
    · intro x hx
      have hDx : Tnb.connectedComponentMk x = D :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff D x).mp hx
      have hCx : (SimpleGraph.ConnectedComponent.map φ) D =
          K.connectedComponentMk x := by
        rw [← hDx]
        exact SimpleGraph.ConnectedComponent.map_mk φ x
      have hKx : K.connectedComponentMk x = C := by
        rw [← hCx, hDmap]
      exact (SimpleGraph.ConnectedComponent.mem_supp_iff C x).mpr hKx
  have hconnTnb : (Tnb.induce C.supp).Connected := by
    rw [hSupp]
    exact SimpleGraph.ConnectedComponent.connected_toSimpleGraph D
  have hleInd : Tnb.induce C.supp ≤ T.induce C.supp := by
    intro x y hxy
    exact hTnb_le_T hxy
  exact hconnTnb.mono hleInd


lemma block_supp_subset_branch_of_not_mem
    (H : ConnStampedSubgraph G S) (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hTtree : T.IsTree)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (v : H.1.sub.verts) (hv : v ∉ C.supp) :
    ∃ w, T.Adj v w ∧ C.supp ⊆ treeBranch T v w := by
  classical
  obtain ⟨x, hx⟩ := C.nonempty_supp
  have hxv : x ≠ v := by
    intro h
    subst h
    exact hv hx
  obtain ⟨-, hcover⟩ := treeBranch_pairwise_disjoint_and_cover T hTtree v
  obtain ⟨w, hvw, hxw⟩ := hcover x hxv
  refine ⟨w, hvw, ?_⟩
  intro y hy
  have hconn : (T.induce C.supp).Connected :=
    tree_induce_block_connected H T hTle hTtree C
  let ι : T.induce C.supp →g T :=
    { toFun := fun z => z.1
      map_rel' := fun h => h }
  obtain ⟨q⟩ := hconn (⟨x, hx⟩ : C.supp) ⟨y, hy⟩
  have hsupp : ∀ z ∈ (q.map ι).support, z ∈ C.supp := by
    intro z hz
    rw [SimpleGraph.Walk.support_map] at hz
    rw [List.mem_map] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    exact z'.2
  have hpv : v ∉ (q.map ι).support := fun h => hv (hsupp v h)
  have hwalk : (T.deleteIncidenceSet v).Walk x y :=
    walk_deleteIncidenceSet_of_not_mem_support (q.map ι) hpv
  have hxy : (T.deleteIncidenceSet v).Reachable x y := ⟨hwalk⟩
  have hwx : (T.deleteIncidenceSet v).Reachable w x :=
    (mem_treeBranch_iff T v w x).mp hxw
  exact (mem_treeBranch_iff T v w y).mpr (hwx.trans hxy)


noncomputable def distinguishedBridgeFinset (F : Finset (Sym2 V)) (H : StampedSubgraph G S) :
    Finset (Sym2 H.sub.verts) := by
  classical
  exact (bridgeFinset H.sub.coe).filter
    (fun e => Sym2.map (fun x : H.sub.verts => (x : V)) e ∈ F)

lemma distinguishedBridgeCount_eq_card (F : Finset (Sym2 V)) (H : StampedSubgraph G S) :
    distinguishedBridgeCount F H = (distinguishedBridgeFinset F H).card := rfl

lemma exists_unique_neighbor_branch_condition
    (H : ConnStampedSubgraph G S) (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hTtree : T.IsTree) (v : H.1.sub.verts)
    (e : Sym2 H.1.sub.verts) (heB : e ∈ bridgeFinset H.1.sub.coe) :
    ∃! w : H.1.sub.verts, T.Adj v w ∧
      (e = s(v, w) ∨
        (e.out.1 ∈ treeBranch T v w ∧ e.out.2 ∈ treeBranch T v w)) := by
  classical
  obtain ⟨heGfib, hbridge⟩ := Finset.mem_filter.mp heB
  have heG : e ∈ H.1.sub.coe.edgeSet := SimpleGraph.mem_edgeFinset.mp heGfib
  have heT : e ∈ T.edgeSet :=
    bridge_mem_of_isTree_le (G0 := H.1.sub.coe) (T := T) hTle hTtree e heG hbridge
  let a := e.out.1
  let b := e.out.2
  have hab : T.Adj a b := by
    have he' : (s(a, b) : Sym2 H.1.sub.verts) ∈ T.edgeSet := by
      simpa [a, b, e.out_eq] using heT
    exact (SimpleGraph.mem_edgeSet T).mp he'
  have heq : e = s(a, b) := e.out_eq.symm
  by_cases ha : a = v
  · refine ⟨b, ?_, ?_⟩
    · refine ⟨?_, Or.inl ?_⟩
      · simpa [ha] using hab
      · rw [heq, ha]
    · intro w hw
      rcases hw with ⟨hvw, hEq | ⟨h1, h2⟩⟩
      · have hEq' : s(v, b) = s(v, w) := by
          calc s(v, b) = e := by rw [heq, ha]
          _ = s(v, w) := hEq
        rw [Sym2.eq_iff] at hEq'
        rcases hEq' with ⟨_, hbw⟩ | ⟨hvw', _⟩
        · exact hbw.symm
        · exact (hvw.ne hvw').elim
      · have hvmem : v ∈ treeBranch T v w := by simpa [a, ha] using h1
        exact (not_mem_treeBranch_of_adj T hvw hvmem).elim
  · by_cases hb : b = v
    · refine ⟨a, ?_, ?_⟩
      · refine ⟨?_, Or.inl ?_⟩
        · simpa [hb] using hab.symm
        · rw [heq, hb, Sym2.eq_swap]
      · intro w hw
        rcases hw with ⟨hvw, hEq | ⟨h1, h2⟩⟩
        · have hEq' : s(v, a) = s(v, w) := by
            calc s(v, a) = e := by rw [heq, hb, Sym2.eq_swap]
            _ = s(v, w) := hEq
          rw [Sym2.eq_iff] at hEq'
          rcases hEq' with ⟨_, haw⟩ | ⟨hvw', _⟩
          · exact haw.symm
          · exact (hvw.ne hvw').elim
        · have hvmem : v ∈ treeBranch T v w := by simpa [b, hb] using h2
          exact (not_mem_treeBranch_of_adj T hvw hvmem).elim
    · obtain ⟨_, hcover⟩ := treeBranch_pairwise_disjoint_and_cover T hTtree v
      have hav : a ≠ v := ha
      obtain ⟨w0, hvw0, ha0⟩ := hcover a hav
      have hab_del : (T.deleteIncidenceSet v).Adj a b := by
        rw [SimpleGraph.deleteIncidenceSet_adj]
        exact ⟨hab, ha, hb⟩
      have hb0 : b ∈ treeBranch T v w0 := by
        have hreach_a : (T.deleteIncidenceSet v).Reachable a b := hab_del.reachable
        have hreach_w0a : (T.deleteIncidenceSet v).Reachable w0 a :=
          (mem_treeBranch_iff T v w0 a).mp ha0
        exact (mem_treeBranch_iff T v w0 b).mpr (hreach_w0a.trans hreach_a)
      refine ⟨w0, ⟨hvw0, Or.inr ⟨ha0, hb0⟩⟩, ?_⟩
      intro w hw
      rcases hw with ⟨hvw, hEq | ⟨h1, h2⟩⟩
      · have hvmem : v ∈ e := by rw [hEq]; simp
        have hvab : v = a ∨ v = b := by
          have : v ∈ s(a, b) := by simpa [heq] using hvmem
          rwa [Sym2.mem_iff] at this
        rcases hvab with h | h
        · exact (ha h.symm).elim
        · exact (hb h.symm).elim
      · by_contra hne
        have hne' : w0 ≠ w := fun h => hne h.symm
        have hdisj := (treeBranch_pairwise_disjoint_and_cover T hTtree v).1 hvw0 hvw hne'
        exact Set.disjoint_left.mp hdisj ha0 h1

lemma sum_neighbors_bridgeTerm
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hTtree : T.IsTree) (v : H.1.sub.verts) :
    (∑ w ∈ T.neighborFinset v,
        ((distinguishedBridgeFinset F (H : StampedSubgraph G S)).filter
          (fun e => e = s(v, w) ∨
            (e.out.1 ∈ treeBranch T v w ∧ e.out.2 ∈ treeBranch T v w))).card)
      = (distinguishedBridgeFinset F (H : StampedSubgraph G S)).card := by
  classical
  let D := distinguishedBridgeFinset F (H : StampedSubgraph G S)
  calc
    (∑ w ∈ T.neighborFinset v,
        (D.filter (fun e => e = s(v, w) ∨
          (e.out.1 ∈ treeBranch T v w ∧ e.out.2 ∈ treeBranch T v w))).card)
        = ∑ w ∈ T.neighborFinset v,
            ∑ e ∈ D, if e = s(v, w) ∨
              (e.out.1 ∈ treeBranch T v w ∧ e.out.2 ∈ treeBranch T v w)
              then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.card_filter]
    _ = ∑ e ∈ D, ∑ w ∈ T.neighborFinset v,
            if e = s(v, w) ∨
              (e.out.1 ∈ treeBranch T v w ∧ e.out.2 ∈ treeBranch T v w)
              then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ e ∈ D, 1 := by
      apply Finset.sum_congr rfl
      intro e he
      have heB : e ∈ bridgeFinset H.1.sub.coe := (Finset.mem_filter.mp he).1
      obtain ⟨w0, hw0, huniq⟩ :=
        exists_unique_neighbor_branch_condition H T hTle hTtree v e heB
      have hw0mem : w0 ∈ T.neighborFinset v := (T.mem_neighborFinset v w0).mpr hw0.1
      let f : H.1.sub.verts → ℕ := fun w =>
        if e = s(v, w) ∨
          (e.out.1 ∈ treeBranch T v w ∧ e.out.2 ∈ treeBranch T v w)
          then 1 else 0
      have hsingle : (∑ w ∈ T.neighborFinset v, f w) = 1 := by
        rw [Finset.sum_eq_single_of_mem w0 hw0mem]
        · have hP := hw0.2
          simp [f, hP]
        · intro w hw hne
          have hPfalse : ¬ (e = s(v, w) ∨
              (e.out.1 ∈ treeBranch T v w ∧ e.out.2 ∈ treeBranch T v w)) := by
            intro hP
            exact hne (huniq w ⟨(T.mem_neighborFinset v w).mp hw, hP⟩)
          simp [f, hPfalse]
      simpa [f] using hsingle
    _ = D.card := by simp


lemma sum_neighbors_blockTerm
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hTtree : T.IsTree) (v : H.1.sub.verts) :
    (∑ w ∈ T.neighborFinset v,
        (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
          if v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w
          then blockRank F (H : StampedSubgraph G S) C else 0))
      = ∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
          if v ∉ C.supp then blockRank F (H : StampedSubgraph G S) C else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro C _
  by_cases hvC : v ∉ C.supp
  · obtain ⟨w0, hvw0, hCsub0⟩ :=
      block_supp_subset_branch_of_not_mem H T hTle hTtree C v hvC
    have hw0mem : w0 ∈ T.neighborFinset v := (T.mem_neighborFinset v w0).mpr hvw0
    let f : H.1.sub.verts → ℕ := fun w =>
      if v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w
      then blockRank F (H : StampedSubgraph G S) C else 0
    have hinner : (∑ w ∈ T.neighborFinset v, f w) =
        blockRank F (H : StampedSubgraph G S) C := by
      have hsingle : (∑ w ∈ T.neighborFinset v, f w) = f w0 := by
        apply Finset.sum_eq_single_of_mem w0 hw0mem
        intro w hw hne
        dsimp [f]
        have hvw : T.Adj v w := (T.mem_neighborFinset v w).mp hw
        have hnotsub : ¬ C.supp ⊆ treeBranch T v w := by
          intro hsub
          obtain ⟨x, hx⟩ := C.nonempty_supp
          have hdisj := (treeBranch_pairwise_disjoint_and_cover T hTtree v).1 hvw0 hvw hne.symm
          exact Set.disjoint_left.mp hdisj (hCsub0 hx) (hsub hx)
        have hcond : ¬ (v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w) :=
          fun h => hnotsub h.2
        rw [if_neg hcond]
      rw [hsingle]
      dsimp [f]
      simp [hvC, hCsub0]
    rw [if_pos hvC]
    simpa [f] using hinner
  · rw [if_neg hvC]
    apply Finset.sum_eq_zero
    intro w _
    have hcond : ¬ (v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w) := fun h => hvC h.1
    rw [if_neg hcond]


noncomputable def branchMassNat (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v w : H.1.sub.verts) : ℕ := by
  classical
  exact
    (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
      if v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w
      then blockRank F (H : StampedSubgraph G S) C else 0)
    + ((distinguishedBridgeFinset F (H : StampedSubgraph G S)).filter
        (fun e => e = s(v, w) ∨
          (e.out.1 ∈ treeBranch T v w ∧ e.out.2 ∈ treeBranch T v w))).card

lemma sum_not_containing_vertex_add_block
    (F : Finset (Sym2 V)) (H : StampedSubgraph G S) (v : H.sub.verts) :
    (∑ C : (blockGraph H).ConnectedComponent,
        if v ∉ C.supp then blockRank F H C else 0)
      + blockRank F H ((blockGraph H).connectedComponentMk v)
        = ∑ C : (blockGraph H).ConnectedComponent, blockRank F H C := by
  classical
  let Cv := (blockGraph H).connectedComponentMk v
  have hiff : ∀ C : (blockGraph H).ConnectedComponent,
      (v ∉ C.supp) ↔ (C ≠ Cv) := by
    intro C
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    constructor
    · intro h hC
      exact h hC.symm
    · intro h hC
      exact h hC.symm
  have hsplit :
      (∑ C : (blockGraph H).ConnectedComponent,
          if C = Cv then blockRank F H C else 0)
        + (∑ C : (blockGraph H).ConnectedComponent,
          if C ≠ Cv then blockRank F H C else 0)
        = ∑ C : (blockGraph H).ConnectedComponent, blockRank F H C := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C _
    by_cases h : C = Cv <;> simp [h]
  have hfirst :
      (∑ C : (blockGraph H).ConnectedComponent,
          if C = Cv then blockRank F H C else 0) = blockRank F H Cv := by
    rw [Finset.sum_ite_eq']
    simp
  have hsecond :
      (∑ C : (blockGraph H).ConnectedComponent,
          if v ∉ C.supp then blockRank F H C else 0)
        = ∑ C : (blockGraph H).ConnectedComponent,
            if C ≠ Cv then blockRank F H C else 0 := by
    apply Finset.sum_congr rfl
    intro C _
    by_cases h : C = Cv
    · have hv : ¬ (v ∉ C.supp) := by
        rw [hiff]
        simp [h]
      have hne : ¬ (C ≠ Cv) := by simp [h]
      rw [if_neg hv, if_neg hne]
    · have hv : v ∉ C.supp := (hiff C).mpr h
      have hne : C ≠ Cv := h
      rw [if_pos hv, if_pos hne]
  rw [hsecond, ← hfirst, add_comm]
  exact hsplit

lemma sum_branchMassNat_neighbors_eq
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hTtree : T.IsTree) (v : H.1.sub.verts) :
    (∑ w ∈ T.neighborFinset v, branchMassNat F H T v w)
      = stampedRank F (H : StampedSubgraph G S) -
          blockRank F (H : StampedSubgraph G S)
            ((blockGraph (H : StampedSubgraph G S)).connectedComponentMk v) := by
  classical
  let Cv := (blockGraph (H : StampedSubgraph G S)).connectedComponentMk v
  have hblock := sum_neighbors_blockTerm F H T hTle hTtree v
  have hbridge := sum_neighbors_bridgeTerm F H T hTle hTtree v
  have hsum :
      (∑ w ∈ T.neighborFinset v, branchMassNat F H T v w)
        = (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
            if v ∉ C.supp then blockRank F (H : StampedSubgraph G S) C else 0)
          + distinguishedBridgeCount F (H : StampedSubgraph G S) := by
    dsimp [branchMassNat]
    rw [Finset.sum_add_distrib, hblock, hbridge, ← distinguishedBridgeCount_eq_card]
  have hBplus :
      (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
          if v ∉ C.supp then blockRank F (H : StampedSubgraph G S) C else 0)
        + blockRank F (H : StampedSubgraph G S) Cv
        = ∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
            blockRank F (H : StampedSubgraph G S) C :=
    sum_not_containing_vertex_add_block F (H : StampedSubgraph G S) v
  have hg : stampedRank F (H : StampedSubgraph G S) =
      (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        blockRank F (H : StampedSubgraph G S) C)
        + distinguishedBridgeCount F (H : StampedSubgraph G S) :=
    stampedRank_eq_sum_blockRank_add_bridges F H
  have hg' :
      ((∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
          if v ∉ C.supp then blockRank F (H : StampedSubgraph G S) C else 0)
        + distinguishedBridgeCount F (H : StampedSubgraph G S))
        + blockRank F (H : StampedSubgraph G S) Cv
        = stampedRank F (H : StampedSubgraph G S) := by
    rw [add_right_comm]
    rw [hBplus]
    exact hg.symm
  rw [hsum]
  dsimp [Cv] at hg' hBplus ⊢
  omega


noncomputable def blockMassTerm (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v w : H.1.sub.verts) : ℕ := by
  classical
  exact
    (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
      if v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w
      then blockRank F (H : StampedSubgraph G S) C else 0)

noncomputable def bridgeMassTerm (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v w : H.1.sub.verts) : ℕ := by
  classical
  exact ((distinguishedBridgeFinset F (H : StampedSubgraph G S)).filter
    (fun e => e = s(v, w) ∨
      (e.out.1 ∈ treeBranch T v w ∧ e.out.2 ∈ treeBranch T v w))).card

lemma branchMassNat_eq_terms (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v w : H.1.sub.verts) :
    branchMassNat F H T v w = blockMassTerm F H T v w + bridgeMassTerm F H T v w := by
  rfl

lemma blockMassTerm_add_opposite_le
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts)
    (hTtree : T.IsTree) {v w : H.1.sub.verts} (hvw : T.Adj v w) :
    blockMassTerm F H T v w + blockMassTerm F H T w v ≤
      ∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        blockRank F (H : StampedSubgraph G S) C := by
  classical
  dsimp [blockMassTerm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro C _
  by_cases h1 : v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w
  · have h2 : ¬ (w ∉ C.supp ∧ C.supp ⊆ treeBranch T w v) := by
      intro h2
      obtain ⟨x, hx⟩ := C.nonempty_supp
      have hdisj := (treeBranch_adj_disjoint_and_union T hTtree hvw).1
      exact Set.disjoint_left.mp hdisj (h1.2 hx) (h2.2 hx)
    rw [if_pos h1, if_neg h2]
    simp
  · by_cases h2 : w ∉ C.supp ∧ C.supp ⊆ treeBranch T w v
    · rw [if_neg h1, if_pos h2]
      simp
    · rw [if_neg h1, if_neg h2]
      simp

lemma bridgeMassTerm_add_opposite_le
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts)
    (hTtree : T.IsTree) {v w : H.1.sub.verts} (hvw : T.Adj v w) :
    bridgeMassTerm F H T v w + bridgeMassTerm F H T w v ≤
      distinguishedBridgeCount F (H : StampedSubgraph G S) + 1 := by
  classical
  let D := distinguishedBridgeFinset F (H : StampedSubgraph G S)
  dsimp [bridgeMassTerm]
  let P1 : Sym2 H.1.sub.verts → Prop := fun e =>
    e = s(v, w) ∨ (e.out.1 ∈ treeBranch T v w ∧ e.out.2 ∈ treeBranch T v w)
  let P2 : Sym2 H.1.sub.verts → Prop := fun e =>
    e = s(v, w) ∨ (e.out.1 ∈ treeBranch T w v ∧ e.out.2 ∈ treeBranch T w v)
  have hswap : s(w, v) = s(v, w) := Sym2.eq_swap
  rw [hswap]
  change (D.filter P1).card + (D.filter P2).card ≤
    distinguishedBridgeCount F (H : StampedSubgraph G S) + 1
  have hdisj := (treeBranch_adj_disjoint_and_union T hTtree hvw).1
  have hfilter_sum : (D.filter P1).card + (D.filter P2).card
      = ∑ e ∈ D, ((if P1 e then 1 else 0) + (if P2 e then 1 else 0)) := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have hpoint : ∀ e ∈ D, ((if P1 e then 1 else 0) + (if P2 e then 1 else 0))
      ≤ 1 + (if e = s(v, w) then 1 else 0) := by
    intro e _
    by_cases heq : e = s(v, w)
    · have hP1 : P1 e := Or.inl heq
      have hP2 : P2 e := Or.inl heq
      rw [if_pos hP1, if_pos hP2, if_pos heq]
    · by_cases h1 : P1 e
      · have h2 : ¬ P2 e := by
          intro h2
          rcases h1 with h1eq | h1both
          · exact heq h1eq
          · rcases h2 with h2eq | h2both
            · exact heq h2eq
            · exact Set.disjoint_left.mp hdisj h1both.1 h2both.1
        rw [if_pos h1, if_neg h2, if_neg heq]
      · by_cases h2 : P2 e
        · rw [if_neg h1, if_pos h2, if_neg heq]
        · rw [if_neg h1, if_neg h2, if_neg heq]
          simp
  have hsum_le : (D.filter P1).card + (D.filter P2).card ≤
      ∑ e ∈ D, (1 + (if e = s(v, w) then 1 else 0)) := by
    rw [hfilter_sum]
    apply Finset.sum_le_sum
    intro e he
    exact hpoint e he
  have hsum_calc : (∑ e ∈ D, (1 + (if e = s(v, w) then 1 else 0)))
      = D.card + (if s(v, w) ∈ D then 1 else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hfinal : D.card + (if s(v, w) ∈ D then 1 else 0) ≤ D.card + 1 := by
    split_ifs <;> omega
  have hD : D.card = distinguishedBridgeCount F (H : StampedSubgraph G S) :=
    (distinguishedBridgeCount_eq_card F (H : StampedSubgraph G S)).symm
  calc
    (D.filter P1).card + (D.filter P2).card
        ≤ ∑ e ∈ D, (1 + (if e = s(v, w) then 1 else 0)) := hsum_le
    _ = D.card + (if s(v, w) ∈ D then 1 else 0) := hsum_calc
    _ ≤ D.card + 1 := hfinal
    _ = distinguishedBridgeCount F (H : StampedSubgraph G S) + 1 := by rw [hD]

lemma branchMassNat_add_opposite_le
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts)
    (hTtree : T.IsTree) {v w : H.1.sub.verts} (hvw : T.Adj v w) :
    branchMassNat F H T v w + branchMassNat F H T w v ≤
      stampedRank F (H : StampedSubgraph G S) + 1 := by
  classical
  have hblock := blockMassTerm_add_opposite_le F H T hTtree hvw
  have hbridge := bridgeMassTerm_add_opposite_le F H T hTtree hvw
  have hg := stampedRank_eq_sum_blockRank_add_bridges F H
  rw [branchMassNat_eq_terms, branchMassNat_eq_terms]
  calc
    (blockMassTerm F H T v w + bridgeMassTerm F H T v w) +
        (blockMassTerm F H T w v + bridgeMassTerm F H T w v)
        = (blockMassTerm F H T v w + blockMassTerm F H T w v) +
            (bridgeMassTerm F H T v w + bridgeMassTerm F H T w v) := by omega
    _ ≤ (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
          blockRank F (H : StampedSubgraph G S) C) +
          (distinguishedBridgeCount F (H : StampedSubgraph G S) + 1) :=
      add_le_add hblock hbridge
    _ = stampedRank F (H : StampedSubgraph G S) + 1 := by omega



lemma blockRank_le_stampedRank (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent) :
    blockRank F (H : StampedSubgraph G S) C ≤ stampedRank F (H : StampedSubgraph G S) := by
  have hg := stampedRank_eq_sum_blockRank_add_bridges F H
  have hle : blockRank F (H : StampedSubgraph G S) C ≤
      ∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        blockRank F (H : StampedSubgraph G S) C :=
    Finset.single_le_sum
      (f := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
        blockRank F (H : StampedSubgraph G S) C)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ C)
  omega

noncomputable def branchMass (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v w : H.1.sub.verts) : ℝ :=
  (branchMassNat F H T v w : ℝ)

lemma sum_branchMass_neighbors_add_blockRank
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hTtree : T.IsTree) (v : H.1.sub.verts) :
    (∑ w ∈ T.neighborFinset v, branchMass F H T v w) +
      (blockRank F (H : StampedSubgraph G S)
        ((blockGraph (H : StampedSubgraph G S)).connectedComponentMk v) : ℝ) =
      (stampedRank F (H : StampedSubgraph G S) : ℝ) := by
  classical
  let Cv := (blockGraph (H : StampedSubgraph G S)).connectedComponentMk v
  have hNatAdd : (∑ w ∈ T.neighborFinset v, branchMassNat F H T v w) +
      blockRank F (H : StampedSubgraph G S) Cv = stampedRank F (H : StampedSubgraph G S) := by
    have h := sum_branchMassNat_neighbors_eq F H T hTle hTtree v
    have hle := blockRank_le_stampedRank F H Cv
    rw [h, Nat.sub_add_cancel hle]
  have hcast : (∑ w ∈ T.neighborFinset v, branchMass F H T v w) =
      ((∑ w ∈ T.neighborFinset v, branchMassNat F H T v w : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    rfl
  rw [hcast]
  have hcastAdd : ((∑ w ∈ T.neighborFinset v, branchMassNat F H T v w : ℕ) : ℝ) +
      (blockRank F (H : StampedSubgraph G S) Cv : ℝ) =
      (stampedRank F (H : StampedSubgraph G S) : ℝ) := by
    exact_mod_cast hNatAdd
  exact hcastAdd

lemma branchMass_add_opposite_le
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts)
    (hTtree : T.IsTree) {v w : H.1.sub.verts} (hvw : T.Adj v w) :
    branchMass F H T v w + branchMass F H T w v ≤
      (stampedRank F (H : StampedSubgraph G S) : ℝ) + 1 := by
  classical
  have h := branchMassNat_add_opposite_le F H T hTtree hvw
  simp only [branchMass]
  exact_mod_cast h

lemma exists_branch_split_of_small_blocks
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hTtree : T.IsTree)
    (hg5 : 5 ≤ stampedRank F (H : StampedSubgraph G S))
    (hsmall : ∀ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
      (blockRank F (H : StampedSubgraph G S) C : ℝ) <
        (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5) :
    ∃ (v : H.1.sub.verts) (U : Finset H.1.sub.verts),
      U ⊆ T.neighborFinset v ∧
      (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5 ≤
        ∑ w ∈ U, branchMass F H T v w ∧
      (∑ w ∈ U, branchMass F H T v w) ≤
        3 * ((stampedRank F (H : StampedSubgraph G S) : ℝ) / 5) ∧
      (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5 ≤
        ∑ w ∈ T.neighborFinset v \ U, branchMass F H T v w := by
  classical
  let g : ℝ := (stampedRank F (H : StampedSubgraph G S) : ℝ)
  let t : ℝ := g / 5
  have hg5R : (5 : ℝ) ≤ g := by
    dsimp [g]
    exact_mod_cast hg5
  have hgpos : 0 < g := by linarith
  have ht : 0 < t := by
    dsimp [t]
    exact div_pos hgpos (by norm_num)
  have hnonneg : ∀ v w, T.Adj v w → 0 ≤ branchMass F H T v w := by
    intro v w _
    dsimp [branchMass]
    exact Nat.cast_nonneg _
  have h4 : ∀ v, 4 * t ≤ ∑ w ∈ T.neighborFinset v, branchMass F H T v w := by
    intro v
    let Cv := (blockGraph (H : StampedSubgraph G S)).connectedComponentMk v
    have hAdd := sum_branchMass_neighbors_add_blockRank F H T hTle hTtree v
    have hlt : (blockRank F (H : StampedSubgraph G S) Cv : ℝ) < t := hsmall Cv
    have h4t : 4 * t = g - t := by dsimp [t]; ring
    rw [h4t]
    have hAdd' : (∑ w ∈ T.neighborFinset v, branchMass F H T v w) +
        (blockRank F (H : StampedSubgraph G S) Cv : ℝ) = g := by
      simpa [g] using hAdd
    linarith
  have h6 : ∀ v w, T.Adj v w → branchMass F H T v w + branchMass F H T w v ≤ 6 * t := by
    intro v w hvw
    have hle := branchMass_add_opposite_le F H T hTtree hvw
    have h6t : 6 * t = (6 / 5) * g := by dsimp [t]; ring
    have hbound : g + 1 ≤ 6 * t := by
      rw [h6t]
      linarith
    have hle' : branchMass F H T v w + branchMass F H T w v ≤ g + 1 := by
      simpa [g] using hle
    linarith
  obtain ⟨v, U, hU, h1, h2, h3⟩ :=
    tree_branch_splitting T (fun v w => branchMass F H T v w) ht hTtree hnonneg h4 h6
  exact ⟨v, U, hU, h1, h2, h3⟩


noncomputable def branchVertices (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v : H.1.sub.verts) (U : Finset H.1.sub.verts) : Set V :=
  (fun x : H.1.sub.verts => (x : V)) '' branchSet T v U

lemma branchVertices_subset (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v : H.1.sub.verts) (U : Finset H.1.sub.verts) :
    branchVertices H T v U ⊆ H.1.sub.verts := by
  rintro x ⟨y, hy, rfl⟩
  exact y.2

lemma preimage_branchVertices (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v : H.1.sub.verts) (U : Finset H.1.sub.verts) :
    {x : H.1.sub.verts | (x : V) ∈ branchVertices H T v U} = branchSet T v U := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hyx : y = x := Subtype.ext hxy
    subst hyx
    exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

noncomputable def branchInduced (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v : H.1.sub.verts) (U : Finset H.1.sub.verts) :
    StampedSubgraph G S :=
  (H : StampedSubgraph G S).induce (branchVertices H T v U)
    (branchVertices_subset H T v U)

lemma branchInduced_isConnected
    (H : ConnStampedSubgraph G S) (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hTtree : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    (branchInduced H T v U).IsConnected := by
  classical
  let S := branchSet T v U
  have hTconn : (T.induce S).Connected := branchSet_connected_induce T hTtree v U hU
  have hleInd : T.induce S ≤ H.1.sub.coe.induce S := by
    intro x y hxy
    exact hTle hxy
  have hHconn : (H.1.sub.coe.induce S).Connected := hTconn.mono hleInd
  dsimp [S] at hHconn
  let e := SimpleGraph.Subgraph.coeInduceIso (G' := H.1.sub)
    (branchVertices H T v U) (branchVertices_subset H T v U)
  have htarget : (H.1.sub.coe.induce
      {x : H.1.sub.verts | (x : V) ∈ branchVertices H T v U}).Connected := by
    rw [preimage_branchVertices]
    exact hHconn
  have hsource : (H.1.sub.induce (branchVertices H T v U)).coe.Connected :=
    e.connected_iff.mpr htarget
  have hsubconn : (H.1.sub.induce (branchVertices H T v U)).Connected := ⟨hsource⟩
  change (H.1.sub.induce (branchVertices H T v U)).Connected
  exact hsubconn


lemma branchVertices_union_compl (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hT : T.IsTree) (v : H.1.sub.verts)
    (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    branchVertices H T v U ∪ branchVertices H T v (T.neighborFinset v \ U)
      = H.1.sub.verts := by
  classical
  rw [branchVertices, branchVertices, ← Set.image_union]
  rw [branchSet_union_compl T hT v U hU]
  rw [Set.image_univ]
  exact Subtype.range_val

lemma branchVertices_inter_compl (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hT : T.IsTree) (v : H.1.sub.verts)
    (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    branchVertices H T v U ∩ branchVertices H T v (T.neighborFinset v \ U)
      = {(v : V)} := by
  classical
  rw [branchVertices, branchVertices, ← Set.image_inter Subtype.val_injective]
  rw [branchSet_inter_compl T hT v U hU]
  exact Set.image_singleton


lemma subgraph_connected_of_connected_subgraph
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (K K0 : G.Subgraph)
    (hK0conn : K0.Connected)
    (hK0le : K0 ≤ K)
    (hattach : ∀ x ∈ K.verts, x ∈ K0.verts ∨ ∃ y ∈ K0.verts, K.Adj x y) :
    K.Connected := by
  classical
  obtain ⟨s0, hs0⟩ :=
    (SimpleGraph.connected_iff_exists_forall_reachable K0.coe).mp hK0conn.coe
  let s0K : K.verts := ⟨s0.1, hK0le.1 s0.2⟩
  let f : K0.coe →g K.coe :=
    { toFun := fun z => ⟨z.1, hK0le.1 z.2⟩
      map_rel' := by
        intro a b hab
        exact hK0le.2 hab }
  have hreachK0 : ∀ x (hx : x ∈ K0.verts), K.coe.Reachable s0K ⟨x, hK0le.1 hx⟩ := by
    intro x hx
    obtain ⟨p⟩ := hs0 ⟨x, hx⟩
    exact ⟨p.map f⟩
  rw [SimpleGraph.Subgraph.connected_iff']
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨s0K, ?_⟩
  intro x
  by_cases hx : x.1 ∈ K0.verts
  · have h := hreachK0 x.1 hx
    have hxeq : (⟨x.1, hK0le.1 hx⟩ : K.verts) = x := Subtype.ext rfl
    rw [hxeq] at h
    exact h
  · rcases hattach x.1 x.2 with hxK0 | ⟨y, hyK0, hxy⟩
    · exact (hx hxK0).elim
    · have h := hreachK0 y hyK0
      have hAdj : K.coe.Adj (⟨y, hK0le.1 hyK0⟩ : K.verts) x := K.adj_symm hxy
      exact h.trans hAdj.reachable


noncomputable def secondSideEdgeSet (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v : H.1.sub.verts) (U : Finset H.1.sub.verts) :
    Set (Sym2 V) :=
  (branchInduced H T v (T.neighborFinset v \ U)).sub.edgeSet

noncomputable def firstSideEdgeSet (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v : H.1.sub.verts) (U : Finset H.1.sub.verts) :
    Set (Sym2 V) :=
  H.1.sub.edgeSet \ secondSideEdgeSet H T v U

lemma secondSideEdgeSet_subset (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v : H.1.sub.verts) (U : Finset H.1.sub.verts) :
    secondSideEdgeSet H T v U ⊆ H.1.sub.edgeSet := by
  intro e he
  dsimp [secondSideEdgeSet] at he
  have hle := StampedSubgraph.induce_le (H : StampedSubgraph G S)
    (branchVertices H T v (T.neighborFinset v \ U))
    (branchVertices_subset H T v (T.neighborFinset v \ U))
  exact (SimpleGraph.Subgraph.edgeSet_mono hle.1) he

lemma firstSideEdgeSet_subset (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v : H.1.sub.verts) (U : Finset H.1.sub.verts) :
    firstSideEdgeSet H T v U ⊆ H.1.sub.edgeSet := by
  intro e he
  exact (Set.mem_sdiff e).mp he |>.1

lemma mem_secondSideEdgeSet_mk_iff (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v : H.1.sub.verts) (U : Finset H.1.sub.verts)
    (x y : V) :
    s(x, y) ∈ secondSideEdgeSet H T v U ↔
      s(x, y) ∈ H.1.sub.edgeSet ∧
        x ∈ branchVertices H T v (T.neighborFinset v \ U) ∧
        y ∈ branchVertices H T v (T.neighborFinset v \ U) := by
  classical
  dsimp [secondSideEdgeSet, branchInduced]
  simp only [SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Subgraph.induce_adj]
  constructor
  · rintro ⟨hx, hy, hAdj⟩
    exact ⟨hAdj, hx, hy⟩
  · rintro ⟨hAdj, hx, hy⟩
    exact ⟨hx, hy, hAdj⟩

lemma mem_secondSideEdgeSet_iff (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v : H.1.sub.verts) (U : Finset H.1.sub.verts)
    (e : Sym2 V) :
    e ∈ secondSideEdgeSet H T v U ↔
      e ∈ H.1.sub.edgeSet ∧
        e.out.1 ∈ branchVertices H T v (T.neighborFinset v \ U) ∧
        e.out.2 ∈ branchVertices H T v (T.neighborFinset v \ U) := by
  classical
  have h := mem_secondSideEdgeSet_mk_iff H T v U e.out.1 e.out.2
  simpa [e.out_eq] using h


lemma mem_verts_of_mem_edgeSet (H : StampedSubgraph G S) {e : Sym2 V}
    (he : e ∈ H.sub.edgeSet) {x : V} (hx : x ∈ e) : x ∈ H.sub.verts := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
      simp only [SimpleGraph.Subgraph.mem_edgeSet] at he
      have hx' : x = a ∨ x = b := by simpa [Sym2.mem_iff] using hx
      rcases hx' with rfl | rfl
      · exact H.sub.edge_vert he
      · exact H.sub.edge_vert he.symm

noncomputable def firstSideVertices (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v : H.1.sub.verts) (U : Finset H.1.sub.verts) :
    Set V :=
  branchVertices H T v U ∪
    { x : V | ∃ e ∈ firstSideEdgeSet H T v U, x ∈ e }

lemma firstSideVertices_subset (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v : H.1.sub.verts) (U : Finset H.1.sub.verts) :
    firstSideVertices H T v U ⊆ H.1.sub.verts := by
  intro x hx
  rcases hx with hx | ⟨e, he, hxe⟩
  · exact branchVertices_subset H T v U hx
  · have heH : e ∈ H.1.sub.edgeSet := firstSideEdgeSet_subset H T v U he
    exact mem_verts_of_mem_edgeSet (H.1) heH hxe

noncomputable def firstSideSubgraph (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v : H.1.sub.verts) (U : Finset H.1.sub.verts) :
    G.Subgraph where
  verts := firstSideVertices H T v U
  Adj := fun x y => s(x, y) ∈ firstSideEdgeSet H T v U
  adj_sub := by
    intro x y h
    have hH : s(x, y) ∈ H.1.sub.edgeSet := firstSideEdgeSet_subset H T v U h
    have hAdj : H.1.sub.Adj x y := (SimpleGraph.Subgraph.mem_edgeSet).mp hH
    exact H.1.sub.adj_sub hAdj
  edge_vert := by
    intro x y h
    exact Or.inr ⟨s(x, y), h, by simp⟩
  symm := ⟨by
    intro x y h
    simpa [Sym2.eq_swap] using h⟩

lemma firstSideSubgraph_le (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v : H.1.sub.verts) (U : Finset H.1.sub.verts) :
    firstSideSubgraph H T v U ≤ H.1.sub := by
  refine ⟨firstSideVertices_subset H T v U, ?_⟩
  intro x y h
  have hH : s(x, y) ∈ H.1.sub.edgeSet := firstSideEdgeSet_subset H T v U h
  exact (SimpleGraph.Subgraph.mem_edgeSet).mp hH

lemma firstSideSubgraph_edgeSet (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v : H.1.sub.verts) (U : Finset H.1.sub.verts) :
    (firstSideSubgraph H T v U).edgeSet = firstSideEdgeSet H T v U := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ x y =>
      simp [SimpleGraph.Subgraph.mem_edgeSet, firstSideSubgraph]


lemma firstSideVertices_attach (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hT : T.IsTree) (v : H.1.sub.verts)
    (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) {x : V}
    (hx : x ∈ firstSideVertices H T v U) :
    x ∈ branchVertices H T v U ∨
      ∃ y ∈ branchVertices H T v U, (firstSideSubgraph H T v U).Adj x y := by
  classical
  rcases hx with hx1 | ⟨e, he, hxe⟩
  · exact Or.inl hx1
  · by_cases hx1 : x ∈ branchVertices H T v U
    · exact Or.inl hx1
    · right
      have heH : e ∈ H.1.sub.edgeSet := firstSideEdgeSet_subset H T v U he
      have hxH : x ∈ H.1.sub.verts := mem_verts_of_mem_edgeSet (H.1) heH hxe
      have hx2 : x ∈ branchVertices H T v (T.neighborFinset v \ U) := by
        have hunion := branchVertices_union_compl H T hT v U hU
        have hmem : x ∈ branchVertices H T v U ∪
            branchVertices H T v (T.neighborFinset v \ U) := by
          rw [hunion]
          exact hxH
        exact ((Set.mem_union x _ _).mp hmem).resolve_left hx1
      induction e using Sym2.ind with
      | _ a b =>
          have hxab : x = a ∨ x = b := by simpa [Sym2.mem_iff] using hxe
          rcases hxab with hxa | hxb
          · subst x
            by_cases hb1 : b ∈ branchVertices H T v U
            · refine ⟨b, hb1, ?_⟩
              exact he
            · have hbH : b ∈ H.1.sub.verts :=
                mem_verts_of_mem_edgeSet (H.1) heH (by simp)
              have hb2 : b ∈ branchVertices H T v (T.neighborFinset v \ U) := by
                have hunion := branchVertices_union_compl H T hT v U hU
                have hmem : b ∈ branchVertices H T v U ∪
                    branchVertices H T v (T.neighborFinset v \ U) := by
                  rw [hunion]
                  exact hbH
                exact ((Set.mem_union b _ _).mp hmem).resolve_left hb1
              have he2 : s(a, b) ∈ secondSideEdgeSet H T v U :=
                (mem_secondSideEdgeSet_mk_iff H T v U a b).mpr ⟨heH, hx2, hb2⟩
              exfalso
              exact ((Set.mem_sdiff (s(a, b))).mp he).2 he2
          · subst x
            by_cases ha1 : a ∈ branchVertices H T v U
            · refine ⟨a, ha1, ?_⟩
              have hba : s(b, a) ∈ firstSideEdgeSet H T v U := by
                simpa [Sym2.eq_swap] using he
              exact hba
            · have haH : a ∈ H.1.sub.verts :=
                mem_verts_of_mem_edgeSet (H.1) heH (by simp)
              have ha2 : a ∈ branchVertices H T v (T.neighborFinset v \ U) := by
                have hunion := branchVertices_union_compl H T hT v U hU
                have hmem : a ∈ branchVertices H T v U ∪
                    branchVertices H T v (T.neighborFinset v \ U) := by
                  rw [hunion]
                  exact haH
                exact ((Set.mem_union a _ _).mp hmem).resolve_left ha1
              have he2 : s(a, b) ∈ secondSideEdgeSet H T v U :=
                (mem_secondSideEdgeSet_mk_iff H T v U a b).mpr ⟨heH, ha2, hx2⟩
              exfalso
              exact ((Set.mem_sdiff (s(a, b))).mp he).2 he2


lemma mem_first_of_both_mem_first (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hT : T.IsTree) (v : H.1.sub.verts)
    (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) {x y : V}
    (hx : x ∈ branchVertices H T v U) (hy : y ∈ branchVertices H T v U)
    (hxy : H.1.sub.Adj x y) :
    s(x, y) ∈ firstSideEdgeSet H T v U := by
  classical
  have heH : s(x, y) ∈ H.1.sub.edgeSet := (SimpleGraph.Subgraph.mem_edgeSet).mpr hxy
  have hnot2 : s(x, y) ∉ secondSideEdgeSet H T v U := by
    intro he2
    have h2 := (mem_secondSideEdgeSet_mk_iff H T v U x y).mp he2
    have hx2 : x ∈ branchVertices H T v (T.neighborFinset v \ U) := h2.2.1
    have hy2 : y ∈ branchVertices H T v (T.neighborFinset v \ U) := h2.2.2
    have hxinter : x ∈ branchVertices H T v U ∩
        branchVertices H T v (T.neighborFinset v \ U) := ⟨hx, hx2⟩
    have hyinter : y ∈ branchVertices H T v U ∩
        branchVertices H T v (T.neighborFinset v \ U) := ⟨hy, hy2⟩
    have hxsing : x ∈ ({(v : V)} : Set V) := by
      rw [← branchVertices_inter_compl H T hT v U hU]
      exact hxinter
    have hysing : y ∈ ({(v : V)} : Set V) := by
      rw [← branchVertices_inter_compl H T hT v U hU]
      exact hyinter
    have hxv : x = v := by simpa using hxsing
    have hyv : y = v := by simpa using hysing
    exact hxy.ne (hxv.trans hyv.symm)
  exact (Set.mem_sdiff (s(x, y))).mpr ⟨heH, hnot2⟩

lemma firstSideSubgraph_connected (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    (firstSideSubgraph H T v U).Connected := by
  classical
  let K0 : G.Subgraph := H.1.sub.induce (branchVertices H T v U)
  have hK0conn : K0.Connected := by
    have h := branchInduced_isConnected H T hTle hT v U hU
    change (H.1.sub.induce (branchVertices H T v U)).Connected at h
    exact h
  have hK0le : K0 ≤ firstSideSubgraph H T v U := by
    refine ⟨?_, ?_⟩
    · intro x hx
      exact Or.inl hx
    · intro x y hxy
      have hK0adj : K0.Adj x y := hxy
      rw [SimpleGraph.Subgraph.induce_adj] at hK0adj
      rcases hK0adj with ⟨hx, hy, hxy'⟩
      exact mem_first_of_both_mem_first H T hT v U hU hx hy hxy'
  have hattach : ∀ x ∈ (firstSideSubgraph H T v U).verts,
      x ∈ K0.verts ∨ ∃ y ∈ K0.verts, (firstSideSubgraph H T v U).Adj x y := by
    intro x hx
    have h := firstSideVertices_attach H T hT v U hU hx
    simpa [K0] using h
  exact subgraph_connected_of_connected_subgraph (firstSideSubgraph H T v U) K0
    hK0conn hK0le hattach

noncomputable def firstSideStamped (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v : H.1.sub.verts) (U : Finset H.1.sub.verts) :
    StampedSubgraph G S :=
  H.1.ofSubgraph (firstSideSubgraph H T v U) (firstSideSubgraph_le H T v U)



noncomputable def firstSideConnected (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    ConnStampedSubgraph G S :=
  ConnStampedSubgraph.mk (firstSideStamped H T v U)
    (by
      change (firstSideSubgraph H T v U).Connected
      exact firstSideSubgraph_connected H T hTle hT v U hU)

noncomputable def secondSideConnected (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    ConnStampedSubgraph G S :=
  ConnStampedSubgraph.mk (branchInduced H T v (T.neighborFinset v \ U))
    (by
      have hU2 : T.neighborFinset v \ U ⊆ T.neighborFinset v := Finset.sdiff_subset
      exact branchInduced_isConnected H T hTle hT v (T.neighborFinset v \ U) hU2)

lemma firstSideConnected_edgeSet (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    (firstSideConnected H T hTle hT v U hU).1.sub.edgeSet =
      firstSideEdgeSet H T v U := by
  simp [firstSideConnected, firstSideStamped, firstSideSubgraph_edgeSet]

lemma secondSideConnected_edgeSet (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    (secondSideConnected H T hTle hT v U hU).1.sub.edgeSet =
      secondSideEdgeSet H T v U := by
  rfl

lemma firstSideEdgeSet_union_secondSideEdgeSet (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v : H.1.sub.verts) (U : Finset H.1.sub.verts) :
    firstSideEdgeSet H T v U ∪ secondSideEdgeSet H T v U = H.1.sub.edgeSet := by
  ext e
  constructor
  · rintro (h | h)
    · exact firstSideEdgeSet_subset H T v U h
    · exact secondSideEdgeSet_subset H T v U h
  · intro he
    by_cases h2 : e ∈ secondSideEdgeSet H T v U
    · exact Or.inr h2
    · exact Or.inl ((Set.mem_sdiff e).mpr ⟨he, h2⟩)

lemma firstSideEdgeSet_disjoint_secondSideEdgeSet (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v : H.1.sub.verts) (U : Finset H.1.sub.verts) :
    Disjoint (firstSideEdgeSet H T v U) (secondSideEdgeSet H T v U) := by
  rw [Set.disjoint_left]
  intro e he1 he2
  exact ((Set.mem_sdiff e).mp he1).2 he2


lemma image_induce_edgeSet_eq {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (S : Set W) :
    (Sym2.map (Subtype.val : S → W)) '' (T.induce S).edgeSet =
      { e : Sym2 W | e ∈ T.edgeSet ∧ ∀ x ∈ e, x ∈ S } := by
  ext e
  constructor
  · rintro ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ a b =>
        have hAdj : (T.induce S).Adj a b := (SimpleGraph.mem_edgeSet (T.induce S)).mp he'
        rw [SimpleGraph.induce_adj] at hAdj
        constructor
        · exact (SimpleGraph.mem_edgeSet T).mpr hAdj
        · intro x hx
          simp only [Sym2.map_mk, Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact a.2
          · exact b.2
  · rintro ⟨heT, hS⟩
    induction e using Sym2.ind with
    | _ a b =>
        have ha : a ∈ S := hS a (by simp)
        have hb : b ∈ S := hS b (by simp)
        refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, ?_⟩
        · rw [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
          exact (SimpleGraph.mem_edgeSet T).mp heT
        · simp


section CycleRankCounting
variable {W : Type*} [Fintype W] [DecidableEq W]

lemma Subgraph_mem_verts_of_mem_edgeSet {K : SimpleGraph W} (B : K.Subgraph)
    {e : Sym2 W} (he : e ∈ B.edgeSet) {x : W} (hx : x ∈ e) : x ∈ B.verts := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
      simp only [SimpleGraph.Subgraph.mem_edgeSet] at he
      have hx' : x = a ∨ x = b := by simpa [Sym2.mem_iff] using hx
      rcases hx' with rfl | rfl
      · exact B.edge_vert he
      · exact B.edge_vert (B.adj_symm he)

lemma sum_cycleRank_le_cycleRank_of_subgraphs
    {K : SimpleGraph W} [DecidableRel K.Adj]
    (hKconn : K.Connected)
    {ι : Type*} [Fintype ι] (B : ι → K.Subgraph)
    (hBconn : ∀ i, (B i).Connected)
    (hBdisj : ∀ i j, i ≠ j → Disjoint (B i).edgeSet (B j).edgeSet) :
    (∑ i, ((B i).edgeSet.ncard + 1 - Nat.card (B i).verts))
      ≤ K.edgeSet.ncard + 1 - Nat.card W := by
  classical
  obtain ⟨T, hTle, hTtree⟩ := hKconn.exists_isTree_le
  have hTcard : T.edgeSet.ncard + 1 = Nat.card W := hTtree.ncard_edgeSet_add_one
  have hTiCard : ∀ i, ((T.induce (B i).verts).edgeSet.ncard + 1
      ≤ Nat.card (B i).verts) := by
    intro i
    haveI : Nonempty (B i).verts := (hBconn i).coe.nonempty
    have hA : (T.induce (B i).verts).IsAcyclic := hTtree.isAcyclic.induce (B i).verts
    exact hA.ncard_edgeSet_add_one_le_card
  have hInterLe : ∀ i, ((B i).edgeSet ∩ T.edgeSet).ncard
      ≤ (T.induce (B i).verts).edgeSet.ncard := by
    intro i
    have himg := image_induce_edgeSet_eq T (B i).verts
    have hcard := Set.ncard_image_of_injective
      ((T.induce (B i).verts).edgeSet)
      (Sym2.map.injective (Subtype.val_injective : Function.Injective (Subtype.val : (B i).verts → W)))
    have hsub : (B i).edgeSet ∩ T.edgeSet ⊆
        (Sym2.map (Subtype.val : (B i).verts → W)) '' (T.induce (B i).verts).edgeSet := by
      intro e he
      rw [himg]
      refine ⟨he.2, ?_⟩
      intro x hx
      exact Subgraph_mem_verts_of_mem_edgeSet (B i) he.1 hx
    calc
      ((B i).edgeSet ∩ T.edgeSet).ncard
          ≤ ((Sym2.map (Subtype.val : (B i).verts → W)) ''
              (T.induce (B i).verts).edgeSet).ncard := Set.ncard_le_ncard hsub
      _ = (T.induce (B i).verts).edgeSet.ncard := hcard
  have hRankLe : ∀ i, ((B i).edgeSet.ncard + 1 - Nat.card (B i).verts)
      ≤ ((B i).edgeSet \ T.edgeSet).ncard := by
    intro i
    have hcardLe := hTiCard i
    have hInter := hInterLe i
    have hUnionEq : (B i).edgeSet \ T.edgeSet =
        (B i).edgeSet \ ((B i).edgeSet ∩ T.edgeSet) := by
      ext e
      simp only [Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    rw [hUnionEq, Set.ncard_sdiff (Set.inter_subset_left)]
    omega
  have hdisj : Pairwise (fun i j => Disjoint ((B i).edgeSet \ T.edgeSet) ((B j).edgeSet \ T.edgeSet)) := by
    intro i j hij
    have h := hBdisj i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    exact Set.disjoint_left.mp h hei.1 hej.1
  have hUnionSubset : (⋃ i, (B i).edgeSet \ T.edgeSet) ⊆ K.edgeSet \ T.edgeSet := by
    intro e he
    rw [Set.mem_iUnion] at he
    obtain ⟨i, hei⟩ := he
    exact ⟨SimpleGraph.Subgraph.edgeSet_subset (B i) hei.1, hei.2⟩
  have hUnionCard : (⋃ i, (B i).edgeSet \ T.edgeSet).ncard ≤
      (K.edgeSet \ T.edgeSet).ncard := Set.ncard_le_ncard hUnionSubset
  have hUnionEq : (⋃ i, (B i).edgeSet \ T.edgeSet).ncard =
      ∑ i, ((B i).edgeSet \ T.edgeSet).ncard := by
    rw [ncard_iUnion_of_finite (s := fun i => (B i).edgeSet \ T.edgeSet)
      (by intro i; exact Set.toFinite _) hdisj]
    rw [finsum_eq_sum_of_fintype]
  have hKcycle : (K.edgeSet \ T.edgeSet).ncard = K.edgeSet.ncard + 1 - Nat.card W := by
    rw [Set.ncard_sdiff (SimpleGraph.edgeSet_mono hTle)]
    omega
  calc
    (∑ i, ((B i).edgeSet.ncard + 1 - Nat.card (B i).verts))
        ≤ ∑ i, ((B i).edgeSet \ T.edgeSet).ncard :=
      Finset.sum_le_sum (fun i _ => hRankLe i)
    _ = (⋃ i, (B i).edgeSet \ T.edgeSet).ncard := hUnionEq.symm
    _ ≤ (K.edgeSet \ T.edgeSet).ncard := hUnionCard
    _ = K.edgeSet.ncard + 1 - Nat.card W := hKcycle


end CycleRankCounting

section MapSubgraph
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma subgraph_map_top_cycleRank {L : SimpleGraph A} {K : SimpleGraph B}
    (f : L →g K) (hf : Function.Injective f) :
    ((⊤ : L.Subgraph).map f).edgeSet.ncard + 1 -
        Nat.card ((⊤ : L.Subgraph).map f).verts
      = L.edgeSet.ncard + 1 - Nat.card A := by
  classical
  let F := (⊤ : L.Subgraph).map f
  have hverts : F.verts = Set.range f := by
    simp [F, SimpleGraph.Subgraph.map]
  have hedges : F.edgeSet = Sym2.map f '' L.edgeSet := by
    simp [F, SimpleGraph.Subgraph.edgeSet_map]
  have hVcard : Nat.card F.verts = Nat.card A := by
    rw [hverts, Nat.card_coe_set_eq]
    exact Set.ncard_range_of_injective hf
  have hEcard : F.edgeSet.ncard = L.edgeSet.ncard := by
    rw [hedges]
    exact Set.ncard_image_of_injective _ (Sym2.map.injective hf)
  rw [hVcard, hEcard]

lemma subgraph_map_top_connected {L : SimpleGraph A} {K : SimpleGraph B}
    (f : L →g K) (hf : Function.Injective f) (hL : L.Connected) :
    ((⊤ : L.Subgraph).map f).Connected := by
  classical
  let F := (⊤ : L.Subgraph).map f
  have hverts : F.verts = Set.range f := by
    simp [F, SimpleGraph.Subgraph.map]
  let g : L →g F.coe :=
    { toFun := fun x => ⟨f x, by
        rw [hverts]
        exact ⟨x, rfl⟩⟩
      map_rel' := by
        intro x y hxy
        change F.Adj (f x) (f y)
        exact ⟨x, y, hxy, rfl, rfl⟩ }
  have hsurj : Function.Surjective g := by
    intro z
    have hz : z.1 ∈ Set.range f := by
      simpa [hverts] using z.2
    obtain ⟨x, hx⟩ := hz
    refine ⟨x, ?_⟩
    exact Subtype.ext hx
  rw [SimpleGraph.Subgraph.connected_iff']
  exact hL.map g hsurj


end MapSubgraph

noncomputable def firstSideBlockHom
    (H : ConnStampedSubgraph G S) (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (hC : ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w) :
    C.toSimpleGraph →g (firstSideConnected H T hTle hT v U hU).1.sub.coe := by
  classical
  let w := Classical.choose hC
  have hw : w ∈ U ∧ v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w := Classical.choose_spec hC
  have hwU : w ∈ U := hw.1
  have hCw : C.supp ⊆ treeBranch T v w := hw.2.2
  refine
    { toFun := fun x => ?_
      map_rel' := ?_ }
  · have hxBranch : (x : H.1.sub.verts) ∈ branchSet T v U := by
      simp only [branchSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
      exact Or.inr ⟨w, hwU, hCw x.2⟩
    exact ⟨(x.1 : V), Or.inl ⟨x.1, hxBranch, rfl⟩⟩
  · intro x y hxy
    have hblockAdj : (blockGraph (H : StampedSubgraph G S)).Adj x.1 y.1 := by
      exact (SimpleGraph.ConnectedComponent.toSimpleGraph_adj C x.2 y.2).mp hxy
    have hHadj : H.1.sub.Adj x.1 y.1 := by
      have hle : blockGraph (H : StampedSubgraph G S) ≤ H.1.sub.coe := by
        dsimp [blockGraph]
        exact SimpleGraph.deleteEdges_le _
      exact hle hblockAdj
    have hxB : x.1 ∈ branchSet T v U := by
      simp only [branchSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
      exact Or.inr ⟨w, hwU, hCw x.2⟩
    have hyB : y.1 ∈ branchSet T v U := by
      simp only [branchSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
      exact Or.inr ⟨w, hwU, hCw y.2⟩
    have hxV : (x.1 : V) ∈ branchVertices H T v U := ⟨x.1, hxB, rfl⟩
    have hyV : (y.1 : V) ∈ branchVertices H T v U := ⟨y.1, hyB, rfl⟩
    have hedge : s((x.1 : V), (y.1 : V)) ∈ firstSideEdgeSet H T v U :=
      mem_first_of_both_mem_first H T hT v U hU hxV hyV hHadj
    change s((x.1 : V), (y.1 : V)) ∈ firstSideEdgeSet H T v U
    exact hedge


lemma firstSideBlockHom_injective
    (H : ConnStampedSubgraph G S) (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (hC : ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w) :
    Function.Injective (firstSideBlockHom H T hTle hT v U hU C hC) := by
  classical
  intro x y h
  have hV : (x.1 : V) = (y.1 : V) := by
    have h' := congrArg
      (fun z : (firstSideConnected H T hTle hT v U hU).1.sub.verts => (z : V)) h
    simpa [firstSideBlockHom] using h'
  exact Subtype.ext (Subtype.ext hV)

noncomputable def firstSideBlockSubgraph
    (H : ConnStampedSubgraph G S) (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (hC : ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w) :
    (firstSideConnected H T hTle hT v U hU).1.sub.coe.Subgraph :=
  (⊤ : C.toSimpleGraph.Subgraph).map (firstSideBlockHom H T hTle hT v U hU C hC)

lemma firstSideBlockSubgraph_connected
    (H : ConnStampedSubgraph G S) (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (hC : ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w) :
    (firstSideBlockSubgraph H T hTle hT v U hU C hC).Connected := by
  classical
  have hL : C.toSimpleGraph.Connected :=
    SimpleGraph.ConnectedComponent.connected_toSimpleGraph C
  exact subgraph_map_top_connected (firstSideBlockHom H T hTle hT v U hU C hC)
    (firstSideBlockHom_injective H T hTle hT v U hU C hC) hL

lemma firstSideBlockSubgraph_cycleRank
    (H : ConnStampedSubgraph G S) (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (hC : ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w) :
    (firstSideBlockSubgraph H T hTle hT v U hU C hC).edgeSet.ncard + 1 -
        Nat.card (firstSideBlockSubgraph H T hTle hT v U hU C hC).verts
      = (C.toSimpleGraph).edgeSet.ncard + 1 - Nat.card C := by
  exact subgraph_map_top_cycleRank (firstSideBlockHom H T hTle hT v U hU C hC)
    (firstSideBlockHom_injective H T hTle hT v U hU C hC)

lemma firstSideBlockSubgraph_verts_disjoint
    (H : ConnStampedSubgraph G S) (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    {C D : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent} (hCD : C ≠ D)
    (hC : ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
    (hD : ∃ w ∈ U, v ∉ D.supp ∧ D.supp ⊆ treeBranch T v w) :
    Disjoint (firstSideBlockSubgraph H T hTle hT v U hU C hC).verts
      (firstSideBlockSubgraph H T hTle hT v U hU D hD).verts := by
  classical
  rw [Set.disjoint_left]
  intro z hzC hzD
  have hvertsC : (firstSideBlockSubgraph H T hTle hT v U hU C hC).verts =
      Set.range (firstSideBlockHom H T hTle hT v U hU C hC) := by
    simp [firstSideBlockSubgraph, SimpleGraph.Subgraph.map]
  have hvertsD : (firstSideBlockSubgraph H T hTle hT v U hU D hD).verts =
      Set.range (firstSideBlockHom H T hTle hT v U hU D hD) := by
    simp [firstSideBlockSubgraph, SimpleGraph.Subgraph.map]
  rw [hvertsC] at hzC
  rw [hvertsD] at hzD
  obtain ⟨x, rfl⟩ := hzC
  obtain ⟨y, hy⟩ := hzD
  have hV : (x.1 : V) = (y.1 : V) := by
    have h' := congrArg
      (fun z : (firstSideConnected H T hTle hT v U hU).1.sub.verts => (z : V)) hy
    simpa [firstSideBlockHom] using h'.symm
  have hxeq : x.1 = y.1 := Subtype.ext hV
  have hCmem : y.1 ∈ C.supp := by
    change y.1 ∈ (C : Set _)
    simpa [hxeq] using x.2
  have hdisj := (SimpleGraph.pairwise_disjoint_supp_connectedComponent
    (blockGraph (H : StampedSubgraph G S))) hCD
  exact Set.disjoint_left.mp hdisj hCmem y.2

lemma edgeSet_disjoint_of_verts_disjoint
    {K : SimpleGraph V} {B C : K.Subgraph}
    (h : Disjoint B.verts C.verts) :
    Disjoint B.edgeSet C.edgeSet := by
  classical
  rw [Set.disjoint_left]
  intro e heB heC
  have h1 : e.out.1 ∈ B.verts :=
    Subgraph_mem_verts_of_mem_edgeSet B heB (Sym2.out_fst_mem e)
  have h2 : e.out.1 ∈ C.verts :=
    Subgraph_mem_verts_of_mem_edgeSet C heC (Sym2.out_fst_mem e)
  exact Set.disjoint_left.mp h h1 h2

lemma firstSideBlockSubgraph_edgeSet_disjoint
    (H : ConnStampedSubgraph G S) (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    {C D : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent} (hCD : C ≠ D)
    (hC : ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
    (hD : ∃ w ∈ U, v ∉ D.supp ∧ D.supp ⊆ treeBranch T v w) :
    Disjoint (firstSideBlockSubgraph H T hTle hT v U hU C hC).edgeSet
      (firstSideBlockSubgraph H T hTle hT v U hU D hD).edgeSet :=
  edgeSet_disjoint_of_verts_disjoint
    (firstSideBlockSubgraph_verts_disjoint H T hTle hT v U hU hCD hC hD)



lemma sum_blockCycleRank_firstSide_le
    (H : ConnStampedSubgraph G S) (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    (∑ i : {C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent //
        ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w},
      ((i.1.toSimpleGraph).edgeSet.ncard + 1 - Nat.card i.1))
      ≤ cycleRank (firstSideConnected H T hTle hT v U hU).1 := by
  classical
  let K : StampedSubgraph G S := (firstSideConnected H T hTle hT v U hU).1
  let ι := {C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent //
        ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w}
  let B : ι → K.sub.coe.Subgraph := fun i =>
    firstSideBlockSubgraph H T hTle hT v U hU i.1 i.2
  have hKconn : K.sub.coe.Connected := (firstSideConnected H T hTle hT v U hU).2.coe
  have hBconn : ∀ i, (B i).Connected := by
    intro i
    exact firstSideBlockSubgraph_connected H T hTle hT v U hU i.1 i.2
  have hBdisj : ∀ i j, i ≠ j → Disjoint (B i).edgeSet (B j).edgeSet := by
    intro i j hij
    have hCD : i.1 ≠ j.1 := by
      intro h
      exact hij (Subtype.ext h)
    exact firstSideBlockSubgraph_edgeSet_disjoint H T hTle hT v U hU hCD i.2 j.2
  have hKcycle : K.sub.coe.edgeSet.ncard + 1 - Nat.card K.sub.verts = cycleRank K := by
    rw [cycleRank, edgeCount_eq_coe_edgeSet_ncard, vertexCount_eq_natCard]
  calc
    (∑ i : ι, ((i.1.toSimpleGraph).edgeSet.ncard + 1 - Nat.card i.1))
        = ∑ i : ι, ((B i).edgeSet.ncard + 1 - Nat.card (B i).verts) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (firstSideBlockSubgraph_cycleRank H T hTle hT v U hU i.1 i.2).symm
    _ ≤ K.sub.coe.edgeSet.ncard + 1 - Nat.card K.sub.verts :=
      sum_cycleRank_le_cycleRank_of_subgraphs hKconn B hBconn hBdisj
    _ = cycleRank K := hKcycle



lemma blockDistinguished_eq_ambientImage
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (hC : ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w) :
    blockDistinguished F (H : StampedSubgraph G S) C
      = (((Sym2.map (Subtype.val :
            (firstSideConnected H T hTle hT v U hU).1.sub.verts → V)) ''
          (firstSideBlockSubgraph H T hTle hT v U hU C hC).edgeSet)
          ∩ (F : Set (Sym2 V))).ncard := by
  classical
  let K : StampedSubgraph G S := (firstSideConnected H T hTle hT v U hU).1
  let B := firstSideBlockSubgraph H T hTle hT v U hU C hC
  let fC := firstSideBlockHom H T hTle hT v U hU C hC
  let gC : C → V := fun x => (x.1 : V)
  have hBedge : B.edgeSet = Sym2.map fC '' C.toSimpleGraph.edgeSet := by
    simp [B, firstSideBlockSubgraph, SimpleGraph.Subgraph.edgeSet_map, fC]
  have hcomp : (Subtype.val : K.sub.verts → V) ∘ fC = gC := by
    funext x
    rfl
  have hamb : (Sym2.map (Subtype.val : K.sub.verts → V) '' B.edgeSet) =
      Sym2.map gC '' C.toSimpleGraph.edgeSet := by
    rw [hBedge, Set.image_image]
    change (Sym2.map (Subtype.val : K.sub.verts → V) ∘ Sym2.map fC) ''
        C.toSimpleGraph.edgeSet = Sym2.map gC '' C.toSimpleGraph.edgeSet
    rw [← Sym2.map_comp, hcomp]
  have hinj : Function.Injective (Sym2.map gC) := by
    apply Sym2.map.injective
    intro x y h
    exact Subtype.ext (Subtype.ext h)
  have hBD : ((C.toSimpleGraph).edgeSet ∩
      {e | Sym2.map gC e ∈ (F : Set (Sym2 V))}).ncard =
      blockDistinguished F (H : StampedSubgraph G S) C := by
    unfold blockDistinguished
    congr 2
    ext e
    have hmap : Sym2.map (fun y : H.1.sub.verts => (y : V))
        (Sym2.map (fun x : C => (x.1 : H.1.sub.verts)) e) =
        Sym2.map gC e := by
      change (Sym2.map (fun y : H.1.sub.verts => (y : V)) ∘
        Sym2.map (fun x : C => (x.1 : H.1.sub.verts))) e = Sym2.map gC e
      rw [← Sym2.map_comp]
      rfl
    simp only [Set.mem_setOf_eq]
    rw [hmap]
    simp
  have himg : Sym2.map gC '' ((C.toSimpleGraph).edgeSet ∩
      {e | Sym2.map gC e ∈ (F : Set (Sym2 V))}) =
      (Sym2.map gC '' (C.toSimpleGraph).edgeSet) ∩ (F : Set (Sym2 V)) := by
    have h := Set.image_preimage_inter (Sym2.map gC) (C.toSimpleGraph).edgeSet
      (F : Set (Sym2 V))
    -- h : g '' (g ⁻¹' F ∩ S) = F ∩ g '' S
    -- Our set is S ∩ g⁻¹'F, which is the same as g⁻¹'F ∩ S.
    rw [Set.inter_comm (C.toSimpleGraph).edgeSet {e | Sym2.map gC e ∈ (F : Set (Sym2 V))}]
    exact h.trans (Set.inter_comm (F : Set (Sym2 V)) _)
  calc
    blockDistinguished F (H : StampedSubgraph G S) C
        = ((C.toSimpleGraph).edgeSet ∩
            {e | Sym2.map gC e ∈ (F : Set (Sym2 V))}).ncard := hBD.symm
    _ = (Sym2.map gC '' ((C.toSimpleGraph).edgeSet ∩
            {e | Sym2.map gC e ∈ (F : Set (Sym2 V))})).ncard :=
          (Set.ncard_image_of_injective _ hinj).symm
    _ = ((Sym2.map gC '' (C.toSimpleGraph).edgeSet) ∩ (F : Set (Sym2 V))).ncard := by rw [himg]
    _ = (((Sym2.map (Subtype.val : K.sub.verts → V) '' B.edgeSet) ∩
            (F : Set (Sym2 V))).ncard) := by rw [hamb]


lemma sum_ncard_le_ncard_of_pairwise_disjoint
    {α : Type*} [Fintype α] {ι : Type*} [Fintype ι]
    (s : ι → Set α) (t : Set α)
    (hdisj : ∀ i j, i ≠ j → Disjoint (s i) (s j))
    (hsub : ∀ i, s i ⊆ t) :
    ∑ i, (s i).ncard ≤ t.ncard := by
  classical
  have hUnion : (⋃ i, s i).ncard = ∑ i, (s i).ncard := by
    rw [ncard_iUnion_of_finite (s := s) (by intro i; exact Set.toFinite _) hdisj]
    rw [finsum_eq_sum_of_fintype]
  have hSub : (⋃ i, s i).ncard ≤ t.ncard :=
    Set.ncard_le_ncard (Set.iUnion_subset hsub)
  omega

lemma sum_blockDistinguished_firstSide_le
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        if (∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
        then blockDistinguished F (H : StampedSubgraph G S) C else 0)
      ≤ distinguishedCount F (firstSideConnected H T hTle hT v U hU).1 := by
  classical
  let K : StampedSubgraph G S := (firstSideConnected H T hTle hT v U hU).1
  let ι := {C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent //
      ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w}
  let B : ι → K.sub.coe.Subgraph := fun i =>
    firstSideBlockSubgraph H T hTle hT v U hU i.1 i.2
  let s : ι → Set (Sym2 V) := fun i =>
    (Sym2.map (Subtype.val : K.sub.verts → V) '' (B i).edgeSet) ∩ (F : Set (Sym2 V))
  let t : Set (Sym2 V) := K.sub.edgeSet ∩ (F : Set (Sym2 V))
  have hBdisj : ∀ i j, i ≠ j → Disjoint (B i).edgeSet (B j).edgeSet := by
    intro i j hij
    have hCD : i.1 ≠ j.1 := by
      intro h
      exact hij (Subtype.ext h)
    exact firstSideBlockSubgraph_edgeSet_disjoint H T hTle hT v U hU hCD i.2 j.2
  have hdisj : ∀ i j, i ≠ j → Disjoint (s i) (s j) := by
    intro i j hij
    have h1 : Disjoint (B i).edgeSet (B j).edgeSet := hBdisj i j hij
    have hinj : Function.Injective (Sym2.map (Subtype.val : K.sub.verts → V)) :=
      Sym2.map.injective Subtype.val_injective
    have h2 : Disjoint (Sym2.map (Subtype.val : K.sub.verts → V) '' (B i).edgeSet)
        (Sym2.map (Subtype.val : K.sub.verts → V) '' (B j).edgeSet) := by
      rw [Set.disjoint_left]
      intro e hei hej
      rcases hei with ⟨a, ha, rfl⟩
      rcases hej with ⟨b, hb, hbe⟩
      have hba : b = a := hinj hbe
      subst hba
      exact Set.disjoint_left.mp h1 ha hb
    rw [Set.disjoint_left]
    intro e hei hej
    exact Set.disjoint_left.mp h2 hei.1 hej.1
  have hsub : ∀ i, s i ⊆ t := by
    intro i e he
    rcases he with ⟨heImg, heF⟩
    refine ⟨?_, heF⟩
    have hB_sub : (B i).edgeSet ⊆ K.sub.coe.edgeSet :=
      SimpleGraph.Subgraph.edgeSet_subset (B i)
    have himg_sub : Sym2.map (Subtype.val : K.sub.verts → V) '' (B i).edgeSet ⊆
        Sym2.map (Subtype.val : K.sub.verts → V) '' K.sub.coe.edgeSet :=
      Set.image_mono hB_sub
    have hKimg : Sym2.map (Subtype.val : K.sub.verts → V) '' K.sub.coe.edgeSet =
        K.sub.edgeSet :=
      SimpleGraph.Subgraph.image_coe_edgeSet_coe K.sub
    have heK : e ∈ Sym2.map (Subtype.val : K.sub.verts → V) '' K.sub.coe.edgeSet :=
      himg_sub heImg
    rw [hKimg] at heK
    exact heK
  have hsum := sum_ncard_le_ncard_of_pairwise_disjoint s t hdisj hsub
  have hfilter : (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        if (∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
        then blockDistinguished F (H : StampedSubgraph G S) C else 0)
      = ∑ i : ι, blockDistinguished F (H : StampedSubgraph G S) i.1 := by
    rw [← Finset.sum_filter (s := Finset.univ)
      (p := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
        ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
      (f := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
        blockDistinguished F (H : StampedSubgraph G S) C)]
    rw [Finset.sum_subtype
      (s := Finset.univ.filter fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
        ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
      (p := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
        ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
      (by intro x; simp)
      (f := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
        blockDistinguished F (H : StampedSubgraph G S) C)]
  have hsum' : (∑ i : ι, blockDistinguished F (H : StampedSubgraph G S) i.1)
      ≤ distinguishedCount F K := by
    have hcard : (∑ i : ι, blockDistinguished F (H : StampedSubgraph G S) i.1)
        = ∑ i : ι, (s i).ncard := by
      apply Finset.sum_congr rfl
      intro i _
      exact blockDistinguished_eq_ambientImage F H T hTle hT v U hU i.1 i.2
    rw [hcard]
    simpa [t, K, distinguishedCount] using hsum
  rw [hfilter]
  simpa [K] using hsum'


lemma sum_blockMassTerm_eq_selected_blockRank
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    (∑ w ∈ U, blockMassTerm F H T v w)
      = ∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
          if (∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
          then blockRank F (H : StampedSubgraph G S) C else 0 := by
  classical
  dsimp [blockMassTerm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro C _
  let f : H.1.sub.verts → ℕ := fun w =>
    if v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w then
      blockRank F (H : StampedSubgraph G S) C else 0
  by_cases hX : ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w
  · obtain ⟨w0, hw0U, hvC0, hCw0⟩ := hX
    have hinner : (∑ w ∈ U, f w) = blockRank F (H : StampedSubgraph G S) C := by
      have hsingle : (∑ w ∈ U, f w) = f w0 := by
        apply Finset.sum_eq_single_of_mem w0 hw0U
        intro w hw hne
        dsimp [f]
        have hnot : ¬ (v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w) := by
          intro hcond
          obtain ⟨x, hx⟩ := C.nonempty_supp
          have hvw0 : T.Adj v w0 := (T.mem_neighborFinset v w0).mp (hU hw0U)
          have hvw : T.Adj v w := (T.mem_neighborFinset v w).mp (hU hw)
          have hdisj := (treeBranch_pairwise_disjoint_and_cover T hT v).1 hvw0 hvw hne.symm
          exact Set.disjoint_left.mp hdisj (hCw0 hx) (hcond.2 hx)
        rw [if_neg hnot]
      rw [hsingle]
      dsimp [f]
      simp [hvC0, hCw0]
    rw [if_pos ⟨w0, hw0U, hvC0, hCw0⟩]
    simpa [f] using hinner
  · have hinner : (∑ w ∈ U, f w) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      have hnot : ¬ (v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w) := by
        intro hcond
        exact hX ⟨w, hw, hcond⟩
      dsimp [f]
      rw [if_neg hnot]
    rw [if_neg hX]
    simpa [f] using hinner


lemma sum_if_eq_sum_subtype {α : Type*} [Fintype α] (P : α → Prop) (f : α → ℕ) :
    (∑ a, if P a then f a else 0) = ∑ i : {a // P a}, f i.1 := by
  classical
  rw [← Finset.sum_filter (s := Finset.univ) (p := P) (f := f)]
  rw [Finset.sum_subtype (s := Finset.univ.filter P) (p := P) (by intro x; simp) (f := f)]

lemma sum_blockCycleRank_firstSide_le_filtered
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        if (∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
        then ((C.toSimpleGraph).edgeSet.ncard + 1 - Nat.card C) else 0)
      ≤ cycleRank (firstSideConnected H T hTle hT v U hU).1 := by
  classical
  let P := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
    ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w
  let f := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
    (C.toSimpleGraph).edgeSet.ncard + 1 - Nat.card C
  change (∑ C, if P C then f C else 0) ≤ _
  rw [← Finset.sum_filter (s := Finset.univ) (p := P) (f := f)]
  haveI : Fintype (Subtype P) := by classical exact Subtype.fintype P
  rw [Finset.sum_subtype (s := Finset.univ.filter P) (p := P) (by intro x; simp) (f := f)]
  exact sum_blockCycleRank_firstSide_le H T hTle hT v U hU


lemma distinguishedBridgeFinset_subset_coe_edgeSet (F : Finset (Sym2 V))
    (H : StampedSubgraph G S) :
    (distinguishedBridgeFinset F H : Set (Sym2 H.sub.verts)) ⊆ H.sub.coe.edgeSet := by
  classical
  intro e he
  have heB : e ∈ bridgeFinset H.sub.coe := (Finset.mem_filter.mp he).1
  have heEf : e ∈ H.sub.coe.edgeFinset := (Finset.mem_filter.mp heB).1
  exact SimpleGraph.mem_edgeFinset.mp heEf

lemma bridge_mem_firstSideEdgeSet
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    {w : H.1.sub.verts} (hwU : w ∈ U)
    {e : Sym2 H.1.sub.verts}
    (he : e ∈ distinguishedBridgeFinset F (H : StampedSubgraph G S))
    (hcond : e = s(v, w) ∨
      (e.out.1 ∈ treeBranch T v w ∧ e.out.2 ∈ treeBranch T v w)) :
    Sym2.map (fun x : H.1.sub.verts => (x : V)) e ∈ firstSideEdgeSet H T v U := by
  classical
  have heCoe : e ∈ H.1.sub.coe.edgeSet :=
    distinguishedBridgeFinset_subset_coe_edgeSet F (H : StampedSubgraph G S) he
  have heAdj : H.1.sub.Adj e.out.1 e.out.2 := by
    have he' : s(e.out.1, e.out.2) ∈ H.1.sub.coe.edgeSet := by
      have heq : e = s(e.out.1, e.out.2) := e.out_eq.symm
      rw [heq] at heCoe
      exact heCoe
    exact (SimpleGraph.mem_edgeSet H.1.sub.coe).mp he' 
  have hstar : ∀ x ∈ e, x = v ∨ x ∈ treeBranch T v w := by
    intro x hx
    have hxout : x = e.out.1 ∨ x = e.out.2 := by
      have : x ∈ s(e.out.1, e.out.2) := by simpa [e.out_eq] using hx
      exact Sym2.mem_iff.mp this
    rcases hcond with rfl | ⟨h1, h2⟩
    · rw [Sym2.mem_iff] at hx
      rcases hx with hxv | hxw
      · exact Or.inl hxv
      · exact Or.inr (by simpa [hxw] using treeBranch_self T v w)
    · rcases hxout with rfl | rfl
      · exact Or.inr h1
      · exact Or.inr h2
  have hbranch : ∀ x ∈ e, x ∈ branchSet T v U := by
    intro x hx
    rcases hstar x hx with rfl | hxb
    · exact Or.inl rfl
    · simp only [branchSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
      exact Or.inr ⟨w, hwU, hxb⟩
  have hxV : (e.out.1 : V) ∈ branchVertices H T v U := by
    exact ⟨e.out.1, hbranch e.out.1 (Sym2.out_fst_mem e), rfl⟩
  have hyV : (e.out.2 : V) ∈ branchVertices H T v U := by
    exact ⟨e.out.2, hbranch e.out.2 (Sym2.out_snd_mem e), rfl⟩
  have hedge : s((e.out.1 : V), (e.out.2 : V)) ∈ firstSideEdgeSet H T v U :=
    mem_first_of_both_mem_first H T hT v U hU hxV hyV heAdj
  have hmap : Sym2.map (fun x : H.1.sub.verts => (x : V)) e =
      s((e.out.1 : V), (e.out.2 : V)) := by
    conv_lhs => rw [show e = s(e.out.1, e.out.2) from e.out_eq.symm]
    rfl
  rw [hmap]
  exact hedge


lemma sum_selected_blockRank_firstSide_le
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        if (∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
        then blockRank F (H : StampedSubgraph G S) C else 0)
      ≤ cycleRank (firstSideConnected H T hTle hT v U hU).1
        + distinguishedCount F (firstSideConnected H T hTle hT v U hU).1 := by
  classical
  let P := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
    ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w
  let cyc := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
    (C.toSimpleGraph).edgeSet.ncard + 1 - Nat.card C
  let dist := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
    blockDistinguished F (H : StampedSubgraph G S) C
  have hsplit : (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        if P C then blockRank F (H : StampedSubgraph G S) C else 0)
      = (∑ C, if P C then cyc C else 0) + (∑ C, if P C then dist C else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C _
    by_cases hP : P C <;> simp [blockRank, hP, cyc, dist]
  rw [hsplit]
  apply add_le_add
  · exact sum_blockCycleRank_firstSide_le_filtered F H T hTle hT v U hU
  · exact sum_blockDistinguished_firstSide_le F H T hTle hT v U hU


lemma bridgeCondition_mem_star {W : Type*} [Fintype W] [DecidableEq W] (T : SimpleGraph W) {v w : W} {e : Sym2 W}
    (hcond : e = s(v, w) ∨
      (e.out.1 ∈ treeBranch T v w ∧ e.out.2 ∈ treeBranch T v w))
    {x : W} (hx : x ∈ e) : x = v ∨ x ∈ treeBranch T v w := by
  classical
  have hxout : x = e.out.1 ∨ x = e.out.2 := by
    have : x ∈ s(e.out.1, e.out.2) := by simpa [e.out_eq] using hx
    exact Sym2.mem_iff.mp this
  rcases hcond with rfl | ⟨h1, h2⟩
  · rw [Sym2.mem_iff] at hx
    rcases hx with hxv | hxw
    · exact Or.inl hxv
    · exact Or.inr (by simpa [hxw] using treeBranch_self T v w)
  · rcases hxout with rfl | rfl
    · exact Or.inr h1
    · exact Or.inr h2

noncomputable def bridgeFiltered (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v w : H.1.sub.verts) : Finset (Sym2 H.1.sub.verts) :=
  (distinguishedBridgeFinset F (H : StampedSubgraph G S)).filter
    (fun e => e = s(v, w) ∨
      (e.out.1 ∈ treeBranch T v w ∧ e.out.2 ∈ treeBranch T v w))

lemma bridgeMassTerm_eq_card_bridgeFiltered
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v w : H.1.sub.verts) :
    bridgeMassTerm F H T v w = (bridgeFiltered F H T v w).card := rfl

noncomputable def bridgeImageSet (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v w : H.1.sub.verts) : Set (Sym2 V) :=
  Sym2.map (fun x : H.1.sub.verts => (x : V)) ''
    ((bridgeFiltered F H T v w : Finset (Sym2 H.1.sub.verts)) : Set (Sym2 H.1.sub.verts))

lemma bridgeImageSet_ncard
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (v w : H.1.sub.verts) :
    (bridgeImageSet F H T v w).ncard = bridgeMassTerm F H T v w := by
  classical
  rw [bridgeImageSet]
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  rw [Set.ncard_coe_finset]
  rw [bridgeMassTerm_eq_card_bridgeFiltered]

lemma bridgeImageSet_subset
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    {w : H.1.sub.verts} (hwU : w ∈ U) :
    bridgeImageSet F H T v w ⊆
      (firstSideConnected H T hTle hT v U hU).1.sub.edgeSet ∩ (F : Set (Sym2 V)) := by
  classical
  intro e he
  rcases he with ⟨e0, he0, rfl⟩
  have he0_filter : e0 ∈ distinguishedBridgeFinset F (H : StampedSubgraph G S) :=
    (Finset.mem_filter.mp he0).1
  have he0_cond : e0 = s(v, w) ∨
      (e0.out.1 ∈ treeBranch T v w ∧ e0.out.2 ∈ treeBranch T v w) :=
    (Finset.mem_filter.mp he0).2
  have he0_F : Sym2.map (fun x : H.1.sub.verts => (x : V)) e0 ∈ (F : Set (Sym2 V)) :=
    (Finset.mem_filter.mp he0_filter).2
  refine ⟨?_, he0_F⟩
  have h := bridge_mem_firstSideEdgeSet F H T hT v U hU hwU he0_filter he0_cond
  -- h : ambient image in firstSideEdgeSet; need it in H1.sub.edgeSet
  have heq : (firstSideConnected H T hTle hT v U hU).1.sub.edgeSet =
      firstSideEdgeSet H T v U := by
    simpa using firstSideConnected_edgeSet H T hTle hT v U hU
  rwa [heq]


lemma disjoint_image_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {s t : Set α} (h : Disjoint s t) :
    Disjoint (f '' s) (f '' t) := by
  classical
  rw [Set.disjoint_left]
  intro x hxs hxt
  rcases hxs with ⟨a, ha, rfl⟩
  rcases hxt with ⟨b, hb, hxb⟩
  have hba : b = a := hf hxb
  subst hba
  exact Set.disjoint_left.mp h ha hb

lemma star_inter_eq {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (hT : T.IsTree) {v w w' : W}
    (hvw : T.Adj v w) (hvw' : T.Adj v w') (hww' : w ≠ w') :
    ({v} ∪ treeBranch T v w) ∩ ({v} ∪ treeBranch T v w') = {v} := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    rcases hx with ⟨hx1, hx2⟩
    by_cases hxv : x = v
    · simpa [hxv]
    · have hx1' : x ∈ treeBranch T v w := by
        have h : x = v ∨ x ∈ treeBranch T v w := by simpa using hx1
        exact h.resolve_left hxv
      have hx2' : x ∈ treeBranch T v w' := by
        have h : x = v ∨ x ∈ treeBranch T v w' := by simpa using hx2
        exact h.resolve_left hxv
      have hdisj := (treeBranch_pairwise_disjoint_and_cover T hT v).1 hvw hvw' hww'
      exact (Set.disjoint_left.mp hdisj hx1' hx2').elim
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨by simp, by simp⟩

lemma bridgeCondition_disjoint_of_ne {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (hT : T.IsTree) {v w w' : W}
    (hvw : T.Adj v w) (hvw' : T.Adj v w') (hww' : w ≠ w')
    {e : Sym2 W}
    (h1 : e = s(v, w) ∨
      (e.out.1 ∈ treeBranch T v w ∧ e.out.2 ∈ treeBranch T v w))
    (h2 : e = s(v, w') ∨
      (e.out.1 ∈ treeBranch T v w' ∧ e.out.2 ∈ treeBranch T v w')) :
    False := by
  classical
  have hstar := star_inter_eq T hT hvw hvw' hww'
  have hx1 : e.out.1 = v := by
    have hm1 : e.out.1 ∈ {v} ∪ treeBranch T v w := by
      rcases bridgeCondition_mem_star T h1 (Sym2.out_fst_mem e) with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hm2 : e.out.1 ∈ {v} ∪ treeBranch T v w' := by
      rcases bridgeCondition_mem_star T h2 (Sym2.out_fst_mem e) with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hmem : e.out.1 ∈ ({v} ∪ treeBranch T v w) ∩ ({v} ∪ treeBranch T v w') := ⟨hm1, hm2⟩
    rw [hstar] at hmem
    simpa using hmem
  have hx2 : e.out.2 = v := by
    have hm1 : e.out.2 ∈ {v} ∪ treeBranch T v w := by
      rcases bridgeCondition_mem_star T h1 (Sym2.out_snd_mem e) with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hm2 : e.out.2 ∈ {v} ∪ treeBranch T v w' := by
      rcases bridgeCondition_mem_star T h2 (Sym2.out_snd_mem e) with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hmem : e.out.2 ∈ ({v} ∪ treeBranch T v w) ∩ ({v} ∪ treeBranch T v w') := ⟨hm1, hm2⟩
    rw [hstar] at hmem
    simpa using hmem
  have he : e = s(v, v) := by
    have h : s(e.out.1, e.out.2) = e := e.out_eq
    rw [hx1, hx2] at h
    exact h.symm
  rcases h1 with he1 | ⟨h1a, h1b⟩
  · have hEq : s(v, v) = s(v, w) := he.symm.trans he1
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, hvw_eq⟩ | ⟨hvw_eq, _⟩
    · exact hvw.ne hvw_eq
    · exact hvw.ne hvw_eq
  · have hv : v ∈ treeBranch T v w := by
      simpa [hx1] using h1a
    exact not_mem_treeBranch_of_adj T hvw hv

lemma bridgeFiltered_disjoint_of_ne
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hT : T.IsTree)
    {v w w' : H.1.sub.verts} (hvw : T.Adj v w) (hvw' : T.Adj v w') (hww' : w ≠ w') :
    Disjoint (bridgeFiltered F H T v w) (bridgeFiltered F H T v w') := by
  classical
  rw [Finset.disjoint_left]
  intro e he1 he2
  exact bridgeCondition_disjoint_of_ne T hT hvw hvw' hww'
    (Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp he2).2

lemma bridgeImageSet_disjoint_of_ne
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hT : T.IsTree)
    {v w w' : H.1.sub.verts} (hvw : T.Adj v w) (hvw' : T.Adj v w') (hww' : w ≠ w') :
    Disjoint (bridgeImageSet F H T v w) (bridgeImageSet F H T v w') := by
  classical
  have hF : Disjoint (bridgeFiltered F H T v w) (bridgeFiltered F H T v w') :=
    bridgeFiltered_disjoint_of_ne F H T hT hvw hvw' hww'
  have hSet : Disjoint
      ((bridgeFiltered F H T v w : Finset (Sym2 H.1.sub.verts)) : Set (Sym2 H.1.sub.verts))
      ((bridgeFiltered F H T v w' : Finset (Sym2 H.1.sub.verts)) : Set (Sym2 H.1.sub.verts)) := by
    rw [Finset.disjoint_coe]
    exact hF
  have hImg := disjoint_image_of_injective
    (Sym2.map.injective (Subtype.val_injective : Function.Injective (Subtype.val : H.1.sub.verts → V)))
    hSet
  simpa [bridgeImageSet] using hImg


lemma toSimpleGraph_edge_mem_blockGraph (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent)
    {e : Sym2 C} (he : e ∈ C.toSimpleGraph.edgeSet) :
    Sym2.map (fun x : C => (x.1 : H.sub.verts)) e ∈ (blockGraph H).edgeSet := by
  classical
  induction e using Sym2.ind with
  | _ x y =>
      have hAdj : C.toSimpleGraph.Adj x y :=
        (SimpleGraph.mem_edgeSet C.toSimpleGraph).mp he
      have hAdj' : (blockGraph H).Adj x.1 y.1 :=
        (SimpleGraph.ConnectedComponent.toSimpleGraph_adj C x.2 y.2).mp hAdj
      rw [Sym2.map_mk]
      exact (SimpleGraph.mem_edgeSet (blockGraph H)).mpr hAdj'

lemma blockGraph_edgeSet_disjoint_bridgeFinset (H : StampedSubgraph G S) :
    Disjoint (blockGraph H).edgeSet (bridgeFinset H.sub.coe : Set (Sym2 H.sub.verts)) := by
  classical
  rw [blockGraph, SimpleGraph.edgeSet_deleteEdges]
  exact Set.disjoint_sdiff_left

lemma firstSideBlockSubgraph_ambientImage
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (hC : ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w) :
    Sym2.map (Subtype.val :
        (firstSideConnected H T hTle hT v U hU).1.sub.verts → V) ''
      (firstSideBlockSubgraph H T hTle hT v U hU C hC).edgeSet
      = Sym2.map (fun x : C => (x.1 : V)) '' (C.toSimpleGraph).edgeSet := by
  classical
  let K : StampedSubgraph G S := (firstSideConnected H T hTle hT v U hU).1
  let B := firstSideBlockSubgraph H T hTle hT v U hU C hC
  let fC := firstSideBlockHom H T hTle hT v U hU C hC
  let gC : C → V := fun x => (x.1 : V)
  have hBedge : B.edgeSet = Sym2.map fC '' C.toSimpleGraph.edgeSet := by
    simp [B, firstSideBlockSubgraph, SimpleGraph.Subgraph.edgeSet_map, fC]
  have hcomp : (Subtype.val : K.sub.verts → V) ∘ fC = gC := by
    funext x
    rfl
  rw [hBedge, Set.image_image]
  change (Sym2.map (Subtype.val : K.sub.verts → V) ∘ Sym2.map fC) ''
      C.toSimpleGraph.edgeSet = Sym2.map gC '' C.toSimpleGraph.edgeSet
  rw [← Sym2.map_comp, hcomp]


lemma firstSideBlock_ambientImage_disjoint_bridgeImageSet
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (hC : ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
    (w : H.1.sub.verts) :
    Disjoint
      (Sym2.map (Subtype.val :
          (firstSideConnected H T hTle hT v U hU).1.sub.verts → V) ''
        (firstSideBlockSubgraph H T hTle hT v U hU C hC).edgeSet)
      (bridgeImageSet F H T v w) := by
  classical
  rw [Set.disjoint_left]
  intro e heBlock heBridge
  have hAmb := firstSideBlockSubgraph_ambientImage F H T hTle hT v U hU C hC
  rw [hAmb] at heBlock
  rcases heBlock with ⟨e_C, he_C, hC_eq⟩
  rcases heBridge with ⟨e_B, he_B, hB_eq⟩
  have heB_finset : e_B ∈ bridgeFiltered F H T v w := by simpa using he_B
  have hEq : Sym2.map (fun x : C => (x.1 : H.1.sub.verts)) e_C = e_B := by
    apply Sym2.map.injective
      (Subtype.val_injective : Function.Injective (Subtype.val : H.1.sub.verts → V))
    calc
      Sym2.map (Subtype.val : H.1.sub.verts → V)
          (Sym2.map (fun x : C => (x.1 : H.1.sub.verts)) e_C)
          = Sym2.map (fun x : C => (x.1 : V)) e_C := by
              change (Sym2.map (Subtype.val : H.1.sub.verts → V) ∘
                Sym2.map (fun x : C => (x.1 : H.1.sub.verts))) e_C =
                Sym2.map (fun x : C => (x.1 : V)) e_C
              rw [← Sym2.map_comp]
              rfl
      _ = e := hC_eq
      _ = Sym2.map (Subtype.val : H.1.sub.verts → V) e_B := hB_eq.symm
  have hblockEdge : Sym2.map (fun x : C => (x.1 : H.1.sub.verts)) e_C ∈
      (blockGraph (H : StampedSubgraph G S)).edgeSet :=
    toSimpleGraph_edge_mem_blockGraph (H : StampedSubgraph G S) C he_C
  have heB_dist : e_B ∈ distinguishedBridgeFinset F (H : StampedSubgraph G S) :=
    (Finset.mem_filter.mp heB_finset).1
  have heB_bridge : e_B ∈ bridgeFinset H.1.sub.coe :=
    (Finset.mem_filter.mp heB_dist).1
  have hdisj := blockGraph_edgeSet_disjoint_bridgeFinset (H : StampedSubgraph G S)
  rw [hEq] at hblockEdge
  exact Set.disjoint_left.mp hdisj hblockEdge heB_bridge



lemma sum_blockDistinguished_add_bridgeMassTerm_firstSide_le
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        if (∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
        then blockDistinguished F (H : StampedSubgraph G S) C else 0)
      + (∑ w ∈ U, bridgeMassTerm F H T v w)
      ≤ distinguishedCount F (firstSideConnected H T hTle hT v U hU).1 := by
  classical
  let K : StampedSubgraph G S := (firstSideConnected H T hTle hT v U hU).1
  let ι_block := {C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent //
      ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w}
  let ι_U := {w : H.1.sub.verts // w ∈ U}
  let B : ι_block → K.sub.coe.Subgraph := fun i =>
    firstSideBlockSubgraph H T hTle hT v U hU i.1 i.2
  let blockSet : ι_block → Set (Sym2 V) := fun i =>
    (Sym2.map (Subtype.val : K.sub.verts → V) '' (B i).edgeSet) ∩ (F : Set (Sym2 V))
  let bridgeSet : ι_U → Set (Sym2 V) := fun w => bridgeImageSet F H T v w.1
  let s : ι_block ⊕ ι_U → Set (Sym2 V) := fun x =>
    match x with
    | Sum.inl i => blockSet i
    | Sum.inr w => bridgeSet w
  let t : Set (Sym2 V) := K.sub.edgeSet ∩ (F : Set (Sym2 V))
  have hBlockDisj : ∀ i j : ι_block, i ≠ j → Disjoint (blockSet i) (blockSet j) := by
    intro i j hij
    have hCD : i.1 ≠ j.1 := by
      intro h
      exact hij (Subtype.ext h)
    have h1 : Disjoint (B i).edgeSet (B j).edgeSet :=
      firstSideBlockSubgraph_edgeSet_disjoint H T hTle hT v U hU hCD i.2 j.2
    have hinj : Function.Injective (Sym2.map (Subtype.val : K.sub.verts → V)) :=
      Sym2.map.injective Subtype.val_injective
    have h2 : Disjoint
        (Sym2.map (Subtype.val : K.sub.verts → V) '' (B i).edgeSet)
        (Sym2.map (Subtype.val : K.sub.verts → V) '' (B j).edgeSet) :=
      disjoint_image_of_injective hinj h1
    rw [Set.disjoint_left]
    intro e hei hej
    exact Set.disjoint_left.mp h2 hei.1 hej.1
  have hBridgeDisj : ∀ w w' : ι_U, w ≠ w' → Disjoint (bridgeSet w) (bridgeSet w') := by
    intro w w' hww'
    have hvw : T.Adj v w.1 := (T.mem_neighborFinset v w.1).mp (hU w.2)
    have hvw' : T.Adj v w'.1 := (T.mem_neighborFinset v w'.1).mp (hU w'.2)
    have hwf : w.1 ≠ w'.1 := by
      intro h
      exact hww' (Subtype.ext h)
    exact bridgeImageSet_disjoint_of_ne F H T hT hvw hvw' hwf
  have hCross : ∀ i : ι_block, ∀ w : ι_U, Disjoint (blockSet i) (bridgeSet w) := by
    intro i w
    have h := firstSideBlock_ambientImage_disjoint_bridgeImageSet F H T hTle hT v U hU
      i.1 i.2 w.1
    rw [Set.disjoint_left]
    intro e hei hew
    exact Set.disjoint_left.mp h hei.1 hew
  have hdisj : ∀ x y : ι_block ⊕ ι_U, x ≠ y → Disjoint (s x) (s y) := by
    intro x y hxy
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        exact hBlockDisj i j (by intro h; exact hxy (by simp [h]))
      | inr w =>
        exact hCross i w
    | inr w =>
      cases y with
      | inl i =>
        exact (hCross i w).symm
      | inr w' =>
        exact hBridgeDisj w w' (by intro h; exact hxy (by simp [h]))
  have hsubBlock : ∀ i : ι_block, blockSet i ⊆ t := by
    intro i e he
    rcases he with ⟨heImg, heF⟩
    refine ⟨?_, heF⟩
    have hB_sub : (B i).edgeSet ⊆ K.sub.coe.edgeSet :=
      SimpleGraph.Subgraph.edgeSet_subset (B i)
    have himg_sub : Sym2.map (Subtype.val : K.sub.verts → V) '' (B i).edgeSet ⊆
        Sym2.map (Subtype.val : K.sub.verts → V) '' K.sub.coe.edgeSet :=
      Set.image_mono hB_sub
    have hKimg : Sym2.map (Subtype.val : K.sub.verts → V) '' K.sub.coe.edgeSet =
        K.sub.edgeSet :=
      SimpleGraph.Subgraph.image_coe_edgeSet_coe K.sub
    have heK : e ∈ Sym2.map (Subtype.val : K.sub.verts → V) '' K.sub.coe.edgeSet :=
      himg_sub heImg
    rw [hKimg] at heK
    exact heK
  have hsubBridge : ∀ w : ι_U, bridgeSet w ⊆ t := by
    intro w
    exact bridgeImageSet_subset F H T hTle hT v U hU w.2
  have hsub : ∀ x : ι_block ⊕ ι_U, s x ⊆ t := by
    intro x
    cases x with
    | inl i => exact hsubBlock i
    | inr w => exact hsubBridge w
  have hsum := sum_ncard_le_ncard_of_pairwise_disjoint s t hdisj hsub
  rw [Fintype.sum_sum_type] at hsum
  have hblock_ncard : (∑ i : ι_block, (s (Sum.inl i)).ncard)
      = ∑ i : ι_block, blockDistinguished F (H : StampedSubgraph G S) i.1 := by
    apply Finset.sum_congr rfl
    intro i _
    exact (blockDistinguished_eq_ambientImage F H T hTle hT v U hU i.1 i.2).symm
  have hbridge_ncard : (∑ w : ι_U, (s (Sum.inr w)).ncard)
      = ∑ w : ι_U, bridgeMassTerm F H T v w.1 := by
    apply Finset.sum_congr rfl
    intro w _
    exact bridgeImageSet_ncard F H T v w.1
  rw [hblock_ncard, hbridge_ncard] at hsum
  have hfilter :
      (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        if (∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
        then blockDistinguished F (H : StampedSubgraph G S) C else 0)
      = ∑ i : ι_block, blockDistinguished F (H : StampedSubgraph G S) i.1 := by
    rw [← Finset.sum_filter (s := Finset.univ)
      (p := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
        ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
      (f := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
        blockDistinguished F (H : StampedSubgraph G S) C)]
    rw [Finset.sum_subtype
      (s := Finset.univ.filter fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
        ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
      (p := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
        ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
      (by intro x; simp)
      (f := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
        blockDistinguished F (H : StampedSubgraph G S) C)]
  have hbridge_sum : (∑ w ∈ U, bridgeMassTerm F H T v w)
      = ∑ w : ι_U, bridgeMassTerm F H T v w.1 := by
    rw [Finset.sum_subtype (s := U) (p := fun w : H.1.sub.verts => w ∈ U)
      (by intro x; simp)
      (f := fun w => bridgeMassTerm F H T v w)]
  rw [hfilter, hbridge_sum]
  simpa [K, t, distinguishedCount] using hsum


lemma sum_branchMassNat_firstSide_le_stampedRank
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    (∑ w ∈ U, branchMassNat F H T v w)
      ≤ stampedRank F (firstSideConnected H T hTle hT v U hU).1 := by
  classical
  let P := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
    ∃ w ∈ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w
  have hbranch_sum : (∑ w ∈ U, branchMassNat F H T v w)
      = (∑ w ∈ U, blockMassTerm F H T v w) + (∑ w ∈ U, bridgeMassTerm F H T v w) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    exact branchMassNat_eq_terms F H T v w
  rw [hbranch_sum]
  have hblock_eq := sum_blockMassTerm_eq_selected_blockRank F H T hT v U hU
  have hsplit :
      (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
          if P C then blockRank F (H : StampedSubgraph G S) C else 0)
        = (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
            if P C then ((C.toSimpleGraph).edgeSet.ncard + 1 - Nat.card C) else 0)
          + (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
            if P C then blockDistinguished F (H : StampedSubgraph G S) C else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C _
    by_cases hP : P C <;> simp [blockRank, hP]
  have hcycle := sum_blockCycleRank_firstSide_le_filtered F H T hTle hT v U hU
  have hdist := sum_blockDistinguished_add_bridgeMassTerm_firstSide_le F H T hTle hT v U hU
  rw [hblock_eq, hsplit, add_assoc]
  calc
    (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        if P C then ((C.toSimpleGraph).edgeSet.ncard + 1 - Nat.card C) else 0)
      + ((∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
          if P C then blockDistinguished F (H : StampedSubgraph G S) C else 0)
          + (∑ w ∈ U, bridgeMassTerm F H T v w))
        ≤ cycleRank (firstSideConnected H T hTle hT v U hU).1
          + distinguishedCount F (firstSideConnected H T hTle hT v U hU).1 :=
      add_le_add hcycle hdist
    _ = stampedRank F (firstSideConnected H T hTle hT v U hU).1 := by
      rw [← stampedRank_eq_cycleRank_add F (firstSideConnected H T hTle hT v U hU)]


noncomputable def secondSideBlockHom
    (H : ConnStampedSubgraph G S) (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (hC : ∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w) :
    C.toSimpleGraph →g (secondSideConnected H T hTle hT v U hU).1.sub.coe := by
  classical
  let w := Classical.choose hC
  have hw : w ∈ T.neighborFinset v \ U ∧ v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w :=
    Classical.choose_spec hC
  have hwU2 : w ∈ T.neighborFinset v \ U := hw.1
  have hCw : C.supp ⊆ treeBranch T v w := hw.2.2
  refine
    { toFun := fun x => ?_
      map_rel' := ?_ }
  · have hxBranch : (x : H.1.sub.verts) ∈ branchSet T v (T.neighborFinset v \ U) := by
      simp only [branchSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
      exact Or.inr ⟨w, hwU2, hCw x.2⟩
    exact ⟨(x.1 : V), ⟨x.1, hxBranch, rfl⟩⟩
  · intro x y hxy
    have hblockAdj : (blockGraph (H : StampedSubgraph G S)).Adj x.1 y.1 :=
      (SimpleGraph.ConnectedComponent.toSimpleGraph_adj C x.2 y.2).mp hxy
    have hHadjCoe : H.1.sub.coe.Adj x.1 y.1 := by
      have hle : blockGraph (H : StampedSubgraph G S) ≤ H.1.sub.coe := by
        dsimp [blockGraph]
        exact SimpleGraph.deleteEdges_le _
      exact hle hblockAdj
    have hHadj : H.1.sub.Adj (x.1 : V) (y.1 : V) := hHadjCoe
    have hxBranch : (x : H.1.sub.verts) ∈ branchSet T v (T.neighborFinset v \ U) := by
      simp only [branchSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
      exact Or.inr ⟨w, hwU2, hCw x.2⟩
    have hyBranch : (y : H.1.sub.verts) ∈ branchSet T v (T.neighborFinset v \ U) := by
      simp only [branchSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
      exact Or.inr ⟨w, hwU2, hCw y.2⟩
    have hxV : (x.1 : V) ∈ branchVertices H T v (T.neighborFinset v \ U) :=
      ⟨x.1, hxBranch, rfl⟩
    have hyV : (y.1 : V) ∈ branchVertices H T v (T.neighborFinset v \ U) :=
      ⟨y.1, hyBranch, rfl⟩
    change (H.1.sub.induce (branchVertices H T v (T.neighborFinset v \ U))).Adj
      (x.1 : V) (y.1 : V)
    rw [SimpleGraph.Subgraph.induce_adj]
    exact ⟨hxV, hyV, hHadj⟩


lemma secondSideBlockHom_injective
    (H : ConnStampedSubgraph G S) (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (hC : ∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w) :
    Function.Injective (secondSideBlockHom H T hTle hT v U hU C hC) := by
  classical
  intro x y h
  have hV : (x.1 : V) = (y.1 : V) := by
    have h' := congrArg
      (fun z : (secondSideConnected H T hTle hT v U hU).1.sub.verts => (z : V)) h
    simpa [secondSideBlockHom] using h'
  exact Subtype.ext (Subtype.ext hV)

noncomputable def secondSideBlockSubgraph
    (H : ConnStampedSubgraph G S) (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (hC : ∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w) :
    (secondSideConnected H T hTle hT v U hU).1.sub.coe.Subgraph :=
  (⊤ : C.toSimpleGraph.Subgraph).map (secondSideBlockHom H T hTle hT v U hU C hC)

lemma secondSideBlockSubgraph_connected
    (H : ConnStampedSubgraph G S) (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (hC : ∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w) :
    (secondSideBlockSubgraph H T hTle hT v U hU C hC).Connected := by
  classical
  have hL : C.toSimpleGraph.Connected :=
    SimpleGraph.ConnectedComponent.connected_toSimpleGraph C
  exact subgraph_map_top_connected (secondSideBlockHom H T hTle hT v U hU C hC)
    (secondSideBlockHom_injective H T hTle hT v U hU C hC) hL

lemma secondSideBlockSubgraph_cycleRank
    (H : ConnStampedSubgraph G S) (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (hC : ∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w) :
    (secondSideBlockSubgraph H T hTle hT v U hU C hC).edgeSet.ncard + 1 -
        Nat.card (secondSideBlockSubgraph H T hTle hT v U hU C hC).verts
      = (C.toSimpleGraph).edgeSet.ncard + 1 - Nat.card C := by
  exact subgraph_map_top_cycleRank (secondSideBlockHom H T hTle hT v U hU C hC)
    (secondSideBlockHom_injective H T hTle hT v U hU C hC)

lemma secondSideBlockSubgraph_verts_disjoint
    (H : ConnStampedSubgraph G S) (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    {C D : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent} (hCD : C ≠ D)
    (hC : ∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
    (hD : ∃ w ∈ T.neighborFinset v \ U, v ∉ D.supp ∧ D.supp ⊆ treeBranch T v w) :
    Disjoint (secondSideBlockSubgraph H T hTle hT v U hU C hC).verts
      (secondSideBlockSubgraph H T hTle hT v U hU D hD).verts := by
  classical
  rw [Set.disjoint_left]
  intro z hzC hzD
  have hvertsC : (secondSideBlockSubgraph H T hTle hT v U hU C hC).verts =
      Set.range (secondSideBlockHom H T hTle hT v U hU C hC) := by
    simp [secondSideBlockSubgraph, SimpleGraph.Subgraph.map]
  have hvertsD : (secondSideBlockSubgraph H T hTle hT v U hU D hD).verts =
      Set.range (secondSideBlockHom H T hTle hT v U hU D hD) := by
    simp [secondSideBlockSubgraph, SimpleGraph.Subgraph.map]
  rw [hvertsC] at hzC
  rw [hvertsD] at hzD
  obtain ⟨x, rfl⟩ := hzC
  obtain ⟨y, hy⟩ := hzD
  have hV : (x.1 : V) = (y.1 : V) := by
    have h' := congrArg
      (fun z : (secondSideConnected H T hTle hT v U hU).1.sub.verts => (z : V)) hy
    simpa [secondSideBlockHom] using h'.symm
  have hxeq : x.1 = y.1 := Subtype.ext hV
  have hCmem : y.1 ∈ C.supp := by
    change y.1 ∈ (C : Set _)
    simpa [hxeq] using x.2
  have hdisj := (SimpleGraph.pairwise_disjoint_supp_connectedComponent
    (blockGraph (H : StampedSubgraph G S))) hCD
  exact Set.disjoint_left.mp hdisj hCmem y.2

lemma secondSideBlockSubgraph_edgeSet_disjoint
    (H : ConnStampedSubgraph G S) (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    {C D : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent} (hCD : C ≠ D)
    (hC : ∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
    (hD : ∃ w ∈ T.neighborFinset v \ U, v ∉ D.supp ∧ D.supp ⊆ treeBranch T v w) :
    Disjoint (secondSideBlockSubgraph H T hTle hT v U hU C hC).edgeSet
      (secondSideBlockSubgraph H T hTle hT v U hU D hD).edgeSet :=
  edgeSet_disjoint_of_verts_disjoint
    (secondSideBlockSubgraph_verts_disjoint H T hTle hT v U hU hCD hC hD)

lemma secondSideBlockSubgraph_ambientImage
    (H : ConnStampedSubgraph G S) (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (hC : ∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w) :
    Sym2.map (Subtype.val :
        (secondSideConnected H T hTle hT v U hU).1.sub.verts → V) ''
      (secondSideBlockSubgraph H T hTle hT v U hU C hC).edgeSet
      = Sym2.map (fun x : C => (x.1 : V)) '' (C.toSimpleGraph).edgeSet := by
  classical
  let K : StampedSubgraph G S := (secondSideConnected H T hTle hT v U hU).1
  let B := secondSideBlockSubgraph H T hTle hT v U hU C hC
  let fC := secondSideBlockHom H T hTle hT v U hU C hC
  let gC : C → V := fun x => (x.1 : V)
  have hBedge : B.edgeSet = Sym2.map fC '' C.toSimpleGraph.edgeSet := by
    simp [B, secondSideBlockSubgraph, SimpleGraph.Subgraph.edgeSet_map, fC]
  have hcomp : (Subtype.val : K.sub.verts → V) ∘ fC = gC := by
    funext x
    rfl
  rw [hBedge, Set.image_image]
  change (Sym2.map (Subtype.val : K.sub.verts → V) ∘ Sym2.map fC) ''
      C.toSimpleGraph.edgeSet = Sym2.map gC '' C.toSimpleGraph.edgeSet
  rw [← Sym2.map_comp, hcomp]


lemma sum_blockCycleRank_secondSide_le
    (H : ConnStampedSubgraph G S) (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    (∑ i : {C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent //
        ∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w},
      ((i.1.toSimpleGraph).edgeSet.ncard + 1 - Nat.card i.1))
      ≤ cycleRank (secondSideConnected H T hTle hT v U hU).1 := by
  classical
  let K : StampedSubgraph G S := (secondSideConnected H T hTle hT v U hU).1
  let ι := {C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent //
        ∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w}
  let B : ι → K.sub.coe.Subgraph := fun i =>
    secondSideBlockSubgraph H T hTle hT v U hU i.1 i.2
  have hKconn : K.sub.coe.Connected := (secondSideConnected H T hTle hT v U hU).2.coe
  have hBconn : ∀ i, (B i).Connected := by
    intro i
    exact secondSideBlockSubgraph_connected H T hTle hT v U hU i.1 i.2
  have hBdisj : ∀ i j, i ≠ j → Disjoint (B i).edgeSet (B j).edgeSet := by
    intro i j hij
    have hCD : i.1 ≠ j.1 := by
      intro h
      exact hij (Subtype.ext h)
    exact secondSideBlockSubgraph_edgeSet_disjoint H T hTle hT v U hU hCD i.2 j.2
  have hKcycle : K.sub.coe.edgeSet.ncard + 1 - Nat.card K.sub.verts = cycleRank K := by
    rw [cycleRank, edgeCount_eq_coe_edgeSet_ncard, vertexCount_eq_natCard]
  calc
    (∑ i : ι, ((i.1.toSimpleGraph).edgeSet.ncard + 1 - Nat.card i.1))
        = ∑ i : ι, ((B i).edgeSet.ncard + 1 - Nat.card (B i).verts) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (secondSideBlockSubgraph_cycleRank H T hTle hT v U hU i.1 i.2).symm
    _ ≤ K.sub.coe.edgeSet.ncard + 1 - Nat.card K.sub.verts :=
      sum_cycleRank_le_cycleRank_of_subgraphs hKconn B hBconn hBdisj
    _ = cycleRank K := hKcycle

lemma sum_blockCycleRank_secondSide_le_filtered
    (H : ConnStampedSubgraph G S) (T : SimpleGraph H.1.sub.verts)
    (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        if (∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
        then ((C.toSimpleGraph).edgeSet.ncard + 1 - Nat.card C) else 0)
      ≤ cycleRank (secondSideConnected H T hTle hT v U hU).1 := by
  classical
  let P := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
    ∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w
  let f := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
    (C.toSimpleGraph).edgeSet.ncard + 1 - Nat.card C
  change (∑ C, if P C then f C else 0) ≤ _
  rw [← Finset.sum_filter (s := Finset.univ) (p := P) (f := f)]
  haveI : Fintype (Subtype P) := by classical exact Subtype.fintype P
  rw [Finset.sum_subtype (s := Finset.univ.filter P) (p := P) (by intro x; simp) (f := f)]
  exact sum_blockCycleRank_secondSide_le H T hTle hT v U hU


lemma blockDistinguished_eq_ambientImage_secondSide
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (hC : ∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w) :
    blockDistinguished F (H : StampedSubgraph G S) C
      = (((Sym2.map (Subtype.val :
            (secondSideConnected H T hTle hT v U hU).1.sub.verts → V)) ''
          (secondSideBlockSubgraph H T hTle hT v U hU C hC).edgeSet)
          ∩ (F : Set (Sym2 V))).ncard := by
  classical
  let K : StampedSubgraph G S := (secondSideConnected H T hTle hT v U hU).1
  let B := secondSideBlockSubgraph H T hTle hT v U hU C hC
  let fC := secondSideBlockHom H T hTle hT v U hU C hC
  let gC : C → V := fun x => (x.1 : V)
  have hBedge : B.edgeSet = Sym2.map fC '' C.toSimpleGraph.edgeSet := by
    simp [B, secondSideBlockSubgraph, SimpleGraph.Subgraph.edgeSet_map, fC]
  have hcomp : (Subtype.val : K.sub.verts → V) ∘ fC = gC := by
    funext x
    rfl
  have hamb : (Sym2.map (Subtype.val : K.sub.verts → V) '' B.edgeSet) =
      Sym2.map gC '' C.toSimpleGraph.edgeSet := by
    rw [hBedge, Set.image_image]
    change (Sym2.map (Subtype.val : K.sub.verts → V) ∘ Sym2.map fC) ''
        C.toSimpleGraph.edgeSet = Sym2.map gC '' C.toSimpleGraph.edgeSet
    rw [← Sym2.map_comp, hcomp]
  have hinj : Function.Injective (Sym2.map gC) := by
    apply Sym2.map.injective
    intro x y h
    exact Subtype.ext (Subtype.ext h)
  have hBD : ((C.toSimpleGraph).edgeSet ∩
      {e | Sym2.map gC e ∈ (F : Set (Sym2 V))}).ncard =
      blockDistinguished F (H : StampedSubgraph G S) C := by
    unfold blockDistinguished
    congr 2
    ext e
    have hmap : Sym2.map (fun y : H.1.sub.verts => (y : V))
        (Sym2.map (fun x : C => (x.1 : H.1.sub.verts)) e) =
        Sym2.map gC e := by
      change (Sym2.map (fun y : H.1.sub.verts => (y : V)) ∘
        Sym2.map (fun x : C => (x.1 : H.1.sub.verts))) e = Sym2.map gC e
      rw [← Sym2.map_comp]
      rfl
    simp only [Set.mem_setOf_eq]
    rw [hmap]
    simp
  have himg : Sym2.map gC '' ((C.toSimpleGraph).edgeSet ∩
      {e | Sym2.map gC e ∈ (F : Set (Sym2 V))}) =
      (Sym2.map gC '' (C.toSimpleGraph).edgeSet) ∩ (F : Set (Sym2 V)) := by
    have h := Set.image_preimage_inter (Sym2.map gC) (C.toSimpleGraph).edgeSet
      (F : Set (Sym2 V))
    rw [Set.inter_comm (C.toSimpleGraph).edgeSet {e | Sym2.map gC e ∈ (F : Set (Sym2 V))}]
    exact h.trans (Set.inter_comm (F : Set (Sym2 V)) _)
  calc
    blockDistinguished F (H : StampedSubgraph G S) C
        = ((C.toSimpleGraph).edgeSet ∩
            {e | Sym2.map gC e ∈ (F : Set (Sym2 V))}).ncard := hBD.symm
    _ = (Sym2.map gC '' ((C.toSimpleGraph).edgeSet ∩
            {e | Sym2.map gC e ∈ (F : Set (Sym2 V))})).ncard :=
          (Set.ncard_image_of_injective _ hinj).symm
    _ = ((Sym2.map gC '' (C.toSimpleGraph).edgeSet) ∩ (F : Set (Sym2 V))).ncard := by rw [himg]
    _ = (((Sym2.map (Subtype.val : K.sub.verts → V) '' B.edgeSet) ∩
            (F : Set (Sym2 V))).ncard) := by rw [hamb]


lemma sum_blockDistinguished_secondSide_le
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        if (∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
        then blockDistinguished F (H : StampedSubgraph G S) C else 0)
      ≤ distinguishedCount F (secondSideConnected H T hTle hT v U hU).1 := by
  classical
  let K : StampedSubgraph G S := (secondSideConnected H T hTle hT v U hU).1
  let ι := {C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent //
      ∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w}
  let B : ι → K.sub.coe.Subgraph := fun i =>
    secondSideBlockSubgraph H T hTle hT v U hU i.1 i.2
  let s : ι → Set (Sym2 V) := fun i =>
    (Sym2.map (Subtype.val : K.sub.verts → V) '' (B i).edgeSet) ∩ (F : Set (Sym2 V))
  let t : Set (Sym2 V) := K.sub.edgeSet ∩ (F : Set (Sym2 V))
  have hBdisj : ∀ i j, i ≠ j → Disjoint (B i).edgeSet (B j).edgeSet := by
    intro i j hij
    have hCD : i.1 ≠ j.1 := by
      intro h
      exact hij (Subtype.ext h)
    exact secondSideBlockSubgraph_edgeSet_disjoint H T hTle hT v U hU hCD i.2 j.2
  have hdisj : ∀ i j, i ≠ j → Disjoint (s i) (s j) := by
    intro i j hij
    have h1 : Disjoint (B i).edgeSet (B j).edgeSet := hBdisj i j hij
    have hinj : Function.Injective (Sym2.map (Subtype.val : K.sub.verts → V)) :=
      Sym2.map.injective Subtype.val_injective
    have h2 : Disjoint (Sym2.map (Subtype.val : K.sub.verts → V) '' (B i).edgeSet)
        (Sym2.map (Subtype.val : K.sub.verts → V) '' (B j).edgeSet) :=
      disjoint_image_of_injective hinj h1
    rw [Set.disjoint_left]
    intro e hei hej
    exact Set.disjoint_left.mp h2 hei.1 hej.1
  have hsub : ∀ i, s i ⊆ t := by
    intro i e he
    rcases he with ⟨heImg, heF⟩
    refine ⟨?_, heF⟩
    have hB_sub : (B i).edgeSet ⊆ K.sub.coe.edgeSet :=
      SimpleGraph.Subgraph.edgeSet_subset (B i)
    have himg_sub : Sym2.map (Subtype.val : K.sub.verts → V) '' (B i).edgeSet ⊆
        Sym2.map (Subtype.val : K.sub.verts → V) '' K.sub.coe.edgeSet :=
      Set.image_mono hB_sub
    have hKimg : Sym2.map (Subtype.val : K.sub.verts → V) '' K.sub.coe.edgeSet =
        K.sub.edgeSet :=
      SimpleGraph.Subgraph.image_coe_edgeSet_coe K.sub
    have heK : e ∈ Sym2.map (Subtype.val : K.sub.verts → V) '' K.sub.coe.edgeSet :=
      himg_sub heImg
    rw [hKimg] at heK
    exact heK
  have hsum := sum_ncard_le_ncard_of_pairwise_disjoint s t hdisj hsub
  have hfilter : (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        if (∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
        then blockDistinguished F (H : StampedSubgraph G S) C else 0)
      = ∑ i : ι, blockDistinguished F (H : StampedSubgraph G S) i.1 := by
    rw [← Finset.sum_filter (s := Finset.univ)
      (p := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
        ∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
      (f := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
        blockDistinguished F (H : StampedSubgraph G S) C)]
    rw [Finset.sum_subtype
      (s := Finset.univ.filter fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
        ∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
      (p := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
        ∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
      (by intro x; simp)
      (f := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
        blockDistinguished F (H : StampedSubgraph G S) C)]
  have hsum' : (∑ i : ι, blockDistinguished F (H : StampedSubgraph G S) i.1)
      ≤ distinguishedCount F K := by
    have hcard : (∑ i : ι, blockDistinguished F (H : StampedSubgraph G S) i.1)
        = ∑ i : ι, (s i).ncard := by
      apply Finset.sum_congr rfl
      intro i _
      exact blockDistinguished_eq_ambientImage_secondSide F H T hTle hT v U hU i.1 i.2
    rw [hcard]
    simpa [t, K, distinguishedCount] using hsum
  rw [hfilter]
  simpa [K] using hsum'


lemma bridge_mem_secondSideEdgeSet
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    {w : H.1.sub.verts} (hwU2 : w ∈ T.neighborFinset v \ U)
    {e : Sym2 H.1.sub.verts}
    (he : e ∈ distinguishedBridgeFinset F (H : StampedSubgraph G S))
    (hcond : e = s(v, w) ∨
      (e.out.1 ∈ treeBranch T v w ∧ e.out.2 ∈ treeBranch T v w)) :
    Sym2.map (fun x : H.1.sub.verts => (x : V)) e ∈ secondSideEdgeSet H T v U := by
  classical
  have heCoe : e ∈ H.1.sub.coe.edgeSet :=
    distinguishedBridgeFinset_subset_coe_edgeSet F (H : StampedSubgraph G S) he
  have heAdj : H.1.sub.Adj e.out.1 e.out.2 := by
    have he' : s(e.out.1, e.out.2) ∈ H.1.sub.coe.edgeSet := by
      have heq : e = s(e.out.1, e.out.2) := e.out_eq.symm
      rw [heq] at heCoe
      exact heCoe
    exact (SimpleGraph.mem_edgeSet H.1.sub.coe).mp he'
  have hstar : ∀ x ∈ e, x = v ∨ x ∈ treeBranch T v w := by
    intro x hx
    exact bridgeCondition_mem_star T hcond hx
  have hbranch : ∀ x ∈ e, x ∈ branchSet T v (T.neighborFinset v \ U) := by
    intro x hx
    rcases hstar x hx with rfl | hxb
    · exact Or.inl rfl
    · simp only [branchSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
      exact Or.inr ⟨w, hwU2, hxb⟩
  have hxV : (e.out.1 : V) ∈ branchVertices H T v (T.neighborFinset v \ U) :=
    ⟨e.out.1, hbranch e.out.1 (Sym2.out_fst_mem e), rfl⟩
  have hyV : (e.out.2 : V) ∈ branchVertices H T v (T.neighborFinset v \ U) :=
    ⟨e.out.2, hbranch e.out.2 (Sym2.out_snd_mem e), rfl⟩
  have hedge : s((e.out.1 : V), (e.out.2 : V)) ∈ secondSideEdgeSet H T v U := by
    have heH : s((e.out.1 : V), (e.out.2 : V)) ∈ H.1.sub.edgeSet := by
      -- heAdj is H.sub.Adj of the H.sub.verts elements; need ambient H.sub.Adj of V values
      have h1 : H.1.sub.Adj (e.out.1 : V) (e.out.2 : V) := heAdj
      exact (SimpleGraph.Subgraph.mem_edgeSet).mpr h1
    exact (mem_secondSideEdgeSet_mk_iff H T v U (e.out.1 : V) (e.out.2 : V)).mpr ⟨heH, hxV, hyV⟩
  have hmap : Sym2.map (fun x : H.1.sub.verts => (x : V)) e =
      s((e.out.1 : V), (e.out.2 : V)) := by
    conv_lhs => rw [show e = s(e.out.1, e.out.2) from e.out_eq.symm]
    rfl
  rw [hmap]
  exact hedge

lemma bridgeImageSet_subset_secondSide
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    {w : H.1.sub.verts} (hwU2 : w ∈ T.neighborFinset v \ U) :
    bridgeImageSet F H T v w ⊆
      (secondSideConnected H T hTle hT v U hU).1.sub.edgeSet ∩ (F : Set (Sym2 V)) := by
  classical
  intro e he
  rcases he with ⟨e0, he0, rfl⟩
  have he0_finset : e0 ∈ bridgeFiltered F H T v w := by simpa using he0
  have he0_filter : e0 ∈ distinguishedBridgeFinset F (H : StampedSubgraph G S) :=
    (Finset.mem_filter.mp he0_finset).1
  have he0_cond : e0 = s(v, w) ∨
      (e0.out.1 ∈ treeBranch T v w ∧ e0.out.2 ∈ treeBranch T v w) :=
    (Finset.mem_filter.mp he0_finset).2
  have he0_F : Sym2.map (fun x : H.1.sub.verts => (x : V)) e0 ∈ (F : Set (Sym2 V)) :=
    (Finset.mem_filter.mp he0_filter).2
  refine ⟨?_, he0_F⟩
  have h := bridge_mem_secondSideEdgeSet F H T hT v U hU hwU2 he0_filter he0_cond
  have heq : (secondSideConnected H T hTle hT v U hU).1.sub.edgeSet =
      secondSideEdgeSet H T v U := by
    simpa using secondSideConnected_edgeSet H T hTle hT v U hU
  rwa [heq]


lemma secondSideBlock_ambientImage_disjoint_bridgeImageSet
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (hC : ∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
    (w : H.1.sub.verts) :
    Disjoint
      (Sym2.map (Subtype.val :
          (secondSideConnected H T hTle hT v U hU).1.sub.verts → V) ''
        (secondSideBlockSubgraph H T hTle hT v U hU C hC).edgeSet)
      (bridgeImageSet F H T v w) := by
  classical
  rw [Set.disjoint_left]
  intro e heBlock heBridge
  have hAmb := secondSideBlockSubgraph_ambientImage H T hTle hT v U hU C hC
  rw [hAmb] at heBlock
  rcases heBlock with ⟨e_C, he_C, hC_eq⟩
  rcases heBridge with ⟨e_B, he_B, hB_eq⟩
  have heB_finset : e_B ∈ bridgeFiltered F H T v w := by simpa using he_B
  have hEq : Sym2.map (fun x : C => (x.1 : H.1.sub.verts)) e_C = e_B := by
    apply Sym2.map.injective
      (Subtype.val_injective : Function.Injective (Subtype.val : H.1.sub.verts → V))
    calc
      Sym2.map (Subtype.val : H.1.sub.verts → V)
          (Sym2.map (fun x : C => (x.1 : H.1.sub.verts)) e_C)
          = Sym2.map (fun x : C => (x.1 : V)) e_C := by
              change (Sym2.map (Subtype.val : H.1.sub.verts → V) ∘
                Sym2.map (fun x : C => (x.1 : H.1.sub.verts))) e_C =
                Sym2.map (fun x : C => (x.1 : V)) e_C
              rw [← Sym2.map_comp]
              rfl
      _ = e := hC_eq
      _ = Sym2.map (Subtype.val : H.1.sub.verts → V) e_B := hB_eq.symm
  have hblockEdge : Sym2.map (fun x : C => (x.1 : H.1.sub.verts)) e_C ∈
      (blockGraph (H : StampedSubgraph G S)).edgeSet :=
    toSimpleGraph_edge_mem_blockGraph (H : StampedSubgraph G S) C he_C
  have heB_dist : e_B ∈ distinguishedBridgeFinset F (H : StampedSubgraph G S) :=
    (Finset.mem_filter.mp heB_finset).1
  have heB_bridge : e_B ∈ bridgeFinset H.1.sub.coe :=
    (Finset.mem_filter.mp heB_dist).1
  have hdisj := blockGraph_edgeSet_disjoint_bridgeFinset (H : StampedSubgraph G S)
  rw [hEq] at hblockEdge
  exact Set.disjoint_left.mp hdisj hblockEdge heB_bridge


lemma sum_blockDistinguished_add_bridgeMassTerm_secondSide_le
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        if (∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
        then blockDistinguished F (H : StampedSubgraph G S) C else 0)
      + (∑ w ∈ T.neighborFinset v \ U, bridgeMassTerm F H T v w)
      ≤ distinguishedCount F (secondSideConnected H T hTle hT v U hU).1 := by
  classical
  let K : StampedSubgraph G S := (secondSideConnected H T hTle hT v U hU).1
  let ι_block := {C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent //
      ∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w}
  let ι_U := {w : H.1.sub.verts // w ∈ T.neighborFinset v \ U}
  let B : ι_block → K.sub.coe.Subgraph := fun i =>
    secondSideBlockSubgraph H T hTle hT v U hU i.1 i.2
  let blockSet : ι_block → Set (Sym2 V) := fun i =>
    (Sym2.map (Subtype.val : K.sub.verts → V) '' (B i).edgeSet) ∩ (F : Set (Sym2 V))
  let bridgeSet : ι_U → Set (Sym2 V) := fun w => bridgeImageSet F H T v w.1
  let s : ι_block ⊕ ι_U → Set (Sym2 V) := fun x =>
    match x with
    | Sum.inl i => blockSet i
    | Sum.inr w => bridgeSet w
  let t : Set (Sym2 V) := K.sub.edgeSet ∩ (F : Set (Sym2 V))
  have hBlockDisj : ∀ i j : ι_block, i ≠ j → Disjoint (blockSet i) (blockSet j) := by
    intro i j hij
    have hCD : i.1 ≠ j.1 := by
      intro h
      exact hij (Subtype.ext h)
    have h1 : Disjoint (B i).edgeSet (B j).edgeSet :=
      secondSideBlockSubgraph_edgeSet_disjoint H T hTle hT v U hU hCD i.2 j.2
    have hinj : Function.Injective (Sym2.map (Subtype.val : K.sub.verts → V)) :=
      Sym2.map.injective Subtype.val_injective
    have h2 : Disjoint
        (Sym2.map (Subtype.val : K.sub.verts → V) '' (B i).edgeSet)
        (Sym2.map (Subtype.val : K.sub.verts → V) '' (B j).edgeSet) :=
      disjoint_image_of_injective hinj h1
    rw [Set.disjoint_left]
    intro e hei hej
    exact Set.disjoint_left.mp h2 hei.1 hej.1
  have hBridgeDisj : ∀ w w' : ι_U, w ≠ w' → Disjoint (bridgeSet w) (bridgeSet w') := by
    intro w w' hww'
    have hvw : T.Adj v w.1 := (T.mem_neighborFinset v w.1).mp (Finset.mem_sdiff.mp w.2).1
    have hvw' : T.Adj v w'.1 :=
      (T.mem_neighborFinset v w'.1).mp (Finset.mem_sdiff.mp w'.2).1
    have hwf : w.1 ≠ w'.1 := by
      intro h
      exact hww' (Subtype.ext h)
    exact bridgeImageSet_disjoint_of_ne F H T hT hvw hvw' hwf
  have hCross : ∀ i : ι_block, ∀ w : ι_U, Disjoint (blockSet i) (bridgeSet w) := by
    intro i w
    have h := secondSideBlock_ambientImage_disjoint_bridgeImageSet F H T hTle hT v U hU
      i.1 i.2 w.1
    rw [Set.disjoint_left]
    intro e hei hew
    exact Set.disjoint_left.mp h hei.1 hew
  have hdisj : ∀ x y : ι_block ⊕ ι_U, x ≠ y → Disjoint (s x) (s y) := by
    intro x y hxy
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        exact hBlockDisj i j (by intro h; exact hxy (by simp [h]))
      | inr w =>
        exact hCross i w
    | inr w =>
      cases y with
      | inl i =>
        exact (hCross i w).symm
      | inr w' =>
        exact hBridgeDisj w w' (by intro h; exact hxy (by simp [h]))
  have hsubBlock : ∀ i : ι_block, blockSet i ⊆ t := by
    intro i e he
    rcases he with ⟨heImg, heF⟩
    refine ⟨?_, heF⟩
    have hB_sub : (B i).edgeSet ⊆ K.sub.coe.edgeSet :=
      SimpleGraph.Subgraph.edgeSet_subset (B i)
    have himg_sub : Sym2.map (Subtype.val : K.sub.verts → V) '' (B i).edgeSet ⊆
        Sym2.map (Subtype.val : K.sub.verts → V) '' K.sub.coe.edgeSet :=
      Set.image_mono hB_sub
    have hKimg : Sym2.map (Subtype.val : K.sub.verts → V) '' K.sub.coe.edgeSet =
        K.sub.edgeSet :=
      SimpleGraph.Subgraph.image_coe_edgeSet_coe K.sub
    have heK : e ∈ Sym2.map (Subtype.val : K.sub.verts → V) '' K.sub.coe.edgeSet :=
      himg_sub heImg
    rw [hKimg] at heK
    exact heK
  have hsubBridge : ∀ w : ι_U, bridgeSet w ⊆ t := by
    intro w
    exact bridgeImageSet_subset_secondSide F H T hTle hT v U hU w.2
  have hsub : ∀ x : ι_block ⊕ ι_U, s x ⊆ t := by
    intro x
    cases x with
    | inl i => exact hsubBlock i
    | inr w => exact hsubBridge w
  have hsum := sum_ncard_le_ncard_of_pairwise_disjoint s t hdisj hsub
  rw [Fintype.sum_sum_type] at hsum
  have hblock_ncard : (∑ i : ι_block, (s (Sum.inl i)).ncard)
      = ∑ i : ι_block, blockDistinguished F (H : StampedSubgraph G S) i.1 := by
    apply Finset.sum_congr rfl
    intro i _
    exact (blockDistinguished_eq_ambientImage_secondSide F H T hTle hT v U hU i.1 i.2).symm
  have hbridge_ncard : (∑ w : ι_U, (s (Sum.inr w)).ncard)
      = ∑ w : ι_U, bridgeMassTerm F H T v w.1 := by
    apply Finset.sum_congr rfl
    intro w _
    exact bridgeImageSet_ncard F H T v w.1
  rw [hblock_ncard, hbridge_ncard] at hsum
  have hfilter :
      (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        if (∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
        then blockDistinguished F (H : StampedSubgraph G S) C else 0)
      = ∑ i : ι_block, blockDistinguished F (H : StampedSubgraph G S) i.1 := by
    rw [← Finset.sum_filter (s := Finset.univ)
      (p := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
        ∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
      (f := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
        blockDistinguished F (H : StampedSubgraph G S) C)]
    rw [Finset.sum_subtype
      (s := Finset.univ.filter fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
        ∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
      (p := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
        ∃ w ∈ T.neighborFinset v \ U, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w)
      (by intro x; simp)
      (f := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
        blockDistinguished F (H : StampedSubgraph G S) C)]
  have hbridge_sum : (∑ w ∈ T.neighborFinset v \ U, bridgeMassTerm F H T v w)
      = ∑ w : ι_U, bridgeMassTerm F H T v w.1 := by
    rw [Finset.sum_subtype (s := T.neighborFinset v \ U)
      (p := fun w : H.1.sub.verts => w ∈ T.neighborFinset v \ U)
      (by intro x; simp)
      (f := fun w => bridgeMassTerm F H T v w)]
  rw [hfilter, hbridge_sum]
  simpa [K, t, distinguishedCount] using hsum


lemma sum_branchMassNat_secondSide_le_stampedRank
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    (∑ w ∈ T.neighborFinset v \ U, branchMassNat F H T v w)
      ≤ stampedRank F (secondSideConnected H T hTle hT v U hU).1 := by
  classical
  let U2 := T.neighborFinset v \ U
  have hU2 : U2 ⊆ T.neighborFinset v := Finset.sdiff_subset
  let P := fun C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent =>
    ∃ w ∈ U2, v ∉ C.supp ∧ C.supp ⊆ treeBranch T v w
  have hbranch_sum : (∑ w ∈ U2, branchMassNat F H T v w)
      = (∑ w ∈ U2, blockMassTerm F H T v w) + (∑ w ∈ U2, bridgeMassTerm F H T v w) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    exact branchMassNat_eq_terms F H T v w
  rw [hbranch_sum]
  have hblock_eq := sum_blockMassTerm_eq_selected_blockRank F H T hT v (T.neighborFinset v \ U) hU2
  have hsplit :
      (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
          if P C then blockRank F (H : StampedSubgraph G S) C else 0)
        = (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
            if P C then ((C.toSimpleGraph).edgeSet.ncard + 1 - Nat.card C) else 0)
          + (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
            if P C then blockDistinguished F (H : StampedSubgraph G S) C else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C _
    by_cases hP : P C <;> simp [blockRank, hP]
  have hcycle := sum_blockCycleRank_secondSide_le_filtered H T hTle hT v U hU
  have hdist := sum_blockDistinguished_add_bridgeMassTerm_secondSide_le F H T hTle hT v U hU
  rw [hblock_eq, hsplit, add_assoc]
  calc
    (∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
        if P C then ((C.toSimpleGraph).edgeSet.ncard + 1 - Nat.card C) else 0)
      + ((∑ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
          if P C then blockDistinguished F (H : StampedSubgraph G S) C else 0)
          + (∑ w ∈ U2, bridgeMassTerm F H T v w))
        ≤ cycleRank (secondSideConnected H T hTle hT v U hU).1
          + distinguishedCount F (secondSideConnected H T hTle hT v U hU).1 :=
      add_le_add hcycle hdist
    _ = stampedRank F (secondSideConnected H T hTle hT v U hU).1 := by
      rw [← stampedRank_eq_cycleRank_add F (secondSideConnected H T hTle hT v U hU)]


lemma one_le_edgeCount_of_pos_stampedRank (F : Finset (Sym2 V))
    (H : ConnStampedSubgraph G S)
    (hpos : 0 < stampedRank F (H : StampedSubgraph G S)) :
    1 ≤ edgeCount (H : StampedSubgraph G S) := by
  classical
  by_contra h
  have h0 : edgeCount (H : StampedSubgraph G S) = 0 := by omega
  have hedgeEmpty : (H : StampedSubgraph G S).sub.edgeSet = ∅ := by
    apply (Set.ncard_eq_zero (s := (H : StampedSubgraph G S).sub.edgeSet)).mp
    rwa [edgeCount_eq_ncard] at h0
  have hsubsing : (H : StampedSubgraph G S).sub.verts.Subsingleton :=
    verts_subsingleton_of_connected_of_edgeSet_eq_empty (H : StampedSubgraph G S) H.2 hedgeEmpty
  have hvpos : 0 < (H : StampedSubgraph G S).sub.verts.ncard := by
    apply (Set.ncard_pos (s := (H : StampedSubgraph G S).sub.verts)).mpr
    obtain ⟨x⟩ := H.2.coe.nonempty
    exact ⟨x.1, x.2⟩
  have hvle : (H : StampedSubgraph G S).sub.verts.ncard ≤ 1 :=
    (Set.ncard_le_one_iff_subsingleton).mpr hsubsing
  have hvcard : (H : StampedSubgraph G S).sub.verts.ncard = 1 := by omega
  have hdist : distinguishedCount F (H : StampedSubgraph G S) = 0 := by
    rw [distinguishedCount, hedgeEmpty, Set.empty_inter]
    simp
  have hrank0 : stampedRank F (H : StampedSubgraph G S) = 0 := by
    unfold stampedRank vertexCount
    rw [h0, hvcard, hdist]
  omega

lemma exists_split_with_rank_lower_bounds
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (hg5 : 5 ≤ stampedRank F (H : StampedSubgraph G S))
    (hsmall : ∀ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
      (blockRank F (H : StampedSubgraph G S) C : ℝ) <
        (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5) :
    ∃ (v : H.1.sub.verts) (U : Finset H.1.sub.verts),
      ∃ (hU : U ⊆ T.neighborFinset v),
        (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5 ≤
          (stampedRank F (firstSideConnected H T hTle hT v U hU).1 : ℝ) ∧
        (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5 ≤
          (stampedRank F (secondSideConnected H T hTle hT v U hU).1 : ℝ) := by
  classical
  obtain ⟨v, U, hU, hU_low, hU_high, hcomp_low⟩ :=
    exists_branch_split_of_small_blocks F H T hTle hT hg5 hsmall
  refine ⟨v, U, hU, ?_, ?_⟩
  · have h1 := sum_branchMassNat_firstSide_le_stampedRank F H T hTle hT v U hU
    have hcast : (∑ w ∈ U, branchMass F H T v w) =
        ((∑ w ∈ U, branchMassNat F H T v w : ℕ) : ℝ) := by
      simp [branchMass, Nat.cast_sum]
    have h1R : (∑ w ∈ U, branchMass F H T v w) ≤
        (stampedRank F (firstSideConnected H T hTle hT v U hU).1 : ℝ) := by
      rw [hcast]
      exact_mod_cast h1
    exact le_trans hU_low h1R
  · have h2 := sum_branchMassNat_secondSide_le_stampedRank F H T hTle hT v U hU
    have hcast : (∑ w ∈ T.neighborFinset v \ U, branchMass F H T v w) =
        ((∑ w ∈ T.neighborFinset v \ U, branchMassNat F H T v w : ℕ) : ℝ) := by
      simp [branchMass, Nat.cast_sum]
    have h2R : (∑ w ∈ T.neighborFinset v \ U, branchMass F H T v w) ≤
        (stampedRank F (secondSideConnected H T hTle hT v U hU).1 : ℝ) := by
      rw [hcast]
      exact_mod_cast h2
    exact le_trans hcomp_low h2R


lemma firstSideConnected_le (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    (firstSideConnected H T hTle hT v U hU).1 ≤ (H : StampedSubgraph G S) := by
  classical
  simpa [firstSideConnected, firstSideStamped] using
    StampedSubgraph.ofSubgraph_le (H : StampedSubgraph G S)
      (firstSideSubgraph H T v U) (firstSideSubgraph_le H T v U)

lemma secondSideConnected_le (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    (secondSideConnected H T hTle hT v U hU).1 ≤ (H : StampedSubgraph G S) := by
  classical
  simpa [secondSideConnected, branchInduced] using
    StampedSubgraph.induce_le (H : StampedSubgraph G S)
      (branchVertices H T v (T.neighborFinset v \ U))
      (branchVertices_subset H T v (T.neighborFinset v \ U))

noncomputable def smallBlockCover (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    Fin 2 → ConnStampedSubgraph G S :=
  fun i => if i = 0 then firstSideConnected H T hTle hT v U hU
           else secondSideConnected H T hTle hT v U hU

lemma smallBlockCover_le (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    (i : Fin 2) :
    (smallBlockCover H T hTle hT v U hU i : StampedSubgraph G S) ≤
      (H : StampedSubgraph G S) := by
  classical
  fin_cases i
  · simp only [smallBlockCover, if_true]
    exact firstSideConnected_le H T hTle hT v U hU
  · simp only [smallBlockCover]
    exact secondSideConnected_le H T hTle hT v U hU

lemma natCard_fin2_subtype_eq_one (P : Fin 2 → Prop) [DecidablePred P]
    (h0 : P 0) (h1 : ¬ P 1) :
    Nat.card {i : Fin 2 // P i} = 1 := by
  classical
  have hsub : Subsingleton {i : Fin 2 // P i} := by
    constructor
    intro a b
    rcases a with ⟨i, hi⟩
    rcases b with ⟨j, hj⟩
    have hi0 : i = 0 := by
      fin_cases i
      · rfl
      · exact (h1 hi).elim
    have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · exact (h1 hj).elim
    exact Subtype.ext (hi0.trans hj0.symm)
  have hnon : Nonempty {i : Fin 2 // P i} := ⟨⟨0, h0⟩⟩
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨hsub, hnon⟩

lemma natCard_fin2_subtype_eq_one' (P : Fin 2 → Prop) [DecidablePred P]
    (h0 : ¬ P 0) (h1 : P 1) :
    Nat.card {i : Fin 2 // P i} = 1 := by
  classical
  have hsub : Subsingleton {i : Fin 2 // P i} := by
    constructor
    intro a b
    rcases a with ⟨i, hi⟩
    rcases b with ⟨j, hj⟩
    have hi1 : i = 1 := by
      fin_cases i
      · exact (h0 hi).elim
      · rfl
    have hj1 : j = 1 := by
      fin_cases j
      · exact (h0 hj).elim
      · rfl
    exact Subtype.ext (hi1.trans hj1.symm)
  have hnon : Nonempty {i : Fin 2 // P i} := ⟨⟨1, h1⟩⟩
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨hsub, hnon⟩


lemma smallBlockCover_isExactCover_of_pos_rank
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    (hpos1 : 0 < stampedRank F (firstSideConnected H T hTle hT v U hU).1)
    (hpos2 : 0 < stampedRank F (secondSideConnected H T hTle hT v U hU).1) :
    IsExactCover H 1 (smallBlockCover H T hTle hT v U hU) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact smallBlockCover_le H T hTle hT v U hU i
  · intro i
    fin_cases i
    · simpa [smallBlockCover] using
        one_le_edgeCount_of_pos_stampedRank F (firstSideConnected H T hTle hT v U hU) hpos1
    · simpa [smallBlockCover] using
        one_le_edgeCount_of_pos_stampedRank F (secondSideConnected H T hTle hT v U hU) hpos2
  · intro e he
    have hJ0 : (smallBlockCover H T hTle hT v U hU 0).1.sub.edgeSet =
        firstSideEdgeSet H T v U := by
      simp [smallBlockCover, firstSideConnected_edgeSet]
    have hJ1 : (smallBlockCover H T hTle hT v U hU 1).1.sub.edgeSet =
        secondSideEdgeSet H T v U := by
      simp [smallBlockCover, secondSideConnected_edgeSet]
    let P : Fin 2 → Prop := fun i => e ∈ (smallBlockCover H T hTle hT v U hU i).1.sub.edgeSet
    have hP0_iff : P 0 ↔ e ∈ firstSideEdgeSet H T v U := by
      simp [P, hJ0]
    have hP1_iff : P 1 ↔ e ∈ secondSideEdgeSet H T v U := by
      simp [P, hJ1]
    have hmemy : e ∈ firstSideEdgeSet H T v U ∪ secondSideEdgeSet H T v U := by
      rw [firstSideEdgeSet_union_secondSideEdgeSet]
      exact he
    by_cases h1 : e ∈ firstSideEdgeSet H T v U
    · have hP0 : P 0 := hP0_iff.mpr h1
      have hP1 : ¬ P 1 := by
        intro h
        have h2 : e ∈ secondSideEdgeSet H T v U := hP1_iff.mp h
        exact (Set.disjoint_left.mp
          (firstSideEdgeSet_disjoint_secondSideEdgeSet H T v U) h1 h2).elim
      have hcard : Nat.card {i : Fin 2 // P i} = 1 :=
        natCard_fin2_subtype_eq_one P hP0 hP1
      simpa [P] using hcard
    · have h2 : e ∈ secondSideEdgeSet H T v U := by
        have hmem := (Set.mem_union e _ _).mp hmemy
        exact hmem.resolve_left h1
      have hP0 : ¬ P 0 := by
        intro h
        exact h1 (hP0_iff.mp h)
      have hP1 : P 1 := hP1_iff.mpr h2
      have hcard : Nat.card {i : Fin 2 // P i} = 1 :=
        natCard_fin2_subtype_eq_one' P hP0 hP1
      simpa [P] using hcard


lemma exists_smallBlock_exactCover
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (hg5 : 5 ≤ stampedRank F (H : StampedSubgraph G S))
    (hsmall : ∀ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
      (blockRank F (H : StampedSubgraph G S) C : ℝ) <
        (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5) :
    ∃ (v : H.1.sub.verts) (U : Finset H.1.sub.verts),
      ∃ (hU : U ⊆ T.neighborFinset v),
        IsExactCover H 1 (smallBlockCover H T hTle hT v U hU) := by
  classical
  let g := stampedRank F (H : StampedSubgraph G S)
  obtain ⟨v, U, hU, h1low, h2low⟩ :=
    exists_split_with_rank_lower_bounds F H T hTle hT hg5 hsmall
  have hgpos : (0 : ℝ) < (g : ℝ) / 5 := by
    have hg5R : (5 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg5
    linarith
  have hpos1R : (0 : ℝ) < (stampedRank F (firstSideConnected H T hTle hT v U hU).1 : ℝ) :=
    lt_of_lt_of_le hgpos h1low
  have hpos2R : (0 : ℝ) < (stampedRank F (secondSideConnected H T hTle hT v U hU).1 : ℝ) :=
    lt_of_lt_of_le hgpos h2low
  have hpos1 : 0 < stampedRank F (firstSideConnected H T hTle hT v U hU).1 := by
    exact_mod_cast hpos1R
  have hpos2 : 0 < stampedRank F (secondSideConnected H T hTle hT v U hU).1 := by
    exact_mod_cast hpos2R
  exact ⟨v, U, hU,
    smallBlockCover_isExactCover_of_pos_rank F H T hTle hT v U hU hpos1 hpos2⟩

structure SmallBlockSplit (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S) where
  T : SimpleGraph H.1.sub.verts
  hTle : T ≤ H.1.sub.coe
  hT : T.IsTree
  v : H.1.sub.verts
  U : Finset H.1.sub.verts
  hU : U ⊆ T.neighborFinset v
  hcover : IsExactCover H 1 (smallBlockCover H T hTle hT v U hU)
  hrank0 : (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5 ≤
    (stampedRank F (smallBlockCover H T hTle hT v U hU 0).1 : ℝ)
  hrank1 : (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5 ≤
    (stampedRank F (smallBlockCover H T hTle hT v U hU 1).1 : ℝ)

lemma exists_smallBlockSplit
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (hg5 : 5 ≤ stampedRank F (H : StampedSubgraph G S))
    (hsmall : ∀ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
      (blockRank F (H : StampedSubgraph G S) C : ℝ) <
        (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5) :
    Nonempty (SmallBlockSplit F H) := by
  classical
  obtain ⟨T, hTle, hT⟩ := H.2.coe.exists_isTree_le
  have hgpos : (0 : ℝ) < (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5 := by
    have hg5R : (5 : ℝ) ≤ (stampedRank F (H : StampedSubgraph G S) : ℝ) := by
      exact_mod_cast hg5
    linarith
  obtain ⟨v, U, hU, h1low, h2low⟩ :=
    exists_split_with_rank_lower_bounds F H T hTle hT hg5 hsmall
  have hpos1R : (0 : ℝ) < (stampedRank F (firstSideConnected H T hTle hT v U hU).1 : ℝ) :=
    lt_of_lt_of_le hgpos h1low
  have hpos2R : (0 : ℝ) < (stampedRank F (secondSideConnected H T hTle hT v U hU).1 : ℝ) :=
    lt_of_lt_of_le hgpos h2low
  have hpos1 : 0 < stampedRank F (firstSideConnected H T hTle hT v U hU).1 := by
    exact_mod_cast hpos1R
  have hpos2 : 0 < stampedRank F (secondSideConnected H T hTle hT v U hU).1 := by
    exact_mod_cast hpos2R
  have hcover : IsExactCover H 1 (smallBlockCover H T hTle hT v U hU) :=
    smallBlockCover_isExactCover_of_pos_rank F H T hTle hT v U hU hpos1 hpos2
  have hr0 : (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5 ≤
      (stampedRank F (smallBlockCover H T hTle hT v U hU 0).1 : ℝ) := by
    simpa [smallBlockCover] using h1low
  have hr1 : (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5 ≤
      (stampedRank F (smallBlockCover H T hTle hT v U hU 1).1 : ℝ) := by
    simpa [smallBlockCover] using h2low
  exact ⟨{ T := T, hTle := hTle, hT := hT, v := v, U := U, hU := hU,
           hcover := hcover, hrank0 := hr0, hrank1 := hr1 }⟩

noncomputable def smallBlockSplitOf (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (hg5 : 5 ≤ stampedRank F (H : StampedSubgraph G S))
    (hsmall : ∀ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
      (blockRank F (H : StampedSubgraph G S) C : ℝ) <
        (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5) :
    SmallBlockSplit F H :=
  Classical.choice (exists_smallBlockSplit F H hg5 hsmall)

noncomputable def smallBlockPair (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (hg5 : 5 ≤ stampedRank F (H : StampedSubgraph G S))
    (hsmall : ∀ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
      (blockRank F (H : StampedSubgraph G S) C : ℝ) <
        (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5) :
    Fin 2 → ConnStampedSubgraph G S :=
  let s := smallBlockSplitOf F H hg5 hsmall
  smallBlockCover H s.T s.hTle s.hT s.v s.U s.hU


lemma firstSide_secondSide_edgeCount_eq (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    edgeCount (firstSideConnected H T hTle hT v U hU).1 +
      edgeCount (secondSideConnected H T hTle hT v U hU).1 =
      edgeCount (H : StampedSubgraph G S) := by
  classical
  rw [edgeCount_eq_ncard, edgeCount_eq_ncard, edgeCount_eq_ncard]
  rw [firstSideConnected_edgeSet, secondSideConnected_edgeSet]
  have hdisj := firstSideEdgeSet_disjoint_secondSideEdgeSet H T v U
  have hunion := firstSideEdgeSet_union_secondSideEdgeSet H T v U
  have h := Set.ncard_union_eq hdisj
  rw [hunion] at h
  exact h.symm

lemma firstSide_secondSide_distinguishedCount_eq
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    distinguishedCount F (firstSideConnected H T hTle hT v U hU).1 +
      distinguishedCount F (secondSideConnected H T hTle hT v U hU).1 =
      distinguishedCount F (H : StampedSubgraph G S) := by
  classical
  unfold distinguishedCount
  rw [firstSideConnected_edgeSet, secondSideConnected_edgeSet]
  have hdisj := firstSideEdgeSet_disjoint_secondSideEdgeSet H T v U
  have hunion := firstSideEdgeSet_union_secondSideEdgeSet H T v U
  have hdisjF : Disjoint (firstSideEdgeSet H T v U ∩ (F : Set (Sym2 V)))
      (secondSideEdgeSet H T v U ∩ (F : Set (Sym2 V))) := by
    rw [Set.disjoint_left]
    intro e he1 he2
    exact Set.disjoint_left.mp hdisj he1.1 he2.1
  have hunionF : (firstSideEdgeSet H T v U ∩ (F : Set (Sym2 V))) ∪
      (secondSideEdgeSet H T v U ∩ (F : Set (Sym2 V))) =
      (H : StampedSubgraph G S).sub.edgeSet ∩ (F : Set (Sym2 V)) := by
    rw [← Set.union_inter_distrib_right, hunion]
  have h := Set.ncard_union_eq hdisjF
  rw [hunionF] at h
  exact h.symm

lemma firstSide_secondSide_vertexCount_le (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    vertexCount (H : StampedSubgraph G S) + 1 ≤
      vertexCount (firstSideConnected H T hTle hT v U hU).1 +
      vertexCount (secondSideConnected H T hTle hT v U hU).1 := by
  classical
  have hV1 : (firstSideConnected H T hTle hT v U hU).1.sub.verts =
      firstSideVertices H T v U := by
    simp [firstSideConnected, firstSideStamped, firstSideSubgraph]
  have hV2 : (secondSideConnected H T hTle hT v U hU).1.sub.verts =
      branchVertices H T v (T.neighborFinset v \ U) := by
    simp [secondSideConnected, branchInduced]
  have h1le := firstSideConnected_le H T hTle hT v U hU
  have h2le := secondSideConnected_le H T hTle hT v U hU
  have h1v : (firstSideConnected H T hTle hT v U hU).1.sub.verts ⊆ H.1.sub.verts :=
    SimpleGraph.Subgraph.verts_mono h1le.1
  have h2v : (secondSideConnected H T hTle hT v U hU).1.sub.verts ⊆ H.1.sub.verts :=
    SimpleGraph.Subgraph.verts_mono h2le.1
  have hunion : (firstSideConnected H T hTle hT v U hU).1.sub.verts ∪
      (secondSideConnected H T hTle hT v U hU).1.sub.verts = H.1.sub.verts := by
    apply Set.Subset.antisymm
    · intro x hx
      rcases hx with hx | hx
      · exact h1v hx
      · exact h2v hx
    · intro x hx
      have hx' : x ∈ branchVertices H T v U ∪
          branchVertices H T v (T.neighborFinset v \ U) := by
        rw [branchVertices_union_compl H T hT v U hU]
        exact hx
      rcases hx' with hxV1 | hxV2
      · apply Or.inl
        rw [hV1]
        exact Or.inl hxV1
      · apply Or.inr
        rw [hV2]
        exact hxV2
  have hv1 : (v : V) ∈ (firstSideConnected H T hTle hT v U hU).1.sub.verts := by
    rw [hV1]
    exact Or.inl ⟨v, by simp [branchSet], rfl⟩
  have hv2 : (v : V) ∈ (secondSideConnected H T hTle hT v U hU).1.sub.verts := by
    rw [hV2]
    exact ⟨v, by simp [branchSet], rfl⟩
  have hcard := Set.ncard_union_add_ncard_inter
    (firstSideConnected H T hTle hT v U hU).1.sub.verts
    (secondSideConnected H T hTle hT v U hU).1.sub.verts
  rw [hunion] at hcard
  have hinter_card : 1 ≤
      ((firstSideConnected H T hTle hT v U hU).1.sub.verts ∩
        (secondSideConnected H T hTle hT v U hU).1.sub.verts).ncard := by
    apply (Set.ncard_pos (s := (firstSideConnected H T hTle hT v U hU).1.sub.verts ∩
      (secondSideConnected H T hTle hT v U hU).1.sub.verts)).mpr
    exact ⟨(v : V), ⟨hv1, hv2⟩⟩
  simp only [vertexCount]
  omega

lemma firstSide_secondSide_stampedRank_le
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    stampedRank F (firstSideConnected H T hTle hT v U hU).1 +
      stampedRank F (secondSideConnected H T hTle hT v U hU).1
      ≤ stampedRank F (H : StampedSubgraph G S) := by
  classical
  have he := firstSide_secondSide_edgeCount_eq H T hTle hT v U hU
  have hd := firstSide_secondSide_distinguishedCount_eq F H T hTle hT v U hU
  have hv := firstSide_secondSide_vertexCount_le H T hTle hT v U hU
  have hv1le : vertexCount (firstSideConnected H T hTle hT v U hU).1 ≤
      edgeCount (firstSideConnected H T hTle hT v U hU).1 + 1 +
        distinguishedCount F (firstSideConnected H T hTle hT v U hU).1 := by
    have h := vertexCount_le_edgeCount_add_one (firstSideConnected H T hTle hT v U hU)
    omega
  have hv2le : vertexCount (secondSideConnected H T hTle hT v U hU).1 ≤
      edgeCount (secondSideConnected H T hTle hT v U hU).1 + 1 +
        distinguishedCount F (secondSideConnected H T hTle hT v U hU).1 := by
    have h := vertexCount_le_edgeCount_add_one (secondSideConnected H T hTle hT v U hU)
    omega
  unfold stampedRank
  omega


lemma smallBlockCover_W_le
    (W : ConnStampedSubgraph G S → ℝ) (hW : ∀ H, 0 ≤ W H)
    (lam0 : ℝ) (hlam0 : 0 ≤ lam0)
    (hQ : SatisfiesExactCover (penalizedWeight (G := G) (S := S) lam0 W))
    (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    (hcover : IsExactCover H 1 (smallBlockCover H T hTle hT v U hU)) :
    W H ≤ W (smallBlockCover H T hTle hT v U hU 0) *
      W (smallBlockCover H T hTle hT v U hU 1) := by
  classical
  let J : Fin 2 → ConnStampedSubgraph G S := smallBlockCover H T hTle hT v U hU
  have hcoverJ : IsExactCover H 1 J := by simpa [J] using hcover
  have hQH : penalizedWeight lam0 W H ≤
      penalizedWeight lam0 W (J 0) * penalizedWeight lam0 W (J 1) := by
    have h := hQ (H := H) (p := 1) (J := J) (by norm_num) hcoverJ
    simpa [pow_one, Fin.prod_univ_two] using h
  have hbase := firstSide_secondSide_edgeCount_eq H T hTle hT v U hU
  have hk_nat : edgeCount (H : StampedSubgraph G S) =
      edgeCount (J 0 : StampedSubgraph G S) +
        edgeCount (J 1 : StampedSubgraph G S) := by
    simpa [J, smallBlockCover] using hbase.symm
  let kH : ℝ := (edgeCount (H : StampedSubgraph G S) : ℝ)
  let k0 : ℝ := (edgeCount (J 0 : StampedSubgraph G S) : ℝ)
  let k1 : ℝ := (edgeCount (J 1 : StampedSubgraph G S) : ℝ)
  have hk : kH = k0 + k1 := by
    dsimp [kH, k0, k1]
    rw [hk_nat]
    push_cast
    ring
  have hk0 : 0 ≤ k0 := by dsimp [k0]; positivity
  have hk1 : 0 ≤ k1 := by dsimp [k1]; positivity
  have hsq : k0 ^ 2 + k1 ^ 2 ≤ kH ^ 2 := by
    rw [hk]
    nlinarith [mul_nonneg hk0 hk1]
  have hle_exp : Real.exp (lam0 * k0 ^ 2) * Real.exp (lam0 * k1 ^ 2) ≤
      Real.exp (lam0 * kH ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [hsq, hlam0]
  have hQH2 : Real.exp (lam0 * kH ^ 2) * W H ≤
      (Real.exp (lam0 * k0 ^ 2) * Real.exp (lam0 * k1 ^ 2)) *
        (W (J 0) * W (J 1)) := by
    calc
      Real.exp (lam0 * kH ^ 2) * W H
          ≤ (Real.exp (lam0 * k0 ^ 2) * W (J 0)) *
              (Real.exp (lam0 * k1 ^ 2) * W (J 1)) := by
            simpa [penalizedWeight, kH, k0, k1] using hQH
      _ = (Real.exp (lam0 * k0 ^ 2) * Real.exp (lam0 * k1 ^ 2)) *
            (W (J 0) * W (J 1)) := by ring
  let A : ℝ := Real.exp (lam0 * kH ^ 2)
  have hApos : 0 < A := Real.exp_pos _
  have hPnonneg : 0 ≤ W (J 0) * W (J 1) := mul_nonneg (hW _) (hW _)
  have hineq1 : A * W H ≤
      (Real.exp (lam0 * k0 ^ 2) * Real.exp (lam0 * k1 ^ 2)) *
        (W (J 0) * W (J 1)) := by
    simpa [A] using hQH2
  have hineq2 : (Real.exp (lam0 * k0 ^ 2) * Real.exp (lam0 * k1 ^ 2)) *
        (W (J 0) * W (J 1)) ≤ A * (W (J 0) * W (J 1)) := by
    apply mul_le_mul_of_nonneg_right
    · simpa [A] using hle_exp
    · exact hPnonneg
  have hineq3 : A * W H ≤ A * (W (J 0) * W (J 1)) := le_trans hineq1 hineq2
  exact le_of_mul_le_mul_left hineq3 hApos


lemma isExactCover_two_edgeSet_union (H : ConnStampedSubgraph G S)
    (J : Fin 2 → ConnStampedSubgraph G S)
    (hJ : IsExactCover H 1 J) :
    (J 0).1.sub.edgeSet ∪ (J 1).1.sub.edgeSet = H.1.sub.edgeSet := by
  classical
  apply Set.Subset.antisymm
  · intro e he
    rcases he with he | he
    · exact SimpleGraph.Subgraph.edgeSet_mono (hJ.1 0).1 he
    · exact SimpleGraph.Subgraph.edgeSet_mono (hJ.1 1).1 he
  · intro e he
    have hcard := hJ.2.2 e he
    have hnon : Nonempty {i : Fin 2 // e ∈ (J i).1.sub.edgeSet} :=
      (Nat.card_eq_one_iff_unique.mp hcard).2
    obtain ⟨⟨i, hi⟩⟩ := hnon
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi

lemma smallBlockCover_verts_union (H : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v) :
    (smallBlockCover H T hTle hT v U hU 0).1.sub.verts ∪
      (smallBlockCover H T hTle hT v U hU 1).1.sub.verts = H.1.sub.verts := by
  classical
  have hV1 : (smallBlockCover H T hTle hT v U hU 0).1.sub.verts =
      firstSideVertices H T v U := by
    simp [smallBlockCover, firstSideConnected, firstSideStamped, firstSideSubgraph]
  have hV2 : (smallBlockCover H T hTle hT v U hU 1).1.sub.verts =
      branchVertices H T v (T.neighborFinset v \ U) := by
    simp [smallBlockCover, secondSideConnected, branchInduced]
  have h1le := smallBlockCover_le H T hTle hT v U hU 0
  have h2le := smallBlockCover_le H T hTle hT v U hU 1
  have h1v : (smallBlockCover H T hTle hT v U hU 0).1.sub.verts ⊆ H.1.sub.verts :=
    SimpleGraph.Subgraph.verts_mono h1le.1
  have h2v : (smallBlockCover H T hTle hT v U hU 1).1.sub.verts ⊆ H.1.sub.verts :=
    SimpleGraph.Subgraph.verts_mono h2le.1
  apply Set.Subset.antisymm
  · intro x hx
    rcases hx with hx | hx
    · exact h1v hx
    · exact h2v hx
  · intro x hx
    have hx' : x ∈ branchVertices H T v U ∪
        branchVertices H T v (T.neighborFinset v \ U) := by
      rw [branchVertices_union_compl H T hT v U hU]
      exact hx
    rcases hx' with hxV1 | hxV2
    · apply Or.inl
      rw [hV1]
      exact Or.inl hxV1
    · apply Or.inr
      rw [hV2]
      exact hxV2


lemma eq_of_smallBlockCover_eq
    (H H' : ConnStampedSubgraph G S)
    (T : SimpleGraph H.1.sub.verts) (hTle : T ≤ H.1.sub.coe) (hT : T.IsTree)
    (v : H.1.sub.verts) (U : Finset H.1.sub.verts) (hU : U ⊆ T.neighborFinset v)
    (T' : SimpleGraph H'.1.sub.verts) (hTle' : T' ≤ H'.1.sub.coe) (hT' : T'.IsTree)
    (v' : H'.1.sub.verts) (U' : Finset H'.1.sub.verts) (hU' : U' ⊆ T'.neighborFinset v')
    (hcover : IsExactCover H 1 (smallBlockCover H T hTle hT v U hU))
    (hcover' : IsExactCover H' 1 (smallBlockCover H' T' hTle' hT' v' U' hU'))
    (hJeq : smallBlockCover H T hTle hT v U hU =
      smallBlockCover H' T' hTle' hT' v' U' hU') :
    H = H' := by
  classical
  let J : Fin 2 → ConnStampedSubgraph G S := smallBlockCover H T hTle hT v U hU
  let J' : Fin 2 → ConnStampedSubgraph G S := smallBlockCover H' T' hTle' hT' v' U' hU'
  have hJ' : J' = J := hJeq.symm
  have hcoverJ : IsExactCover H 1 J := by simpa [J] using hcover
  have hcoverJ' : IsExactCover H' 1 J := by
    have h : IsExactCover H' 1 J' := by simpa [J'] using hcover'
    rw [hJ'] at h
    exact h
  have hverts_union_H : (J 0).1.sub.verts ∪ (J 1).1.sub.verts = H.1.sub.verts := by
    simpa [J] using smallBlockCover_verts_union H T hTle hT v U hU
  have hverts_union_H' : (J 0).1.sub.verts ∪ (J 1).1.sub.verts = H'.1.sub.verts := by
    have h : (J' 0).1.sub.verts ∪ (J' 1).1.sub.verts = H'.1.sub.verts := by
      simpa [J'] using smallBlockCover_verts_union H' T' hTle' hT' v' U' hU'
    rw [hJ'] at h
    exact h
  have hverts_eq : H.1.sub.verts = H'.1.sub.verts :=
    hverts_union_H.symm.trans hverts_union_H'
  have hedges_H : H.1.sub.edgeSet = (J 0).1.sub.edgeSet ∪ (J 1).1.sub.edgeSet :=
    (isExactCover_two_edgeSet_union H J hcoverJ).symm
  have hedges_H' : H'.1.sub.edgeSet = (J 0).1.sub.edgeSet ∪ (J 1).1.sub.edgeSet := by
    have h := isExactCover_two_edgeSet_union H' J' hcover'
    rw [show J' = J from hJ'] at h
    exact h.symm
  have hedges_eq : H.1.sub.edgeSet = H'.1.sub.edgeSet :=
    hedges_H.trans hedges_H'.symm
  have hsub : H.1.sub = H'.1.sub := by
    apply SimpleGraph.Subgraph.ext hverts_eq
    funext x y
    apply propext
    rw [← SimpleGraph.Subgraph.mem_edgeSet (G' := H.1.sub),
        ← SimpleGraph.Subgraph.mem_edgeSet (G' := H'.1.sub), hedges_eq]
  have hstamp : H.1.stamp = H'.1.stamp := by
    funext e
    by_cases he : e ∈ H.1.sub.edgeSet
    · have he_union : e ∈ (J 0).1.sub.edgeSet ∪ (J 1).1.sub.edgeSet := by
        rw [← hedges_H]
        exact he
      rcases (Set.mem_union e _ _).mp he_union with he0 | he1
      · have hH0 : H.1.stamp e = (J 0).1.stamp e :=
          (hcoverJ.1 0).2 e ((StampedSubgraph.stamp_ne_none_iff (J 0).1 e).mpr he0)
        have hH'0 : H'.1.stamp e = (J 0).1.stamp e :=
          (hcoverJ'.1 0).2 e ((StampedSubgraph.stamp_ne_none_iff (J 0).1 e).mpr he0)
        exact hH0.trans hH'0.symm
      · have hH1 : H.1.stamp e = (J 1).1.stamp e :=
          (hcoverJ.1 1).2 e ((StampedSubgraph.stamp_ne_none_iff (J 1).1 e).mpr he1)
        have hH'1 : H'.1.stamp e = (J 1).1.stamp e :=
          (hcoverJ'.1 1).2 e ((StampedSubgraph.stamp_ne_none_iff (J 1).1 e).mpr he1)
        exact hH1.trans hH'1.symm
    · have he' : e ∉ H'.1.sub.edgeSet := by
        intro h
        rw [← hedges_eq] at h
        exact he h
      rw [StampedSubgraph.stamp_eq_none_of_not_mem H.1 he,
          StampedSubgraph.stamp_eq_none_of_not_mem H'.1 he']
  have hsubeq : H.1 = H'.1 := StampedSubgraph.ext hsub hstamp
  exact Subtype.ext hsubeq


lemma smallBlockPair_hcover
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (hg5 : 5 ≤ stampedRank F (H : StampedSubgraph G S))
    (hsmall : ∀ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
      (blockRank F (H : StampedSubgraph G S) C : ℝ) <
        (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5) :
    IsExactCover H 1 (smallBlockPair F H hg5 hsmall) := by
  classical
  let s := smallBlockSplitOf F H hg5 hsmall
  have h : IsExactCover H 1 (smallBlockCover H s.T s.hTle s.hT s.v s.U s.hU) := s.hcover
  simpa [smallBlockPair, s] using h

lemma smallBlockPair_rank0
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (hg5 : 5 ≤ stampedRank F (H : StampedSubgraph G S))
    (hsmall : ∀ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
      (blockRank F (H : StampedSubgraph G S) C : ℝ) <
        (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5) :
    (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5 ≤
      (stampedRank F (smallBlockPair F H hg5 hsmall 0).1 : ℝ) := by
  classical
  let s := smallBlockSplitOf F H hg5 hsmall
  have h : (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5 ≤
      (stampedRank F (smallBlockCover H s.T s.hTle s.hT s.v s.U s.hU 0).1 : ℝ) := s.hrank0
  simpa [smallBlockPair, s] using h

lemma smallBlockPair_rank1
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (hg5 : 5 ≤ stampedRank F (H : StampedSubgraph G S))
    (hsmall : ∀ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
      (blockRank F (H : StampedSubgraph G S) C : ℝ) <
        (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5) :
    (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5 ≤
      (stampedRank F (smallBlockPair F H hg5 hsmall 1).1 : ℝ) := by
  classical
  let s := smallBlockSplitOf F H hg5 hsmall
  have h : (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5 ≤
      (stampedRank F (smallBlockCover H s.T s.hTle s.hT s.v s.U s.hU 1).1 : ℝ) := s.hrank1
  simpa [smallBlockPair, s] using h

lemma smallBlockPair_W_le
    (F : Finset (Sym2 V)) (W : ConnStampedSubgraph G S → ℝ) (hW : ∀ H, 0 ≤ W H)
    (lam0 : ℝ) (hlam0 : 0 ≤ lam0)
    (hQ : SatisfiesExactCover (penalizedWeight (G := G) (S := S) lam0 W))
    (H : ConnStampedSubgraph G S)
    (hg5 : 5 ≤ stampedRank F (H : StampedSubgraph G S))
    (hsmall : ∀ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
      (blockRank F (H : StampedSubgraph G S) C : ℝ) <
        (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5) :
    W H ≤ W (smallBlockPair F H hg5 hsmall 0) *
      W (smallBlockPair F H hg5 hsmall 1) := by
  classical
  let s := smallBlockSplitOf F H hg5 hsmall
  have h := smallBlockCover_W_le W hW lam0 hlam0 hQ H s.T s.hTle s.hT s.v s.U s.hU s.hcover
  simpa [smallBlockPair, s] using h

lemma smallBlockPair_rank_sum_le
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (hg5 : 5 ≤ stampedRank F (H : StampedSubgraph G S))
    (hsmall : ∀ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
      (blockRank F (H : StampedSubgraph G S) C : ℝ) <
        (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5) :
    stampedRank F (smallBlockPair F H hg5 hsmall 0).1 +
      stampedRank F (smallBlockPair F H hg5 hsmall 1).1
      ≤ stampedRank F (H : StampedSubgraph G S) := by
  classical
  let s := smallBlockSplitOf F H hg5 hsmall
  have h := firstSide_secondSide_stampedRank_le F H s.T s.hTle s.hT s.v s.U s.hU
  simpa [smallBlockPair, smallBlockCover, s] using h


lemma smallBlockPair_rank0_lt
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (hg5 : 5 ≤ stampedRank F (H : StampedSubgraph G S))
    (hsmall : ∀ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
      (blockRank F (H : StampedSubgraph G S) C : ℝ) <
        (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5) :
    stampedRank F (smallBlockPair F H hg5 hsmall 0).1 <
      stampedRank F (H : StampedSubgraph G S) := by
  classical
  have h0 := smallBlockPair_rank0 F H hg5 hsmall
  have h1 := smallBlockPair_rank1 F H hg5 hsmall
  have hsum := smallBlockPair_rank_sum_le F H hg5 hsmall
  have hgpos : (0 : ℝ) < (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5 := by
    have hg5R : (5 : ℝ) ≤ (stampedRank F (H : StampedSubgraph G S) : ℝ) := by
      exact_mod_cast hg5
    linarith
  have hsumR : (stampedRank F (smallBlockPair F H hg5 hsmall 0).1 : ℝ) +
      (stampedRank F (smallBlockPair F H hg5 hsmall 1).1 : ℝ) ≤
      (stampedRank F (H : StampedSubgraph G S) : ℝ) := by
    exact_mod_cast hsum
  by_contra hlt
  have hge : stampedRank F (H : StampedSubgraph G S) ≤
      stampedRank F (smallBlockPair F H hg5 hsmall 0).1 := by omega
  have hgeR : (stampedRank F (H : StampedSubgraph G S) : ℝ) ≤
      (stampedRank F (smallBlockPair F H hg5 hsmall 0).1 : ℝ) := by
    exact_mod_cast hge
  have h1pos : (0 : ℝ) < (stampedRank F (smallBlockPair F H hg5 hsmall 1).1 : ℝ) :=
    lt_of_lt_of_le hgpos h1
  linarith

lemma smallBlockPair_rank1_lt
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (hg5 : 5 ≤ stampedRank F (H : StampedSubgraph G S))
    (hsmall : ∀ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
      (blockRank F (H : StampedSubgraph G S) C : ℝ) <
        (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5) :
    stampedRank F (smallBlockPair F H hg5 hsmall 1).1 <
      stampedRank F (H : StampedSubgraph G S) := by
  classical
  have h0 := smallBlockPair_rank0 F H hg5 hsmall
  have h1 := smallBlockPair_rank1 F H hg5 hsmall
  have hsum := smallBlockPair_rank_sum_le F H hg5 hsmall
  have hgpos : (0 : ℝ) < (stampedRank F (H : StampedSubgraph G S) : ℝ) / 5 := by
    have hg5R : (5 : ℝ) ≤ (stampedRank F (H : StampedSubgraph G S) : ℝ) := by
      exact_mod_cast hg5
    linarith
  have hsumR : (stampedRank F (smallBlockPair F H hg5 hsmall 0).1 : ℝ) +
      (stampedRank F (smallBlockPair F H hg5 hsmall 1).1 : ℝ) ≤
      (stampedRank F (H : StampedSubgraph G S) : ℝ) := by
    exact_mod_cast hsum
  by_contra hlt
  have hge : stampedRank F (H : StampedSubgraph G S) ≤
      stampedRank F (smallBlockPair F H hg5 hsmall 1).1 := by omega
  have hgeR : (stampedRank F (H : StampedSubgraph G S) : ℝ) ≤
      (stampedRank F (smallBlockPair F H hg5 hsmall 1).1 : ℝ) := by
    exact_mod_cast hge
  have h0pos : (0 : ℝ) < (stampedRank F (smallBlockPair F H hg5 hsmall 0).1 : ℝ) :=
    lt_of_lt_of_le hgpos h0
  linarith


def HasSmallBlocks (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S) (g : ℕ) : Prop :=
  stampedRank F (H : StampedSubgraph G S) = g ∧
    ∀ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
      (blockRank F (H : StampedSubgraph G S) C : ℝ) < (g : ℝ) / 5

noncomputable def smallBlockPairOn (F : Finset (Sym2 V)) (g : ℕ) (hg5 : 5 ≤ g) :
    {H : ConnStampedSubgraph G S // HasSmallBlocks F H g} →
    Fin 2 → ConnStampedSubgraph G S :=
  fun H =>
    let hg5' : 5 ≤ stampedRank F (H.1 : StampedSubgraph G S) := by
      simpa [HasSmallBlocks, H.2.1] using hg5
    let hsmall' : ∀ C : (blockGraph (H.1 : StampedSubgraph G S)).ConnectedComponent,
      (blockRank F (H.1 : StampedSubgraph G S) C : ℝ) <
        (stampedRank F (H.1 : StampedSubgraph G S) : ℝ) / 5 := by
      simpa [HasSmallBlocks, H.2.1] using H.2.2
    let s := smallBlockSplitOf F H.1 hg5' hsmall'
    smallBlockCover H.1 s.T s.hTle s.hT s.v s.U s.hU

lemma smallBlockPairOn_spec (F : Finset (Sym2 V)) (g : ℕ) (hg5 : 5 ≤ g)
    (H : {H : ConnStampedSubgraph G S // HasSmallBlocks F H g}) :
    ∃ s : SmallBlockSplit F H.1,
      smallBlockPairOn F g hg5 H = smallBlockCover H.1 s.T s.hTle s.hT s.v s.U s.hU := by
  classical
  let hg5' : 5 ≤ stampedRank F (H.1 : StampedSubgraph G S) := by
    simpa [HasSmallBlocks, H.2.1] using hg5
  let hsmall' : ∀ C : (blockGraph (H.1 : StampedSubgraph G S)).ConnectedComponent,
    (blockRank F (H.1 : StampedSubgraph G S) C : ℝ) <
      (stampedRank F (H.1 : StampedSubgraph G S) : ℝ) / 5 := by
    simpa [HasSmallBlocks, H.2.1] using H.2.2
  let s := smallBlockSplitOf F H.1 hg5' hsmall'
  refine ⟨s, rfl⟩


lemma smallBlockPairOn_injective (F : Finset (Sym2 V)) (g : ℕ) (hg5 : 5 ≤ g) :
    Function.Injective (smallBlockPairOn (G := G) (S := S) F g hg5) := by
  classical
  intro H H' hpair
  obtain ⟨s, hs⟩ := smallBlockPairOn_spec F g hg5 H
  obtain ⟨s', hs'⟩ := smallBlockPairOn_spec F g hg5 H'
  have hpair' : smallBlockCover H.1 s.T s.hTle s.hT s.v s.U s.hU =
      smallBlockCover H'.1 s'.T s'.hTle s'.hT s'.v s'.U s'.hU := by
    rw [← hs, ← hs']
    exact hpair
  have heq : H.1 = H'.1 :=
    eq_of_smallBlockCover_eq H.1 H'.1
      s.T s.hTle s.hT s.v s.U s.hU
      s'.T s'.hTle s'.hT s'.v s'.U s'.hU
      s.hcover s'.hcover hpair'
  exact Subtype.ext heq


lemma smallBlockPairOn_apply (F : Finset (Sym2 V)) (g : ℕ) (hg5 : 5 ≤ g)
    (H : {H : ConnStampedSubgraph G S // HasSmallBlocks F H g}) :
    smallBlockPairOn F g hg5 H =
      smallBlockPair F H.1 (by simpa [HasSmallBlocks, H.2.1] using hg5)
        (by simpa [HasSmallBlocks, H.2.1] using H.2.2) := by
  rfl


lemma smallBlockPairOn_rank0 (F : Finset (Sym2 V)) (g : ℕ) (hg5 : 5 ≤ g)
    (H : {H : ConnStampedSubgraph G S // HasSmallBlocks F H g}) :
    (g : ℝ) / 5 ≤ (stampedRank F (smallBlockPairOn F g hg5 H 0).1 : ℝ) := by
  classical
  have h := smallBlockPair_rank0 F H.1 (by simpa [HasSmallBlocks, H.2.1] using hg5)
    (by simpa [HasSmallBlocks, H.2.1] using H.2.2)
  rw [smallBlockPairOn_apply]
  simpa [H.2.1] using h

lemma smallBlockPairOn_rank1 (F : Finset (Sym2 V)) (g : ℕ) (hg5 : 5 ≤ g)
    (H : {H : ConnStampedSubgraph G S // HasSmallBlocks F H g}) :
    (g : ℝ) / 5 ≤ (stampedRank F (smallBlockPairOn F g hg5 H 1).1 : ℝ) := by
  classical
  have h := smallBlockPair_rank1 F H.1 (by simpa [HasSmallBlocks, H.2.1] using hg5)
    (by simpa [HasSmallBlocks, H.2.1] using H.2.2)
  rw [smallBlockPairOn_apply]
  simpa [H.2.1] using h

lemma smallBlockPairOn_rank0_lt (F : Finset (Sym2 V)) (g : ℕ) (hg5 : 5 ≤ g)
    (H : {H : ConnStampedSubgraph G S // HasSmallBlocks F H g}) :
    stampedRank F (smallBlockPairOn F g hg5 H 0).1 < g := by
  classical
  have h := smallBlockPair_rank0_lt F H.1 (by simpa [HasSmallBlocks, H.2.1] using hg5)
    (by simpa [HasSmallBlocks, H.2.1] using H.2.2)
  rw [smallBlockPairOn_apply]
  simpa [H.2.1] using h

lemma smallBlockPairOn_rank1_lt (F : Finset (Sym2 V)) (g : ℕ) (hg5 : 5 ≤ g)
    (H : {H : ConnStampedSubgraph G S // HasSmallBlocks F H g}) :
    stampedRank F (smallBlockPairOn F g hg5 H 1).1 < g := by
  classical
  have h := smallBlockPair_rank1_lt F H.1 (by simpa [HasSmallBlocks, H.2.1] using hg5)
    (by simpa [HasSmallBlocks, H.2.1] using H.2.2)
  rw [smallBlockPairOn_apply]
  simpa [H.2.1] using h

lemma smallBlockPairOn_W_le (F : Finset (Sym2 V)) (W : ConnStampedSubgraph G S → ℝ)
    (hW : ∀ H, 0 ≤ W H) (lam0 : ℝ) (hlam0 : 0 ≤ lam0)
    (hQ : SatisfiesExactCover (penalizedWeight (G := G) (S := S) lam0 W))
    (g : ℕ) (hg5 : 5 ≤ g)
    (H : {H : ConnStampedSubgraph G S // HasSmallBlocks F H g}) :
    W H.1 ≤ W (smallBlockPairOn F g hg5 H 0) * W (smallBlockPairOn F g hg5 H 1) := by
  classical
  have h := smallBlockPair_W_le F W hW lam0 hlam0 hQ H.1
    (by simpa [HasSmallBlocks, H.2.1] using hg5)
    (by simpa [HasSmallBlocks, H.2.1] using H.2.2)
  rw [smallBlockPairOn_apply]
  exact h

lemma sum_le_sum_of_injective_map {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (hf : Function.Injective f) (w : α → ℝ) (v : β → ℝ)
    (h_wv : ∀ a, w a ≤ v (f a)) (hv : ∀ b, 0 ≤ v b) :
    (∑ a, w a) ≤ ∑ b, v b := by
  classical
  calc
    (∑ a, w a) ≤ ∑ a, v (f a) := Finset.sum_le_sum (fun a _ => h_wv a)
    _ = ∑ b ∈ Finset.univ.image f, v b := by
      exact (Finset.sum_image (s := Finset.univ) (g := f) (f := v) hf.injOn).symm
    _ ≤ ∑ b, v b := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.subset_univ _
      · intro b _ _
        exact hv b

lemma sum_ite_subtype {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (f : α → ℝ) :
    (∑ x, if P x then f x else 0) = ∑ x : {x // P x}, f x.1 := by
  classical
  rw [← Finset.sum_filter (s := Finset.univ) (p := P) (f := f)]
  exact Finset.sum_subtype (s := Finset.univ.filter P) (p := P) (by intro x; simp) (f := f)

lemma sum_prod_subtype (α : Type*) [Fintype α] (P : α → Prop) [DecidablePred P] (f : α → ℝ) :
    (∑ b : {x // P x} × {x // P x}, f b.1.1 * f b.2.1) =
      (∑ x : {x // P x}, f x.1) ^ 2 := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    (∑ a : {x // P x}, ∑ b : {x // P x}, f a.1 * f b.1)
        = ∑ a : {x // P x}, f a.1 * (∑ b : {x // P x}, f b.1) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
    _ = (∑ a : {x // P x}, f a.1) * (∑ b : {x // P x}, f b.1) := by
          rw [← Finset.sum_mul]
    _ = (∑ a : {x // P x}, f a.1) ^ 2 := by
          rw [sq]

lemma sum_rank_ite_mem (F : Finset (Sym2 V)) (W : ConnStampedSubgraph G S → ℝ) (R : Finset ℕ) :
    (∑ H : ConnStampedSubgraph G S,
        if stampedRank F (H : StampedSubgraph G S) ∈ R then W H else 0)
      = ∑ j ∈ R, rankSum F W j := by
  classical
  unfold rankSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H _
  rw [Finset.sum_ite_eq]

lemma smallBlock_rankSum_le
    (F : Finset (Sym2 V)) (W : ConnStampedSubgraph G S → ℝ) (hW : ∀ H, 0 ≤ W H)
    (lam0 : ℝ) (hlam0 : 0 ≤ lam0)
    (hQ : SatisfiesExactCover (penalizedWeight (G := G) (S := S) lam0 W))
    (g : ℕ) (hg5 : 5 ≤ g) :
    (∑ H : ConnStampedSubgraph G S,
        if HasSmallBlocks F H g then W H else 0)
      ≤ (∑ j ∈ Finset.Icc (Nat.ceil ((g : ℝ) / 5)) (g - 1), rankSum F W j) ^ 2 := by
  classical
  let R := Finset.Icc (Nat.ceil ((g : ℝ) / 5)) (g - 1)
  let α := {H : ConnStampedSubgraph G S // HasSmallBlocks F H g}
  let P : ConnStampedSubgraph G S → Prop := fun H =>
    stampedRank F (H : StampedSubgraph G S) ∈ R
  let β := {H : ConnStampedSubgraph G S // P H} × {H : ConnStampedSubgraph G S // P H}
  let f : α → β := fun H =>
    (⟨smallBlockPairOn F g hg5 H 0, by
        change stampedRank F (smallBlockPairOn F g hg5 H 0).1 ∈
          Finset.Icc (Nat.ceil ((g : ℝ) / 5)) (g - 1)
        rw [Finset.mem_Icc]
        exact ⟨Nat.ceil_le.mpr (smallBlockPairOn_rank0 F g hg5 H),
          by have h := smallBlockPairOn_rank0_lt F g hg5 H; omega⟩⟩,
     ⟨smallBlockPairOn F g hg5 H 1, by
        change stampedRank F (smallBlockPairOn F g hg5 H 1).1 ∈
          Finset.Icc (Nat.ceil ((g : ℝ) / 5)) (g - 1)
        rw [Finset.mem_Icc]
        exact ⟨Nat.ceil_le.mpr (smallBlockPairOn_rank1 F g hg5 H),
          by have h := smallBlockPairOn_rank1_lt F g hg5 H; omega⟩⟩)
  have hf : Function.Injective f := by
    intro H H' hpair
    have h0 : smallBlockPairOn F g hg5 H 0 = smallBlockPairOn F g hg5 H' 0 :=
      congrArg (fun b : β => b.1.1) hpair
    have h1 : smallBlockPairOn F g hg5 H 1 = smallBlockPairOn F g hg5 H' 1 :=
      congrArg (fun b : β => b.2.1) hpair
    have hfun : smallBlockPairOn F g hg5 H = smallBlockPairOn F g hg5 H' := by
      funext i
      fin_cases i
      · exact h0
      · exact h1
    exact smallBlockPairOn_injective F g hg5 hfun
  have h_wv : ∀ a : α, W a.1 ≤ W (f a).1.1 * W (f a).2.1 := by
    intro a
    simpa [f] using smallBlockPairOn_W_le F W hW lam0 hlam0 hQ g hg5 a
  have hv : ∀ b : β, 0 ≤ W b.1.1 * W b.2.1 := by
    intro b
    exact mul_nonneg (hW _) (hW _)
  have hsum := sum_le_sum_of_injective_map f hf (fun a : α => W a.1)
    (fun b : β => W b.1.1 * W b.2.1) h_wv hv
  have hL : (∑ H : ConnStampedSubgraph G S, if HasSmallBlocks F H g then W H else 0)
      = ∑ a : α, W a.1 := sum_ite_subtype (fun H => HasSmallBlocks F H g) W
  have hR : (∑ b : β, W b.1.1 * W b.2.1)
      = (∑ j ∈ R, rankSum F W j) ^ 2 := by
    have hprod := sum_prod_subtype (ConnStampedSubgraph G S) P W
    have h1 : (∑ x : {H : ConnStampedSubgraph G S // P H}, W x.1)
        = ∑ j ∈ R, rankSum F W j := by
      rw [← sum_ite_subtype P W]
      exact sum_rank_ite_mem F W R
    rw [show (∑ b : β, W b.1.1 * W b.2.1) =
        (∑ x : {H : ConnStampedSubgraph G S // P H}, W x.1)^2 from hprod]
    rw [h1]
  calc
    (∑ H : ConnStampedSubgraph G S, if HasSmallBlocks F H g then W H else 0)
        = ∑ a : α, W a.1 := hL
    _ ≤ ∑ b : β, W b.1.1 * W b.2.1 := hsum
    _ = (∑ j ∈ R, rankSum F W j) ^ 2 := hR
    _ = (∑ j ∈ Finset.Icc (Nat.ceil ((g : ℝ) / 5)) (g - 1), rankSum F W j) ^ 2 := by
          rfl


lemma phi_ge_div_cube_root_five
    (φ : ℕ → ℝ) (R K g : ℕ)
    (hφpos : ∀ j, K ≤ j → j ≤ R → 0 < φ j)
    (hscale : ∀ j k, K ≤ j → j ≤ k → k ≤ R →
      φ k / (k : ℝ) ^ (1 / 3 : ℝ) ≤ φ j / (j : ℝ) ^ (1 / 3 : ℝ))
    (hK : 1 ≤ K) (hg5K : 5 * K ≤ g) (hgR : g ≤ R)
    {j : ℕ} (hjK : K ≤ j) (hjg : j < g) (hjR : j ≤ R)
    (hjg5 : (g : ℝ) / 5 ≤ (j : ℝ)) :
    φ g / (5 : ℝ) ^ (1 / 3 : ℝ) ≤ φ j := by
  have hgK : K ≤ g := by omega
  have hφg : 0 < φ g := hφpos g hgK hgR
  have hg5 : 5 ≤ g := by omega
  have hg_pos : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hg_rpow_pos : 0 < (g : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hg_pos _
  have hc_pos : 0 < (5 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hj_pos : 0 < (j : ℝ) := by
    have : (0 : ℝ) < (g : ℝ) / 5 := by positivity
    linarith
  have hj_rpow_pos : 0 < (j : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hj_pos _
  have hscale_jg := hscale j g hjK (le_of_lt hjg) hgR
  have hrpow_ge : (g : ℝ) ^ (1 / 3 : ℝ) / (5 : ℝ) ^ (1 / 3 : ℝ) ≤
      (j : ℝ) ^ (1 / 3 : ℝ) := by
    have hdiv : ((g : ℝ) / 5) ^ (1 / 3 : ℝ) =
        (g : ℝ) ^ (1 / 3 : ℝ) / (5 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [Real.div_rpow (by positivity) (by norm_num) (1 / 3 : ℝ)]
    have hmono := Real.rpow_le_rpow
      (by positivity : (0 : ℝ) ≤ (g : ℝ) / 5) hjg5 (by norm_num : (0 : ℝ) ≤ (1 / 3 : ℝ))
    rw [hdiv] at hmono
    exact hmono
  have hstep1 : (φ g / (g : ℝ) ^ (1 / 3 : ℝ)) * (j : ℝ) ^ (1 / 3 : ℝ) ≤ φ j := by
    exact (le_div_iff₀ hj_rpow_pos).mp hscale_jg
  have hnonneg : 0 ≤ φ g / (g : ℝ) ^ (1 / 3 : ℝ) :=
    div_nonneg (le_of_lt hφg) (le_of_lt hg_rpow_pos)
  have hstep2 : (φ g / (g : ℝ) ^ (1 / 3 : ℝ)) *
      ((g : ℝ) ^ (1 / 3 : ℝ) / (5 : ℝ) ^ (1 / 3 : ℝ)) ≤
      (φ g / (g : ℝ) ^ (1 / 3 : ℝ)) * (j : ℝ) ^ (1 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left hrpow_ge hnonneg
  have hleft_eq : (φ g / (g : ℝ) ^ (1 / 3 : ℝ)) *
      ((g : ℝ) ^ (1 / 3 : ℝ) / (5 : ℝ) ^ (1 / 3 : ℝ)) =
      φ g / (5 : ℝ) ^ (1 / 3 : ℝ) := by
    field_simp [ne_of_gt hg_rpow_pos, ne_of_gt hc_pos]
  calc
    φ g / (5 : ℝ) ^ (1 / 3 : ℝ)
        = (φ g / (g : ℝ) ^ (1 / 3 : ℝ)) *
            ((g : ℝ) ^ (1 / 3 : ℝ) / (5 : ℝ) ^ (1 / 3 : ℝ)) := hleft_eq.symm
    _ ≤ (φ g / (g : ℝ) ^ (1 / 3 : ℝ)) * (j : ℝ) ^ (1 / 3 : ℝ) := hstep2
    _ ≤ φ j := hstep1

lemma smallBlock_contribution_le_exp
    (F : Finset (Sym2 V)) (W : ConnStampedSubgraph G S → ℝ) (hW : ∀ H, 0 ≤ W H)
    (lam0 : ℝ) (hlam0 : 0 ≤ lam0)
    (hQ : SatisfiesExactCover (penalizedWeight (G := G) (S := S) lam0 W))
    (R K g : ℕ) (hK : 1 ≤ K) (hg5K : 5 * K ≤ g) (hgR : g ≤ R)
    (φ : ℕ → ℝ)
    (hφpos : ∀ j, K ≤ j → j ≤ R → 0 < φ j)
    (hscale : ∀ j k, K ≤ j → j ≤ k → k ≤ R →
      φ k / (k : ℝ) ^ (1 / 3 : ℝ) ≤ φ j / (j : ℝ) ^ (1 / 3 : ℝ))
    (hIH : ∀ j, K ≤ j → j < g → rankSum F W j ≤ Real.exp (-φ j)) :
    (∑ H : ConnStampedSubgraph G S,
        if HasSmallBlocks F H g then W H else 0)
      ≤ (R : ℝ) ^ 2 * Real.exp (-2 * (φ g / (5 : ℝ) ^ (1 / 3 : ℝ))) := by
  classical
  have hg5 : 5 ≤ g := by omega
  let s := Finset.Icc (Nat.ceil ((g : ℝ) / 5)) (g - 1)
  let c := (5 : ℝ) ^ (1 / 3 : ℝ)
  let E := Real.exp (-(φ g / c))
  have hsum : (∑ H : ConnStampedSubgraph G S,
        if HasSmallBlocks F H g then W H else 0)
      ≤ (∑ j ∈ s, rankSum F W j) ^ 2 := by
    simpa [s] using smallBlock_rankSum_le F W hW lam0 hlam0 hQ g hg5
  have hterm : ∀ j ∈ s, rankSum F W j ≤ E := by
    intro j hj
    have hjIcc := Finset.mem_Icc.mp hj
    have hj_ceil : Nat.ceil ((g : ℝ) / 5) ≤ j := hjIcc.1
    have hj_le : j ≤ g - 1 := hjIcc.2
    have hjK : K ≤ j := by
      have hKceil : K ≤ Nat.ceil ((g : ℝ) / 5) := by
        have hKge : (K : ℝ) ≤ (g : ℝ) / 5 := by
          have h5 : (5 : ℝ) * (K : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg5K
          linarith
        have hceil : (K : ℝ) ≤ (Nat.ceil ((g : ℝ) / 5) : ℝ) :=
          le_trans hKge (Nat.le_ceil _)
        exact_mod_cast hceil
      omega
    have hjg : j < g := by omega
    have hjR : j ≤ R := by omega
    have hphi : φ g / c ≤ φ j := by
      apply phi_ge_div_cube_root_five φ R K g hφpos hscale hK hg5K hgR hjK hjg hjR
      have hceil_le : (g : ℝ) / 5 ≤ (Nat.ceil ((g : ℝ) / 5) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil ((g : ℝ) / 5) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ceil
      linarith
    have hExp : Real.exp (-φ j) ≤ E := by
      apply Real.exp_le_exp.mpr
      linarith
    exact le_trans (hIH j hjK hjg) hExp
  have hsum_le : (∑ j ∈ s, rankSum F W j) ≤ (R : ℝ) * E := by
    have hcard : s.card ≤ R := by
      have hsubset : s ⊆ Finset.range R := by
        intro j hj
        rw [Finset.mem_range]
        have := (Finset.mem_Icc.mp hj).2
        omega
      calc
        s.card ≤ (Finset.range R).card := Finset.card_le_card hsubset
        _ = R := Finset.card_range R
    calc
      (∑ j ∈ s, rankSum F W j) ≤ ∑ j ∈ s, E := Finset.sum_le_sum hterm
      _ = (s.card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R : ℝ) * E := by
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast hcard
        · exact le_of_lt (Real.exp_pos _)
  have hsum_nonneg : 0 ≤ ∑ j ∈ s, rankSum F W j :=
    Finset.sum_nonneg (fun j _ => rankSum_nonneg F hW j)
  have hsquare : (∑ j ∈ s, rankSum F W j) ^ 2 ≤ ((R : ℝ) * E) ^ 2 :=
    pow_le_pow_left₀ hsum_nonneg hsum_le 2
  have hE_sq : E ^ 2 = Real.exp (-2 * (φ g / c)) := by
    dsimp [E]
    rw [← Real.exp_natCast_mul (2 : ℕ) (-(φ g / c))]
    congr 1
    ring
  calc
    (∑ H : ConnStampedSubgraph G S, if HasSmallBlocks F H g then W H else 0)
        ≤ (∑ j ∈ s, rankSum F W j) ^ 2 := hsum
    _ ≤ ((R : ℝ) * E) ^ 2 := hsquare
    _ = (R : ℝ) ^ 2 * Real.exp (-2 * (φ g / (5 : ℝ) ^ (1 / 3 : ℝ))) := by
          rw [mul_pow, hE_sq]


lemma no_bridge_deleteEdges_bridgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ e ∈ (G.deleteEdges (bridgeFinset G : Set (Sym2 V))).edgeSet,
      ¬ (G.deleteEdges (bridgeFinset G : Set (Sym2 V))).IsBridge e := by
  classical
  intro e he
  let B : Finset (Sym2 V) := bridgeFinset G
  let G' : SimpleGraph V := G.deleteEdges (B : Set (Sym2 V))
  have heG' : e ∈ G'.edgeSet := by simpa [G', B] using he
  have hdiff : e ∈ G.edgeSet \ (B : Set (Sym2 V)) := by
    simpa [SimpleGraph.edgeSet_deleteEdges, G'] using heG'
  have heG : e ∈ G.edgeSet := hdiff.1
  have heB : e ∉ (B : Set (Sym2 V)) := hdiff.2
  have hnotBridgeG : ¬ G.IsBridge e := by
    intro hb
    apply heB
    have hb' : e ∈ bridgeFinset G := by
      simp [bridgeFinset, heG, hb]
    simpa [B] using hb'
  have hex : ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ e ∈ p.edges := by
    by_contra h
    push_neg at h
    exact hnotBridgeG ((SimpleGraph.isBridge_iff_forall_cycle_notMem (G := G) (e := e) heG).mpr h)
  rcases hex with ⟨u, p, hp, hep⟩
  have hp_edges : ∀ f ∈ p.edges, f ∈ G'.edgeSet := by
    intro f hf
    have hfG : f ∈ G.edgeSet := p.edges_subset_edgeSet hf
    have hnotBridgeF : ¬ G.IsBridge f := by
      intro hb
      exact hb.notMem_edges_of_isCycle hp hf
    have hfB : f ∉ (B : Set (Sym2 V)) := by
      intro hfb
      have hfB' : f ∈ bridgeFinset G := by simpa [B] using hfb
      have := (Finset.mem_filter.mp hfB').2
      exact hnotBridgeF this
    dsimp [G']
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨hfG, hfB⟩
  let q : G'.Walk u u := p.transfer G' hp_edges
  have hqcycle : q.IsCycle := (SimpleGraph.Walk.isCycle_transfer (H := G') hp_edges).mpr hp
  have hqe : e ∈ q.edges := by
    rw [SimpleGraph.Walk.edges_transfer]
    exact hep
  have hnotBridgeG' : ¬ G'.IsBridge e := by
    intro hb
    exact hb.notMem_edges_of_isCycle hqcycle hqe
  simpa [G', B] using hnotBridgeG'


lemma blockGraph_no_bridge (H : StampedSubgraph G S) :
    ∀ e ∈ (blockGraph H).edgeSet, ¬ (blockGraph H).IsBridge e := by
  classical
  simpa [blockGraph] using no_bridge_deleteEdges_bridgeFinset (G := H.sub.coe)

lemma connectedComponent_toSimpleGraph_no_bridge
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (C : G.ConnectedComponent) :
    ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e := by
  classical
  intro e he
  let inc : C → V := ⇑((SimpleGraph.Embedding.induce (G := G) (s := C.supp)).toHom)
  have hinc_val : inc = (Subtype.val : C → V) := rfl
  let f : Sym2 V := Sym2.map inc e
  have hfG : f ∈ G.edgeSet := by
    have h := he
    change e ∈ (G.induce C.supp).edgeSet at h
    rw [SimpleGraph.edgeSet_induce] at h
    dsimp [f]
    rw [hinc_val]
    exact h
  have hnotBridgeG : ¬ G.IsBridge f := hG f hfG
  have hex : ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ f ∈ p.edges := by
    by_contra h
    push Not at h
    exact hnotBridgeG ((SimpleGraph.isBridge_iff_forall_cycle_notMem (G := G) (e := f) hfG).mpr h)
  rcases hex with ⟨u, p, hp, hfp⟩
  have hw_support : f.out.1 ∈ p.support := p.mem_support_of_mem_edges hfp (Sym2.out_fst_mem f)
  have hwC : f.out.1 ∈ C.supp := by
    have hmem : f.out.1 ∈ Sym2.map inc e := Sym2.out_fst_mem f
    obtain ⟨a, ha, haeq⟩ := (Sym2.mem_map).mp hmem
    rw [hinc_val] at haeq
    rw [← haeq]
    exact a.2
  have hsupport : ∀ x ∈ p.support, x ∈ C.supp := by
    intro x hx
    have hreach : G.Reachable x f.out.1 := p.reachable_of_mem_support hx hw_support
    have hcomp : G.connectedComponentMk x = C := by
      rw [← (C.mem_supp_iff f.out.1).mp hwC]
      exact SimpleGraph.ConnectedComponent.sound hreach
    exact (C.mem_supp_iff x).mpr hcomp
  let q : C.toSimpleGraph.Walk ⟨u, hsupport u p.start_mem_support⟩
      ⟨u, hsupport u p.end_mem_support⟩ := p.induce C.supp hsupport
  have hqcycle : q.IsCycle := by
    exact (SimpleGraph.Walk.isCycle_induce (c := p) (s := C.supp) (hc := hsupport)).mpr hp
  have hmap : q.map (SimpleGraph.Embedding.induce C.supp).toHom = p := by
    simpa [q] using (SimpleGraph.Walk.map_induce (s := C.supp) p hsupport)
  have hq_edges_map : q.edges.map (Sym2.map inc) = p.edges := by
    have h := congrArg SimpleGraph.Walk.edges hmap
    rw [SimpleGraph.Walk.edges_map] at h
    change (SimpleGraph.Walk.induce C.supp p hsupport).edges.map
      (Sym2.map (⇑((SimpleGraph.Embedding.induce (G := G) (s := C.supp)).toHom))) = p.edges
    exact h
  have hf_mem_map : f ∈ q.edges.map (Sym2.map inc) := by
    rw [hq_edges_map]
    exact hfp
  obtain ⟨e', he', he'eq⟩ := List.mem_map.mp hf_mem_map
  have he'_eq : e' = e := by
    have hinc_eq : Sym2.map inc e' = Sym2.map inc e := by
      simpa [f] using he'eq
    have hval_eq : Sym2.map (Subtype.val : C → V) e' =
        Sym2.map (Subtype.val : C → V) e := by
      simpa [hinc_val] using hinc_eq
    exact Sym2.map.injective
      (Subtype.val_injective : Function.Injective (Subtype.val : C → V)) hval_eq
  have hqe : e ∈ q.edges := by
    rw [← he'_eq]
    exact he'
  intro hb
  exact hb.notMem_edges_of_isCycle hqcycle hqe


lemma blockComponent_no_bridge (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) :
    ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e := by
  classical
  exact connectedComponent_toSimpleGraph_no_bridge (blockGraph H) (blockGraph_no_bridge H) C

lemma isBridge_of_degree_eq_one (G : SimpleGraph V) {v w : V}
    (hv : G.degree v = 1) (hadj : G.Adj v w) :
    G.IsBridge s(v, w) := by
  classical
  obtain ⟨w0, hw0adj, hw0uniq⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := G) (v := v)).mp hv
  have hw_eq : w = w0 := hw0uniq w hadj
  rw [SimpleGraph.isBridge_iff]
  intro hreach
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => exact G.irrefl (v := v) (by simpa using hadj)
  | @cons _ x _ h q =>
      have hG : G.Adj v x := (SimpleGraph.deleteEdges_adj).mp h |>.1
      have hnot : s(v, x) ∉ ({s(v, w)} : Set (Sym2 V)) := (SimpleGraph.deleteEdges_adj).mp h |>.2
      have hxw0 : x = w0 := hw0uniq x hG
      have hxw : x = w := hxw0.trans hw_eq.symm
      apply hnot
      rw [hxw]
      exact Set.mem_singleton (s(v, w))

lemma blockComponent_degree_ge_two
    (H : StampedSubgraph G S) (C : (blockGraph H).ConnectedComponent)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    ∀ v : C, 2 ≤ C.toSimpleGraph.degree v := by
  classical
  haveI : Nontrivial C := by
    obtain ⟨e, he⟩ := hEdge
    induction e using Sym2.ind with
    | _ x y =>
        have hadj : C.toSimpleGraph.Adj x y := (SimpleGraph.mem_edgeSet C.toSimpleGraph).mp he
        refine ⟨x, y, ?_⟩
        intro hxy
        exact (C.toSimpleGraph.irrefl (v := x)) (hxy ▸ hadj)
  have hconn := SimpleGraph.ConnectedComponent.connected_toSimpleGraph C
  have hnoBridge := blockComponent_no_bridge (H := H) C
  intro v
  have hpos : 0 < C.toSimpleGraph.degree v := hconn.preconnected.degree_pos_of_nontrivial v
  by_contra hlt
  have hdeg1 : C.toSimpleGraph.degree v = 1 := by omega
  obtain ⟨w, hadj, huniq⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := C.toSimpleGraph) (v := v)).mp hdeg1
  have hbridge : C.toSimpleGraph.IsBridge s(v, w) :=
    isBridge_of_degree_eq_one C.toSimpleGraph hdeg1 hadj
  have heEdge : s(v, w) ∈ C.toSimpleGraph.edgeSet :=
    (SimpleGraph.mem_edgeSet C.toSimpleGraph).mpr hadj
  exact hnoBridge s(v, w) heEdge hbridge


lemma card_le_edgeSet_ncard_add_one_of_connected
    {C : Type*} [Fintype C] [DecidableEq C] (B : SimpleGraph C) (hB : B.Connected) :
    Nat.card C ≤ B.edgeSet.ncard + 1 := by
  classical
  obtain ⟨T, hTle, hT⟩ := hB.exists_isTree_le
  haveI : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  haveI : Fintype B.edgeSet := Fintype.ofFinite B.edgeSet
  have htree := hT.card_edgeFinset
  have hcardT : T.edgeSet.ncard = T.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hle : T.edgeSet.ncard ≤ B.edgeSet.ncard := by
    exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hTle) (Set.toFinite B.edgeSet)
  have hcardB : (Fintype.card C : ℕ) = Nat.card C := Nat.card_eq_fintype_card.symm
  omega

lemma sum_degree_sub_two_eq_cycleRank
    (H : StampedSubgraph G S) (C : (blockGraph H).ConnectedComponent)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    (∑ v : C, (C.toSimpleGraph.degree v - 2)) =
      2 * (C.toSimpleGraph.edgeSet.ncard + 1 - Nat.card C) - 2 := by
  classical
  let B := C.toSimpleGraph
  have hdeg : ∀ v : C, 2 ≤ B.degree v := blockComponent_degree_ge_two H C hEdge
  have hconn : B.Connected := SimpleGraph.ConnectedComponent.connected_toSimpleGraph C
  have hsum_sub : (∑ v : C, (B.degree v - 2)) =
      (∑ v : C, B.degree v) - (∑ v : C, (2 : ℕ)) := by
    exact Finset.sum_tsub_distrib (s := Finset.univ) (f := fun v : C => B.degree v)
      (g := fun _ : C => (2 : ℕ)) (fun v _ => hdeg v)
  have hdegsum : (∑ v : C, B.degree v) = 2 * B.edgeFinset.card :=
    B.sum_degrees_eq_twice_card_edges
  have hcard : B.edgeSet.ncard = B.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hsum2 : (∑ v : C, (2 : ℕ)) = 2 * Nat.card C := by
    rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
    simp [mul_comm]
  have hge : Nat.card C ≤ B.edgeSet.ncard + 1 :=
    card_le_edgeSet_ncard_add_one_of_connected B hconn
  rw [hsum_sub, hdegsum, hsum2, hcard]
  omega


noncomputable def blockDistinguishedFinset (F : Finset (Sym2 V)) (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) : Finset (Sym2 C) := by
  classical
  exact C.toSimpleGraph.edgeFinset.filter (fun e =>
    Sym2.map (fun y : H.sub.verts => (y : V))
      (Sym2.map (fun x : C => (x : H.sub.verts)) e) ∈ F)

lemma blockDistinguishedFinset_card
    (F : Finset (Sym2 V)) (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) :
    (blockDistinguishedFinset F H C).card = blockDistinguished F H C := by
  classical
  let P : Sym2 C → Prop := fun e =>
    Sym2.map (fun y : H.sub.verts => (y : V))
      (Sym2.map (fun x : C => (x : H.sub.verts)) e) ∈ F
  have hset : (C.toSimpleGraph.edgeSet ∩ {e | P e}) =
      ↑(C.toSimpleGraph.edgeFinset.filter P) := by
    ext e
    simp [P, SimpleGraph.mem_edgeFinset]
  have hdef : blockDistinguished F H C = (C.toSimpleGraph.edgeSet ∩ {e | P e}).ncard := by
    simp [blockDistinguished, P]
  have hfin : blockDistinguishedFinset F H C = C.toSimpleGraph.edgeFinset.filter P := by
    simp [blockDistinguishedFinset, P]
  rw [hdef, hfin, hset, Set.ncard_coe_finset]

noncomputable def blockDistinguishedEndpoints (F : Finset (Sym2 V)) (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) : Finset C := by
  classical
  exact (blockDistinguishedFinset F H C).biUnion (fun e => e.toFinset)

lemma blockDistinguishedEndpoints_card_le
    (F : Finset (Sym2 V)) (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) :
    (blockDistinguishedEndpoints F H C).card ≤ 2 * blockDistinguished F H C := by
  classical
  let E := blockDistinguishedFinset F H C
  have hbi : (blockDistinguishedEndpoints F H C).card ≤ ∑ e ∈ E, (e.toFinset).card := by
    simpa [blockDistinguishedEndpoints, E] using
      (Finset.card_biUnion_le (s := E) (t := fun e : Sym2 C => e.toFinset))
  have hterm : ∀ e ∈ E, (e.toFinset).card = 2 := by
    intro e he
    have heEdge : e ∈ C.toSimpleGraph.edgeSet := by
      have := (Finset.mem_filter.mp he).1
      simpa [SimpleGraph.mem_edgeFinset, E, blockDistinguishedFinset] using this
    exact Sym2.card_toFinset_of_not_isDiag e
      (SimpleGraph.not_isDiag_of_mem_edgeSet C.toSimpleGraph heEdge)
  calc
    (blockDistinguishedEndpoints F H C).card ≤ ∑ e ∈ E, (e.toFinset).card := hbi
    _ = ∑ e ∈ E, (2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro e he
      exact hterm e he
    _ = 2 * E.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = 2 * blockDistinguished F H C := by
      rw [blockDistinguishedFinset_card]


lemma card_highDegree_vertices_le
    (H : StampedSubgraph G S) (C : (blockGraph H).ConnectedComponent)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    (Finset.univ.filter (fun v : C => 2 < C.toSimpleGraph.degree v)).card ≤
      2 * (C.toSimpleGraph.edgeSet.ncard + 1 - Nat.card C) - 2 := by
  classical
  let B := C.toSimpleGraph
  let S := Finset.univ.filter (fun v : C => 2 < B.degree v)
  have hS : S.card = ∑ v ∈ S, (1 : ℕ) := Finset.card_eq_sum_ones S
  have hsum1 : (∑ v ∈ S, (1 : ℕ)) ≤ ∑ v ∈ S, (B.degree v - 2) := by
    apply Finset.sum_le_sum
    intro v hv
    have hv' : 2 < B.degree v := (Finset.mem_filter.mp hv).2
    omega
  have hsum2 : (∑ v ∈ S, (B.degree v - 2)) ≤ ∑ v : C, (B.degree v - 2) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.subset_univ S
    · intro v _ hvnot
      have hdeg : 2 ≤ B.degree v := blockComponent_degree_ge_two H C hEdge v
      omega
  have hsum3 : (∑ v : C, (B.degree v - 2)) =
      2 * (B.edgeSet.ncard + 1 - Nat.card C) - 2 := by
    simpa [B] using sum_degree_sub_two_eq_cycleRank H C hEdge
  calc
    S.card = ∑ v ∈ S, (1 : ℕ) := hS
    _ ≤ ∑ v ∈ S, (B.degree v - 2) := hsum1
    _ ≤ ∑ v : C, (B.degree v - 2) := hsum2
    _ = 2 * (B.edgeSet.ncard + 1 - Nat.card C) - 2 := hsum3


lemma blockGraph_le_coe (H : StampedSubgraph G S) : blockGraph H ≤ H.sub.coe := by
  dsimp [blockGraph]
  exact SimpleGraph.deleteEdges_le _

lemma exists_adj_of_walk_mem_of_not_mem {α : Type*} (G : SimpleGraph α) {u v : α}
    (p : G.Walk u v) {K : Set α} (hu : u ∈ K) (hv : v ∉ K) :
    ∃ x ∈ K, ∃ y ∉ K, G.Adj x y := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons _ w _ h q ih =>
      by_cases hw : w ∈ K
      · exact ih hw hv
      · exact ⟨_, hu, _, hw, h⟩



lemma blockComponent_reachable_avoid_bridge
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (v w : C) (b : Sym2 H.1.sub.verts) (hb : b ∈ bridgeFinset H.1.sub.coe) :
    (H.1.sub.coe.deleteEdges {b}).Reachable v.1 w.1 := by
  classical
  obtain ⟨qC, hqC⟩ := (SimpleGraph.ConnectedComponent.connected_toSimpleGraph C).exists_isPath v w
  let q : (blockGraph (H : StampedSubgraph G S)).Walk v.1 w.1 := qC.map C.toSimpleGraph_hom
  let qH : H.1.sub.coe.Walk v.1 w.1 := q.mapLe (blockGraph_le_coe (H : StampedSubgraph G S))
  have hb_not : b ∉ qH.edges := by
    have hqH_edges : qH.edges = q.edges := SimpleGraph.Walk.edges_mapLe_eq_edges (blockGraph_le_coe (H : StampedSubgraph G S)) q
    rw [hqH_edges]
    intro hbq
    have hb_block : b ∈ (blockGraph (H : StampedSubgraph G S)).edgeSet := q.edges_subset_edgeSet hbq
    have hb_bridge : b ∈ (bridgeFinset H.1.sub.coe : Set (Sym2 H.1.sub.verts)) := by simpa using hb
    exact Set.disjoint_left.mp
      (blockGraph_edgeSet_disjoint_bridgeFinset (H : StampedSubgraph G S)) hb_block hb_bridge
  exact (SimpleGraph.Walk.toDeleteEdge b qH hb_not).reachable



lemma bridge_deleteEdges_reachable_partition
    (H : SimpleGraph V) (hconn : H.Connected) {x y : V}
    (hb : H.IsBridge s(x, y)) :
    ∀ z : V, (H.deleteEdges {s(x, y)}).Reachable x z ∨
      (H.deleteEdges {s(x, y)}).Reachable y z := by
  classical
  intro z
  by_cases hxz : (H.deleteEdges {s(x, y)}).Reachable x z
  · exact Or.inl hxz
  · right
    by_contra hyz
    obtain ⟨p, hp⟩ := (hconn.preconnected z x).exists_isPath
    have hbxy : ¬ (H.deleteEdges {s(x, y)}).Reachable x y :=
      (SimpleGraph.isBridge_iff).mp hb
    have hzx : ¬ (H.deleteEdges {s(x, y)}).Reachable z x := fun h => hxz h.symm
    have hzy : ¬ (H.deleteEdges {s(x, y)}).Reachable z y := fun h => hyz h.symm
    have hb_mem : s(x, y) ∈ p.edges :=
      p.mem_edges_of_not_reachable_deleteEdges (by simpa using hzx)
    exact (hp.notMem_edges_of_not_reachable hzy hbxy) hb_mem



noncomputable def blockEdgeSet (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) : Set (Sym2 H.sub.verts) :=
  Sym2.map (fun x : C => (x.1 : H.sub.verts)) '' C.toSimpleGraph.edgeSet

noncomputable def outsideBlockGraph (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) : SimpleGraph H.sub.verts :=
  H.sub.coe.deleteEdges (blockEdgeSet H C)

lemma blockEdgeSet_endpoints_mem (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) {e : Sym2 H.sub.verts}
    (he : e ∈ blockEdgeSet H C) :
    e.out.1 ∈ C.supp ∧ e.out.2 ∈ C.supp := by
  classical
  rcases he with ⟨e0, he0, rfl⟩
  constructor
  · have hmem : (Sym2.map (fun x : C => (x.1 : H.sub.verts)) e0).out.1 ∈
        Sym2.map (fun x : C => (x.1 : H.sub.verts)) e0 := Sym2.out_fst_mem _
    obtain ⟨a, ha, haeq⟩ := (Sym2.mem_map).mp hmem
    rw [← haeq]
    exact a.2
  · have hmem : (Sym2.map (fun x : C => (x.1 : H.sub.verts)) e0).out.2 ∈
        Sym2.map (fun x : C => (x.1 : H.sub.verts)) e0 := Sym2.out_snd_mem _
    obtain ⟨a, ha, haeq⟩ := (Sym2.mem_map).mp hmem
    rw [← haeq]
    exact a.2

lemma exterior_component_contains_block_vertex
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (x : H.1.sub.verts) :
    ∃ v : C, (outsideBlockGraph (H : StampedSubgraph G S) C).Reachable x v.1 := by
  classical
  let B := outsideBlockGraph (H : StampedSubgraph G S) C
  let K : B.ConnectedComponent := B.connectedComponentMk x
  have hxK : x ∈ K.supp := (K.mem_supp_iff x).mpr rfl
  by_contra hno
  push Not at hno
  obtain ⟨c0_val, hc0⟩ := C.nonempty_supp
  let c0 : C := ⟨c0_val, hc0⟩
  have hc0_not : c0.1 ∉ K.supp := by
    intro hc0K
    have hreach : B.Reachable x c0.1 := K.reachable_of_mem_supp hxK hc0K
    exact hno c0 hreach
  have hreachH : H.1.sub.coe.Reachable x c0.1 := H.2.coe.preconnected x c0.1
  obtain ⟨p, hp⟩ := hreachH.exists_isPath
  obtain ⟨u, huK, v, hvK, hadj⟩ :=
    exists_adj_of_walk_mem_of_not_mem H.1.sub.coe p hxK hc0_not
  have hnotBAdj : ¬ B.Adj u v := by
    intro hBadj
    exact hvK (K.mem_supp_of_adj_mem_supp huK hBadj)
  have hf_edge : s(u, v) ∈ H.1.sub.coe.edgeSet := (SimpleGraph.mem_edgeSet H.1.sub.coe).mpr hadj
  have hf_notB : s(u, v) ∉ B.edgeSet := by
    intro hmem
    exact hnotBAdj ((SimpleGraph.mem_edgeSet B).mp hmem)
  have hBedge : B.edgeSet = H.1.sub.coe.edgeSet \
      blockEdgeSet (H : StampedSubgraph G S) C := by
    dsimp [B, outsideBlockGraph]
    rw [SimpleGraph.edgeSet_deleteEdges]
  have hf_deleted : s(u, v) ∈ blockEdgeSet (H : StampedSubgraph G S) C := by
    by_contra hnot
    exact hf_notB (by rw [hBedge]; exact ⟨hf_edge, hnot⟩)
  obtain ⟨e0, he0, hfeq⟩ := hf_deleted
  have hmem : u ∈ Sym2.map (fun x : C => (x.1 : H.1.sub.verts)) e0 := by
    rw [hfeq]
    exact Sym2.mem_mk_left u v
  obtain ⟨a, ha, haeq⟩ := (Sym2.mem_map).mp hmem
  let uC : C := ⟨u, by rw [← haeq]; exact a.2⟩
  have hreachu : B.Reachable x u := K.reachable_of_mem_supp hxK huK
  exact hno uC hreachu



lemma blockGraph_edge_mem_blockEdgeSet_of_endpoints_mem
    (H : StampedSubgraph G S) (C : (blockGraph H).ConnectedComponent)
    {e : Sym2 H.sub.verts} (heB : e ∈ (blockGraph H).edgeSet)
    (he1 : e.out.1 ∈ C.supp) (he2 : e.out.2 ∈ C.supp) :
    e ∈ blockEdgeSet H C := by
  let x := e.out.1
  let y := e.out.2
  have hx : x ∈ C.supp := he1
  have hy : y ∈ C.supp := he2
  have he_eq : e = s(x, y) := e.out_eq.symm
  have hadjB : (blockGraph H).Adj x y := by
    have he' : s(x, y) ∈ (blockGraph H).edgeSet := by
      rw [he_eq] at heB
      exact heB
    exact (SimpleGraph.mem_edgeSet _).mp he'
  let xC : C := ⟨x, hx⟩
  let yC : C := ⟨y, hy⟩
  have hadjC : C.toSimpleGraph.Adj xC yC :=
    (SimpleGraph.ConnectedComponent.toSimpleGraph_adj C hx hy).mpr hadjB
  have heC : s(xC, yC) ∈ C.toSimpleGraph.edgeSet :=
    (SimpleGraph.mem_edgeSet C.toSimpleGraph).mpr hadjC
  refine ⟨s(xC, yC), heC, ?_⟩
  rw [he_eq]
  rfl

lemma walk_support_subset_connectedComponent {α : Type*} {G : SimpleGraph α}
    (C : G.ConnectedComponent) {u v : α} (p : G.Walk u v)
    (hu : u ∈ C.supp) : ∀ x ∈ p.support, x ∈ C.supp := by
  intro x hx
  have hreach : G.Reachable u x := p.reachable_of_mem_support p.start_mem_support hx
  have hcomp_u : G.connectedComponentMk u = C := (C.mem_supp_iff u).mp hu
  have hcomp : G.connectedComponentMk u = G.connectedComponentMk x :=
    SimpleGraph.ConnectedComponent.sound hreach
  exact (C.mem_supp_iff x).mpr (hcomp.symm.trans hcomp_u)



lemma exterior_component_unique_block_vertex
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    {v w : C}
    (hreach : (outsideBlockGraph (H : StampedSubgraph G S) C).Reachable v.1 w.1) :
    v = w := by
  classical
  by_contra hne
  let G0 := H.1.sub.coe
  let B := outsideBlockGraph (H : StampedSubgraph G S) C
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hle : B ≤ G0 := by
    dsimp [B, outsideBlockGraph]
    exact SimpleGraph.deleteEdges_le _
  let pH : G0.Walk v.1 w.1 := p.mapLe hle
  have hpHpath : pH.IsPath := (SimpleGraph.Walk.isPath_mapLe hle).mpr hp
  have hpHtrail : pH.IsTrail := hpHpath.isTrail
  have hbridge_not : ∀ b ∈ (bridgeFinset G0 : Set (Sym2 H.1.sub.verts)), b ∉ pH.edges := by
    intro b hb
    let x := b.out.1
    let y := b.out.2
    have hb_eq : b = s(x, y) := b.out_eq.symm
    have hb_fin : b ∈ bridgeFinset G0 := by simpa using hb
    have hb_bridge_b : G0.IsBridge b := by
      have h : b ∈ G0.edgeSet ∧ G0.IsBridge b := by simpa [bridgeFinset] using hb_fin
      exact h.2
    have hb_bridge : G0.IsBridge s(x, y) := by simpa [hb_eq] using hb_bridge_b
    have hblock_reach : (G0.deleteEdges {s(x, y)}).Reachable v.1 w.1 := by
      have h := blockComponent_reachable_avoid_bridge H C v w b hb_fin
      simpa [hb_eq] using h
    have hbridge_neg : ¬ (G0.deleteEdges {s(x, y)}).Reachable x y :=
      (SimpleGraph.isBridge_iff).mp hb_bridge
    have hpart := bridge_deleteEdges_reachable_partition G0 H.2.coe hb_bridge
    have hnot : s(x, y) ∉ pH.edges := by
      rcases hpart v.1 with hvx | hvy
      · rcases hpart w.1 with hwx | hwy
        · have hvy' : ¬ (G0.deleteEdges {s(x, y)}).Reachable v.1 y := by
            intro h
            exact hbridge_neg (hvx.trans h)
          have hwy' : ¬ (G0.deleteEdges {s(x, y)}).Reachable w.1 y := by
            intro h
            exact hbridge_neg (hwx.trans h)
          exact hpHtrail.notMem_edges_of_not_reachable hvy' hwy'
        · have hxy : (G0.deleteEdges {s(x, y)}).Reachable x y :=
            hvx.trans (hblock_reach.trans hwy.symm)
          exact (hbridge_neg hxy).elim
      · rcases hpart w.1 with hwx | hwy
        · have hxy : (G0.deleteEdges {s(x, y)}).Reachable x y :=
            hwx.trans (hblock_reach.symm.trans hvy.symm)
          exact (hbridge_neg hxy).elim
        · have hvx' : ¬ (G0.deleteEdges {s(x, y)}).Reachable v.1 x := by
            intro h
            exact hbridge_neg ((hvy.trans h).symm)
          have hwx' : ¬ (G0.deleteEdges {s(x, y)}).Reachable w.1 x := by
            intro h
            exact hbridge_neg ((hwy.trans h).symm)
          have hgraph_eq : G0.deleteEdges {s(x, y)} = G0.deleteEdges {s(y, x)} := by
            rw [Sym2.eq_swap]
          have hvx'' : ¬ (G0.deleteEdges {s(y, x)}).Reachable v.1 x := by
            rwa [hgraph_eq] at hvx'
          have hwx'' : ¬ (G0.deleteEdges {s(y, x)}).Reachable w.1 x := by
            rwa [hgraph_eq] at hwx'
          have hnot' := hpHtrail.notMem_edges_of_not_reachable (x := y) (y := x) hvx'' hwx''
          simpa [Sym2.eq_swap] using hnot'
    simpa [hb_eq] using hnot
  have hpH_edges_not_bridge : ∀ e ∈ pH.edges,
      e ∉ (bridgeFinset G0 : Set (Sym2 H.1.sub.verts)) := by
    intro e he heB
    exact hbridge_not e heB he
  let qB : (blockGraph (H : StampedSubgraph G S)).Walk v.1 w.1 :=
    pH.toDeleteEdges (bridgeFinset G0 : Set (Sym2 H.1.sub.verts)) (by
      intro e he
      exact hpH_edges_not_bridge e he)
  have hqB_support_subset : ∀ x ∈ qB.support, x ∈ C.supp := by
    apply walk_support_subset_connectedComponent C qB
    exact v.2
  have hqB_edges_subset : ∀ e ∈ qB.edges, e ∈ blockEdgeSet (H : StampedSubgraph G S) C := by
    intro e he
    have heB : e ∈ (blockGraph (H : StampedSubgraph G S)).edgeSet := qB.edges_subset_edgeSet he
    have h1 : e.out.1 ∈ C.supp :=
      hqB_support_subset e.out.1 (qB.mem_support_of_mem_edges he (Sym2.out_fst_mem e))
    have h2 : e.out.2 ∈ C.supp :=
      hqB_support_subset e.out.2 (qB.mem_support_of_mem_edges he (Sym2.out_snd_mem e))
    exact blockGraph_edge_mem_blockEdgeSet_of_endpoints_mem (H : StampedSubgraph G S) C heB h1 h2
  have hqB_edges : qB.edges = pH.edges := by
    simp only [qB, SimpleGraph.Walk.toDeleteEdges, G0, blockGraph]
    rw [SimpleGraph.Walk.edges_transfer]
  have hpH_edges : pH.edges = p.edges :=
    SimpleGraph.Walk.edges_mapLe_eq_edges hle p
  have hp_edges_disjoint : ∀ e ∈ p.edges, e ∉ blockEdgeSet (H : StampedSubgraph G S) C := by
    intro e he
    have heB : e ∈ B.edgeSet := p.edges_subset_edgeSet he
    have hBedge : B.edgeSet = G0.edgeSet \ blockEdgeSet (H : StampedSubgraph G S) C := by
      dsimp [B, outsideBlockGraph]
      rw [SimpleGraph.edgeSet_deleteEdges]
    rw [hBedge] at heB
    exact heB.2
  have hne_val : v.1 ≠ w.1 := by
    intro h
    exact hne (Subtype.ext h)
  have hnotnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hne_val
  have hedges_ne : p.edges ≠ [] := by
    intro h
    exact hnotnil ((SimpleGraph.Walk.edges_eq_nil).mp h)
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil p.edges hedges_ne
  have he_qB : e ∈ qB.edges := by
    rw [hqB_edges, hpH_edges]
    exact he
  exact (hp_edges_disjoint e he) (hqB_edges_subset e he_qB)



noncomputable def exteriorComponent (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent) (v : C) :
    (outsideBlockGraph (H : StampedSubgraph G S) C).ConnectedComponent :=
  (outsideBlockGraph (H : StampedSubgraph G S) C).connectedComponentMk v.1

lemma exteriorComponent_bijective
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent) :
    Function.Bijective (exteriorComponent H C) := by
  classical
  constructor
  · intro v w h
    apply exterior_component_unique_block_vertex H C
    exact SimpleGraph.ConnectedComponent.exact h
  · intro K
    obtain ⟨x, hx⟩ := K.nonempty_supp
    obtain ⟨v, hv⟩ := exterior_component_contains_block_vertex H C x
    refine ⟨v, ?_⟩
    have hKx : (outsideBlockGraph (H : StampedSubgraph G S) C).connectedComponentMk x = K :=
      (K.mem_supp_iff x).mp hx
    have hcomp := SimpleGraph.ConnectedComponent.sound hv
    show (outsideBlockGraph (H : StampedSubgraph G S) C).connectedComponentMk v.1 = K
    rw [← hcomp, hKx]

lemma card_block_eq_card_exteriorComponents
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent) :
    Nat.card C = Nat.card (outsideBlockGraph (H : StampedSubgraph G S) C).ConnectedComponent := by
  classical
  exact Nat.card_congr (Equiv.ofBijective (exteriorComponent H C)
    (exteriorComponent_bijective H C))



lemma ncard_blockEdgeSet_inter
    (F : Finset (Sym2 V)) (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) :
    (blockEdgeSet H C ∩
      {e | Sym2.map (fun y : H.sub.verts => (y : V)) e ∈ F}).ncard
      = blockDistinguished F H C := by
  classical
  let φ : Sym2 C → Sym2 H.sub.verts := Sym2.map (fun x : C => (x.1 : H.sub.verts))
  let ψ : Sym2 H.sub.verts → Sym2 V := Sym2.map (fun y : H.sub.verts => (y : V))
  have hφ : Function.Injective φ := by
    exact Sym2.map.injective (f := fun x : C => (x.1 : H.sub.verts)) Subtype.val_injective
  have hset : blockEdgeSet H C ∩ {e | ψ e ∈ F} =
      φ '' (C.toSimpleGraph.edgeSet ∩ {e | ψ (φ e) ∈ F}) := by
    ext e
    constructor
    · intro he
      rcases he with ⟨heImg, heF⟩
      rcases heImg with ⟨e0, he0, rfl⟩
      exact ⟨e0, ⟨he0, heF⟩, rfl⟩
    · intro he
      rcases he with ⟨e0, ⟨he0, heF⟩, rfl⟩
      exact ⟨⟨e0, he0, rfl⟩, heF⟩
  have hcard := Set.ncard_image_of_injective (C.toSimpleGraph.edgeSet ∩ {e | ψ (φ e) ∈ F}) hφ
  rw [hset, hcard]
  unfold blockDistinguished
  rfl



lemma blockEdgeSet_subset_coe_edgeSet (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) :
    blockEdgeSet H C ⊆ H.sub.coe.edgeSet := by
  classical
  intro e he
  rcases he with ⟨e0, he0, rfl⟩
  have hb : Sym2.map (fun x : C => (x.1 : H.sub.verts)) e0 ∈ (blockGraph H).edgeSet :=
    toSimpleGraph_edge_mem_blockGraph H C he0
  exact SimpleGraph.edgeSet_mono (blockGraph_le_coe H) hb

noncomputable def exteriorDistinguished (F : Finset (Sym2 V)) (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent)
    (K : (outsideBlockGraph H C).ConnectedComponent) : ℕ := by
  classical
  exact (K.toSimpleGraph.edgeSet ∩
    {e | Sym2.map (fun y : H.sub.verts => (y : V))
           (Sym2.map (fun x : K => (x : H.sub.verts)) e) ∈ F}).ncard

lemma sum_exteriorDistinguished
    (F : Finset (Sym2 V)) (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) :
    (∑ K : (outsideBlockGraph H C).ConnectedComponent, exteriorDistinguished F H C K)
      = distinguishedCount F H - blockDistinguished F H C := by
  classical
  let G0 := H.sub.coe
  let B := outsideBlockGraph H C
  let P : Set (Sym2 H.sub.verts) :=
    {e | Sym2.map (fun x : H.sub.verts => (x : V)) e ∈ F}
  have hBedge : B.edgeSet = G0.edgeSet \ blockEdgeSet H C := by
    dsimp [B, outsideBlockGraph, G0]
    rw [SimpleGraph.edgeSet_deleteEdges]
  have hsub : blockEdgeSet H C ⊆ G0.edgeSet := blockEdgeSet_subset_coe_edgeSet H C
  have hsplit : G0.edgeSet ∩ P = (blockEdgeSet H C ∩ P) ∪ (B.edgeSet ∩ P) := by
    ext e
    constructor
    · intro he
      rcases he with ⟨heG, heP⟩
      by_cases heB : e ∈ blockEdgeSet H C
      · exact Or.inl ⟨heB, heP⟩
      · refine Or.inr ⟨?_, heP⟩
        rw [hBedge]
        exact ⟨heG, heB⟩
    · intro h
      rcases h with ⟨heBlock, heP⟩ | ⟨heB, heP⟩
      · exact ⟨hsub heBlock, heP⟩
      · rw [hBedge] at heB
        exact ⟨heB.1, heP⟩
  have hdisj : Disjoint (blockEdgeSet H C ∩ P) (B.edgeSet ∩ P) := by
    rw [Set.disjoint_left]
    intro e he1 he2
    have heB := he2.1
    rw [hBedge] at heB
    exact heB.2 he1.1
  have hcardSplit : (G0.edgeSet ∩ P).ncard =
      (blockEdgeSet H C ∩ P).ncard + (B.edgeSet ∩ P).ncard := by
    rw [hsplit]
    exact Set.ncard_union_eq hdisj
  have htotal : (G0.edgeSet ∩ P).ncard = distinguishedCount F H :=
    (distinguishedCount_eq_ncard_preimage F H).symm
  have hblock : (blockEdgeSet H C ∩ P).ncard = blockDistinguished F H C :=
    ncard_blockEdgeSet_inter F H C
  have hBdist : (B.edgeSet ∩ P).ncard =
      ∑ K : B.ConnectedComponent, exteriorDistinguished F H C K := by
    have h := ncard_edgeSet_inter_eq_sum_components B P
    rw [h]
    apply Finset.sum_congr rfl
    intro K _
    congr 1
  have htotal_eq : distinguishedCount F H =
      blockDistinguished F H C + (B.edgeSet ∩ P).ncard := by
    rw [← htotal, hcardSplit, hblock]
  rw [← hBdist]
  omega



noncomputable def exteriorRank (F : Finset (Sym2 V)) (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent)
    (K : (outsideBlockGraph H C).ConnectedComponent) : ℕ :=
  K.toSimpleGraph.edgeSet.ncard + 1 + exteriorDistinguished F H C K - Nat.card K

lemma blockEdgeSet_ncard (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) :
    (blockEdgeSet H C).ncard = C.toSimpleGraph.edgeSet.ncard := by
  classical
  rw [blockEdgeSet]
  exact Set.ncard_image_of_injective _ (Sym2.map.injective
    (f := fun x : C => (x.1 : H.sub.verts)) Subtype.val_injective)

lemma stampedRank_eq_blockRank_add_sum_exteriorRank
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent) :
    stampedRank F (H : StampedSubgraph G S) =
      blockRank F (H : StampedSubgraph G S) C +
        (∑ K : (outsideBlockGraph (H : StampedSubgraph G S) C).ConnectedComponent,
          exteriorRank F (H : StampedSubgraph G S) C K) := by
  classical
  let Hs : StampedSubgraph G S := (H : StampedSubgraph G S)
  let B := outsideBlockGraph Hs C
  have hEdgeSum : (∑ K : B.ConnectedComponent, K.toSimpleGraph.edgeSet.ncard) =
      B.edgeSet.ncard := SimpleGraph.sum_connectedComponent_ncard_edgeSet (G := B)
  have hVertSum : (∑ K : B.ConnectedComponent, Nat.card K) = Nat.card H.1.sub.verts := by
    have h := SimpleGraph.sum_connectedComponent_ncard_supp (G := B)
    -- h : ∑ c, c.supp.ncard = Nat.card H.sub.verts
    simpa [SimpleGraph.ConnectedComponent.ncard_supp] using h
  have hOneSum : (∑ K : B.ConnectedComponent, (1 : ℕ)) = Nat.card C := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card]
    rw [← card_block_eq_card_exteriorComponents H C]
  have hDistSum : (∑ K : B.ConnectedComponent, exteriorDistinguished F Hs C K) =
      distinguishedCount F Hs - blockDistinguished F Hs C := by
    simpa [Hs, B] using sum_exteriorDistinguished F Hs C
  have hCompIneq : ∀ K : B.ConnectedComponent,
      Nat.card K ≤ K.toSimpleGraph.edgeSet.ncard + 1 +
        exteriorDistinguished F Hs C K := by
    intro K
    have hle : Nat.card K ≤ K.toSimpleGraph.edgeSet.ncard + 1 :=
      card_le_edgeSet_ncard_add_one_of_connected K.toSimpleGraph
        (SimpleGraph.ConnectedComponent.connected_toSimpleGraph K)
    omega
  have hSumSub : (∑ K : B.ConnectedComponent,
      exteriorRank F Hs C K) =
      (∑ K : B.ConnectedComponent,
        (K.toSimpleGraph.edgeSet.ncard + 1 + exteriorDistinguished F Hs C K)) -
      (∑ K : B.ConnectedComponent, Nat.card K) := by
    simp only [exteriorRank]
    rw [Finset.sum_tsub_distrib]
    intro K _
    exact hCompIneq K
  have hSumExpand : (∑ K : B.ConnectedComponent,
      (K.toSimpleGraph.edgeSet.ncard + 1 + exteriorDistinguished F Hs C K)) =
      (∑ K : B.ConnectedComponent, K.toSimpleGraph.edgeSet.ncard) +
      (∑ K : B.ConnectedComponent, (1 : ℕ)) +
      (∑ K : B.ConnectedComponent, exteriorDistinguished F Hs C K) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hBedgeNcard : B.edgeSet.ncard =
      edgeCount Hs - C.toSimpleGraph.edgeSet.ncard := by
    have hB : B.edgeSet = Hs.sub.coe.edgeSet \ blockEdgeSet Hs C := by
      dsimp [B, outsideBlockGraph]
      rw [SimpleGraph.edgeSet_deleteEdges]
    have hsub : blockEdgeSet Hs C ⊆ Hs.sub.coe.edgeSet :=
      blockEdgeSet_subset_coe_edgeSet Hs C
    rw [hB, Set.ncard_sdiff hsub, blockEdgeSet_ncard Hs C]
    rw [edgeCount_eq_coe_edgeSet_ncard]
  have hBlockRank : blockRank F Hs C =
      (C.toSimpleGraph.edgeSet.ncard + 1 - Nat.card C) + blockDistinguished F Hs C := rfl
  have hStamped : stampedRank F Hs = edgeCount Hs + 1 + distinguishedCount F Hs - vertexCount Hs := rfl
  have hVC : vertexCount Hs = Nat.card H.1.sub.verts := by
    exact vertexCount_eq_natCard Hs
  have hCcard : Nat.card C ≤ C.toSimpleGraph.edgeSet.ncard + 1 := by
    exact card_le_edgeSet_ncard_add_one_of_connected C.toSimpleGraph
      (SimpleGraph.ConnectedComponent.connected_toSimpleGraph C)
  have hIneqSum : (∑ K : B.ConnectedComponent, Nat.card K) ≤
      (∑ K : B.ConnectedComponent,
        (K.toSimpleGraph.edgeSet.ncard + 1 + exteriorDistinguished F Hs C K)) := by
    apply Finset.sum_le_sum
    intro K _
    exact hCompIneq K
  have hDistLe : blockDistinguished F Hs C ≤ distinguishedCount F Hs := by
    have hsum := distinguishedCount_eq_sum_blockDistinguished_add_bridges F Hs
    have hle : blockDistinguished F Hs C ≤
        ∑ C' : (blockGraph Hs).ConnectedComponent, blockDistinguished F Hs C' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ C)
    omega
  have hEdgeLe : C.toSimpleGraph.edgeSet.ncard ≤ edgeCount Hs := by
    have h := Set.ncard_le_ncard (blockEdgeSet_subset_coe_edgeSet Hs C)
    rw [blockEdgeSet_ncard Hs C] at h
    rw [← edgeCount_eq_coe_edgeSet_ncard] at h
    exact h
  have hNonneg : Nat.card H.1.sub.verts ≤
      (edgeCount Hs - C.toSimpleGraph.edgeSet.ncard) + Nat.card C +
        (distinguishedCount F Hs - blockDistinguished F Hs C) := by
    have h := hIneqSum
    rw [hVertSum, hSumExpand, hEdgeSum, hOneSum, hDistSum, hBedgeNcard] at h
    exact h
  rw [hSumSub, hSumExpand, hEdgeSum, hOneSum, hDistSum, hVertSum]
  rw [hBedgeNcard, hBlockRank, hStamped, hVC]
  omega


lemma card_positiveRank_le_sum {α : Type*} [Fintype α] (f : α → ℕ) :
    (Finset.univ.filter (fun a => 0 < f a)).card ≤ ∑ a : α, f a := by
  classical
  let S := Finset.univ.filter (fun a : α => 0 < f a)
  have h1 : S.card = ∑ a ∈ S, (1 : ℕ) := Finset.card_eq_sum_ones S
  have h2 : (∑ a ∈ S, (1 : ℕ)) ≤ ∑ a ∈ S, f a := by
    apply Finset.sum_le_sum
    intro a ha
    have hpos : 0 < f a := (Finset.mem_filter.mp ha).2
    omega
  have h3 : (∑ a ∈ S, f a) ≤ ∑ a : α, f a := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.subset_univ S
    · intro a _ _
      exact Nat.zero_le _
  calc
    S.card = ∑ a ∈ S, (1 : ℕ) := h1
    _ ≤ ∑ a ∈ S, f a := h2
    _ ≤ ∑ a : α, f a := h3

noncomputable def positiveExteriorVertices (F : Finset (Sym2 V))
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent) : Finset C := by
  classical
  exact Finset.univ.filter (fun v : C =>
    0 < exteriorRank F (H : StampedSubgraph G S) C (exteriorComponent H C v))

lemma positiveExteriorVertices_card_le
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent) :
    (positiveExteriorVertices F H C).card ≤
      stampedRank F (H : StampedSubgraph G S) -
        blockRank F (H : StampedSubgraph G S) C := by
  classical
  let Hs : StampedSubgraph G S := (H : StampedSubgraph G S)
  let B := outsideBlockGraph Hs C
  let φ : C → B.ConnectedComponent := exteriorComponent H C
  have hbij := exteriorComponent_bijective H C
  let S := positiveExteriorVertices F H C
  let T := Finset.univ.filter (fun K : B.ConnectedComponent =>
    0 < exteriorRank F Hs C K)
  have himage : S.image φ = T := by
    ext K
    constructor
    · intro hK
      rcases Finset.mem_image.mp hK with ⟨v, hv, rfl⟩
      have hpos : 0 < exteriorRank F Hs C (φ v) := by
        simpa [S, positiveExteriorVertices, φ] using (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
    · intro hK
      have hKpos : 0 < exteriorRank F Hs C K := (Finset.mem_filter.mp hK).2
      obtain ⟨v, hv⟩ := hbij.2 K
      refine Finset.mem_image.mpr ⟨v, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [φ, hv] using hKpos
      · exact hv
  have hcard_eq : S.card = T.card := by
    rw [← himage]
    exact (Finset.card_image_of_injective S hbij.1).symm
  have hposCard : T.card ≤ ∑ K : B.ConnectedComponent, exteriorRank F Hs C K :=
    card_positiveRank_le_sum (fun K : B.ConnectedComponent => exteriorRank F Hs C K)
  have hsum := stampedRank_eq_blockRank_add_sum_exteriorRank F H C
  calc
    (positiveExteriorVertices F H C).card = T.card := hcard_eq
    _ ≤ ∑ K : B.ConnectedComponent, exteriorRank F Hs C K := hposCard
    _ = stampedRank F Hs - blockRank F Hs C := by
      rw [hsum, Nat.add_sub_cancel_left]


noncomputable def blockHighDegreeVertices (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) : Finset C := by
  classical
  exact Finset.univ.filter (fun v : C => 2 < C.toSimpleGraph.degree v)

noncomputable def blockBasicMarks (F : Finset (Sym2 V))
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent) : Finset C := by
  classical
  exact (blockHighDegreeVertices (H : StampedSubgraph G S) C ∪
    blockDistinguishedEndpoints F (H : StampedSubgraph G S) C) ∪
    positiveExteriorVertices F H C

lemma card_blockBasicMarks_le
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    (blockBasicMarks F H C).card ≤
      (2 * (C.toSimpleGraph.edgeSet.ncard + 1 - Nat.card C) - 2) +
        2 * blockDistinguished F (H : StampedSubgraph G S) C +
        (stampedRank F (H : StampedSubgraph G S) -
          blockRank F (H : StampedSubgraph G S) C) := by
  classical
  let A := blockHighDegreeVertices (H : StampedSubgraph G S) C
  let B := blockDistinguishedEndpoints F (H : StampedSubgraph G S) C
  let D := positiveExteriorVertices F H C
  have hA : A.card ≤ 2 * (C.toSimpleGraph.edgeSet.ncard + 1 - Nat.card C) - 2 :=
    card_highDegree_vertices_le (H : StampedSubgraph G S) C hEdge
  have hB : B.card ≤ 2 * blockDistinguished F (H : StampedSubgraph G S) C :=
    blockDistinguishedEndpoints_card_le F (H : StampedSubgraph G S) C
  have hD : D.card ≤ stampedRank F (H : StampedSubgraph G S) -
      blockRank F (H : StampedSubgraph G S) C :=
    positiveExteriorVertices_card_le F H C
  have h1 := Finset.card_union_le (A ∪ B) D
  have h2 := Finset.card_union_le A B
  have hbasic : blockBasicMarks F H C = (A ∪ B) ∪ D := by
    rfl
  rw [hbasic]
  omega


lemma exists_blockMarks
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (h2 : 2 ≤ Nat.card C) :
    ∃ M : Finset C, blockBasicMarks F H C ⊆ M ∧
      2 ≤ M.card ∧ M.card ≤ max 2 (blockBasicMarks F H C).card := by
  classical
  let M0 := blockBasicMarks F H C
  by_cases h : 2 ≤ M0.card
  · refine ⟨M0, Finset.Subset.refl _, h, ?_⟩
    exact le_max_right _ _
  · let s := Finset.univ \ M0
    have hscard : 2 - M0.card ≤ s.card := by
      have hsub : M0 ⊆ (Finset.univ : Finset C) := Finset.subset_univ M0
      have hcard : s.card = Nat.card C - M0.card := by
        dsimp [s]
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Nat.card_eq_fintype_card]
      omega
    obtain ⟨extra, hextra_sub, hextra_card⟩ := Finset.exists_subset_card_eq hscard
    refine ⟨M0 ∪ extra, Finset.subset_union_left, ?_, ?_⟩
    · have hdisj : Disjoint M0 extra := by
        rw [Finset.disjoint_left]
        intro x hxM0 hxExtra
        have hxS : x ∈ s := hextra_sub hxExtra
        exact (Finset.mem_sdiff.mp hxS).2 hxM0
      rw [Finset.card_union_of_disjoint hdisj, hextra_card]
      omega
    · have hdisj : Disjoint M0 extra := by
        rw [Finset.disjoint_left]
        intro x hxM0 hxExtra
        have hxS : x ∈ s := hextra_sub hxExtra
        exact (Finset.mem_sdiff.mp hxS).2 hxM0
      rw [Finset.card_union_of_disjoint hdisj, hextra_card]
      omega


lemma one_le_blockCycleRank
    (H : StampedSubgraph G S) (C : (blockGraph H).ConnectedComponent)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    1 ≤ C.toSimpleGraph.edgeSet.ncard + 1 - Nat.card C := by
  classical
  let B := C.toSimpleGraph
  have hdeg : ∀ v : C, 2 ≤ B.degree v := blockComponent_degree_ge_two H C hEdge
  have hsum_ge : (∑ v : C, (2 : ℕ)) ≤ ∑ v : C, B.degree v := by
    apply Finset.sum_le_sum
    intro v _
    exact hdeg v
  have hsum2 : (∑ v : C, (2 : ℕ)) = 2 * Nat.card C := by
    rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
    simp [mul_comm]
  have hdegsum : (∑ v : C, B.degree v) = 2 * B.edgeFinset.card :=
    B.sum_degrees_eq_twice_card_edges
  have hcard : B.edgeSet.ncard = B.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hve : Nat.card C ≤ B.edgeSet.ncard := by
    have h : 2 * Nat.card C ≤ 2 * B.edgeSet.ncard := by
      calc
        2 * Nat.card C = ∑ v : C, (2 : ℕ) := hsum2.symm
        _ ≤ ∑ v : C, B.degree v := hsum_ge
        _ = 2 * B.edgeFinset.card := hdegsum
        _ = 2 * B.edgeSet.ncard := by rw [hcard]
    omega
  dsimp [B] at hve ⊢
  omega


lemma two_le_natCard_of_edgeSet_nonempty {α : Type*} [Fintype α]
    (B : SimpleGraph α) (h : B.edgeSet.Nonempty) : 2 ≤ Nat.card α := by
  classical
  obtain ⟨e, he⟩ := h
  let x := e.out.1
  let y := e.out.2
  have hadj : B.Adj x y := by
    have he' : s(x, y) ∈ B.edgeSet := by
      rw [show e = s(x, y) from e.out_eq.symm] at he
      exact he
    exact (SimpleGraph.mem_edgeSet B).mp he'
  have hne : x ≠ y := by
    intro hxy
    rw [hxy] at hadj
    exact B.irrefl (v := y) hadj
  haveI : Nontrivial α := ⟨x, y, hne⟩
  have hcard : 1 < Fintype.card α := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  rw [Nat.card_eq_fintype_card]
  omega

lemma block_edgeSet_nonempty_of_blockRank_pos
    (F : Finset (Sym2 V)) (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent)
    (hpos : 0 < blockRank F H C) :
    C.toSimpleGraph.edgeSet.Nonempty := by
  classical
  let B := C.toSimpleGraph
  have hCnonempty : Nonempty C := by
    obtain ⟨c0, hc0⟩ := C.nonempty_supp
    exact ⟨⟨c0, hc0⟩⟩
  have hCpos : 0 < Nat.card C := Nat.card_pos
  by_cases hf : 0 < blockDistinguished F H C
  · have hset : (C.toSimpleGraph.edgeSet ∩
        {e | Sym2.map (fun y : H.sub.verts => (y : V))
          (Sym2.map (fun x : C => (x : H.sub.verts)) e) ∈ F}).Nonempty := by
      exact (Set.ncard_pos (s := C.toSimpleGraph.edgeSet ∩
        {e | Sym2.map (fun y : H.sub.verts => (y : V))
          (Sym2.map (fun x : C => (x : H.sub.verts)) e) ∈ F})).mp hf
    obtain ⟨e, he⟩ := hset
    exact ⟨e, he.1⟩
  · have hf0 : blockDistinguished F H C = 0 := by omega
    have hcycle : 0 < C.toSimpleGraph.edgeSet.ncard + 1 - Nat.card C := by
      unfold blockRank at hpos
      omega
    have hEdgePos : 0 < C.toSimpleGraph.edgeSet.ncard := by omega
    exact (Set.ncard_pos (s := C.toSimpleGraph.edgeSet)).mp hEdgePos

lemma two_le_block_card_of_blockRank_pos
    (F : Finset (Sym2 V)) (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent)
    (hpos : 0 < blockRank F H C) :
    2 ≤ Nat.card C :=
  two_le_natCard_of_edgeSet_nonempty C.toSimpleGraph
    (block_edgeSet_nonempty_of_blockRank_pos F H C hpos)


lemma blockMarks_card_le
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (hLargePos : 0 < blockRank F (H : StampedSubgraph G S) C)
    (hg5 : 5 ≤ stampedRank F (H : StampedSubgraph G S))
    (M : Finset C)
    (hMsub : blockBasicMarks F H C ⊆ M)
    (hMtwo : 2 ≤ M.card)
    (hMmax : M.card ≤ max 2 (blockBasicMarks F H C).card) :
    M.card ≤ stampedRank F (H : StampedSubgraph G S) +
      blockRank F (H : StampedSubgraph G S) C - 2 := by
  classical
  let Hs : StampedSubgraph G S := (H : StampedSubgraph G S)
  let r := C.toSimpleGraph.edgeSet.ncard + 1 - Nat.card C
  let f := blockDistinguished F Hs C
  let g := stampedRank F Hs
  let h := blockRank F Hs C
  have hgpos : 0 < h := by simpa [h, Hs] using hLargePos
  have hg5' : 5 ≤ g := by simpa [g, Hs] using hg5
  have hEdge : C.toSimpleGraph.edgeSet.Nonempty :=
    block_edgeSet_nonempty_of_blockRank_pos F Hs C hLargePos
  have hr : 1 ≤ r := one_le_blockCycleRank Hs C hEdge
  have hBasic : (blockBasicMarks F H C).card ≤ 2 * r - 2 + 2 * f + (g - h) := by
    have h := card_blockBasicMarks_le F H C hEdge
    simpa [r, f, g, h, Hs] using h
  have hrank : g = h + (∑ K : (outsideBlockGraph Hs C).ConnectedComponent,
      exteriorRank F Hs C K) := by
    simpa [g, h, Hs] using stampedRank_eq_blockRank_add_sum_exteriorRank F H C
  have hle_hg : h ≤ g := by omega
  have hhf : h = r + f := rfl
  have harith : 2 * r - 2 + 2 * f + (g - h) = g + h - 2 := by omega
  have hbasic_le : (blockBasicMarks F H C).card ≤ g + h - 2 := by
    calc
      (blockBasicMarks F H C).card ≤ 2 * r - 2 + 2 * f + (g - h) := hBasic
      _ = g + h - 2 := harith
  change M.card ≤ g + h - 2
  by_cases h2 : 2 ≤ (blockBasicMarks F H C).card
  · have hMle : M.card ≤ (blockBasicMarks F H C).card := by
      have := hMmax
      rwa [max_eq_right h2] at this
    exact le_trans hMle hbasic_le
  · have hMle2 : M.card ≤ 2 := by
      have hle2 : (blockBasicMarks F H C).card ≤ 2 := by omega
      have := hMmax
      rwa [max_eq_left hle2] at this
    have hg2 : 2 ≤ g + h - 2 := by
      omega
    omega


lemma block_unmarked_degree_eq_two
    (H : StampedSubgraph G S) (C : (blockGraph H).ConnectedComponent)
    (M : Finset C)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (hHigh : blockHighDegreeVertices H C ⊆ M)
    {v : C} (hv : v ∉ M) :
    C.toSimpleGraph.degree v = 2 := by
  have hge : 2 ≤ C.toSimpleGraph.degree v := blockComponent_degree_ge_two H C hEdge v
  have hnotgt : ¬ 2 < C.toSimpleGraph.degree v := by
    intro hgt
    have hmem : v ∈ blockHighDegreeVertices H C := by
      simp [blockHighDegreeVertices, hgt]
    exact hv (hHigh hmem)
  omega


lemma degree_component_eq {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (K : G.ConnectedComponent) (v : K) :
    K.toSimpleGraph.degree v = G.degree v.1 := by
  classical
  have himg : (K.toSimpleGraph.neighborFinset v).image (fun w : K => w.1) =
      G.neighborFinset v.1 := by
    ext w
    constructor
    · intro hw
      rcases Finset.mem_image.mp hw with ⟨wK, hwK, rfl⟩
      have hadj : K.toSimpleGraph.Adj v wK :=
        (SimpleGraph.mem_neighborFinset K.toSimpleGraph v wK).mp hwK
      have hadjG : G.Adj v.1 wK.1 :=
        (SimpleGraph.ConnectedComponent.toSimpleGraph_adj K v.2 wK.2).mp hadj
      exact (SimpleGraph.mem_neighborFinset G v.1 wK.1).mpr hadjG
    · intro hw
      have hadjG : G.Adj v.1 w := (SimpleGraph.mem_neighborFinset G v.1 w).mp hw
      have hwK : w ∈ K.supp := K.mem_supp_of_adj_mem_supp v.2 hadjG
      let wK : K := ⟨w, hwK⟩
      have hadj : K.toSimpleGraph.Adj v wK :=
        (SimpleGraph.ConnectedComponent.toSimpleGraph_adj K v.2 hwK).mpr hadjG
      have hwKmem : wK ∈ K.toSimpleGraph.neighborFinset v :=
        (SimpleGraph.mem_neighborFinset K.toSimpleGraph v wK).mpr hadj
      exact Finset.mem_image.mpr ⟨wK, hwKmem, rfl⟩
  have hcard : (K.toSimpleGraph.neighborFinset v).card =
      (G.neighborFinset v.1).card := by
    rw [← himg]
    exact (Finset.card_image_of_injective _ Subtype.val_injective).symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree (G := K.toSimpleGraph) (v := v),
      ← SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := v.1)]
  exact hcard

lemma degree_induce_degree_add_inter
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (M : Finset α) (U : Set α) (hU : U = {x | x ∉ M}) (v : U) :
    G.degree v.1 = (G.induce U).degree v + (G.neighborFinset v.1 ∩ M).card := by
  classical
  let N := G.neighborFinset v.1
  have hUfinset : U.toFinset = Finset.univ \ M := by
    ext x
    simp [hU]
  have hmap := SimpleGraph.map_neighborFinset_induce (G := G) (s := U) (v := v)
  have hcard := congrArg Finset.card hmap
  simp only [Finset.card_map] at hcard
  have hNdiff : N \ M = N ∩ U.toFinset := by
    rw [hUfinset]
    ext x
    simp [N]
  have hUdegree : (G.induce U).degree v = (N \ M).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree (G := G.induce U) (v := v)]
    rw [hNdiff, ← hcard]
  have hdegN : G.degree v.1 = N.card := by
    dsimp [N]
  have hsplit := Finset.card_inter_add_card_sdiff N M
  rw [hUdegree, hdegN]
  have hNinter : G.neighborFinset v.1 ∩ M = N ∩ M := rfl
  rw [hNinter]
  have hsplit' : N.card = (N \ M).card + (N ∩ M).card := by omega
  exact hsplit'



lemma component_boundary_sum_eq
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (M : Finset α) (U : Set α)
    (hU : U = {x | x ∉ M}) (K : (G.induce U).ConnectedComponent)
    (hdeg : ∀ v : α, v ∉ M → G.degree v = 2) :
    (∑ v : K, (2 - (G.induce U).degree v.1)) =
      2 * Nat.card K - 2 * K.toSimpleGraph.edgeSet.ncard := by
  classical
  let B := G.induce U
  have hnotM : ∀ v : K, v.1.1 ∉ M := by
    intro v
    have hvU : v.1.1 ∈ U := v.1.2
    simpa [hU] using hvU
  have hle : ∀ v : K, B.degree v.1 ≤ 2 := by
    intro v
    have hsplit := degree_induce_degree_add_inter G M U hU v.1
    have hdegv : G.degree v.1.1 = 2 := hdeg v.1.1 (hnotM v)
    have hle' : B.degree v.1 ≤ G.degree v.1.1 := by
      rw [hsplit]
      exact Nat.le_add_right _ _
    rwa [hdegv] at hle'
  have hsum_sub : (∑ v : K, (2 - B.degree v.1)) =
      (∑ v : K, (2 : ℕ)) - (∑ v : K, B.degree v.1) := by
    rw [Finset.sum_tsub_distrib]
    intro v _
    exact hle v
  have hsum_two : (∑ v : K, (2 : ℕ)) = 2 * Nat.card K := by
    rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
    simp [mul_comm]
  have hdeg_eq : (∑ v : K, B.degree v.1) =
      (∑ v : K, K.toSimpleGraph.degree v) := by
    apply Finset.sum_congr rfl
    intro v _
    exact (degree_component_eq B K v).symm
  have hhand := K.toSimpleGraph.sum_degrees_eq_twice_card_edges
  have hcard : K.toSimpleGraph.edgeSet.ncard = K.toSimpleGraph.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hsum_sub, hsum_two, hdeg_eq, hhand]
  rw [← hcard]



lemma component_boundary_sum_eq_two
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (M : Finset α) (U : Set α)
    (hU : U = {x | x ∉ M})
    (hMnonempty : M.Nonempty) (hGconn : G.Connected)
    (K : (G.induce U).ConnectedComponent)
    (hdeg : ∀ v : α, v ∉ M → G.degree v = 2) :
    (∑ v : K, (2 - (G.induce U).degree v.1)) = 2 := by
  classical
  let B := G.induce U
  let s := Nat.card K
  let e := K.toSimpleGraph.edgeSet.ncard
  have hsum_eq : (∑ v : K, (2 - B.degree v.1)) = 2 * s - 2 * e := by
    simpa [B, s, e] using component_boundary_sum_eq G M U hU K hdeg
  have hnotM : ∀ v : K, v.1.1 ∉ M := by
    intro v
    have hvU : v.1.1 ∈ U := v.1.2
    simpa [hU] using hvU
  have hle2 : ∀ v : K, B.degree v.1 ≤ 2 := by
    intro v
    have hsplit := degree_induce_degree_add_inter G M U hU v.1
    have hdegv : G.degree v.1.1 = 2 := hdeg v.1.1 (hnotM v)
    have hle' : B.degree v.1 ≤ G.degree v.1.1 := by
      rw [hsplit]
      exact Nat.le_add_right _ _
    rwa [hdegv] at hle'
  have hsum_two : (∑ v : K, (2 : ℕ)) = 2 * s := by
    dsimp [s]
    rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
    simp [mul_comm]
  have hdegsum : (∑ v : K, B.degree v.1) = 2 * e := by
    have hdeg_eq : (∑ v : K, B.degree v.1) =
        (∑ v : K, K.toSimpleGraph.degree v) := by
      apply Finset.sum_congr rfl
      intro v _
      exact (degree_component_eq B K v).symm
    have hhand := K.toSimpleGraph.sum_degrees_eq_twice_card_edges
    have hcard : K.toSimpleGraph.edgeSet.ncard = K.toSimpleGraph.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [hdeg_eq, hhand, ← hcard]
  have hes : e ≤ s := by
    have hsum_le : (∑ v : K, B.degree v.1) ≤ ∑ v : K, (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro v _
      exact hle2 v
    rw [hdegsum, hsum_two] at hsum_le
    omega
  have hse : s ≤ e + 1 := by
    have hconn := SimpleGraph.ConnectedComponent.connected_toSimpleGraph K
    have hcard := card_le_edgeSet_ncard_add_one_of_connected K.toSimpleGraph hconn
    simpa [s, e] using hcard
  have hsum_le : (∑ v : K, (2 - B.degree v.1)) ≤ 2 := by
    rw [hsum_eq]
    omega
  have hsum_ne : (∑ v : K, (2 - B.degree v.1)) ≠ 0 := by
    intro hzero
    have hterm_zero : ∀ v : K, 2 - B.degree v.1 = 0 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (f := fun v : K => 2 - B.degree v.1)
        (fun _ _ => Nat.zero_le _)).mp (by simpa using hzero)
      intro v
      exact hall v (Finset.mem_univ v)
    have hBdegree : ∀ v : K, B.degree v.1 = 2 := by
      intro v
      have hv := hterm_zero v
      have hle := hle2 v
      omega
    have hnoM : ∀ v : K, ∀ w : α, w ∈ M → ¬ G.Adj v.1.1 w := by
      intro v w hwM hadj
      have hsplit := degree_induce_degree_add_inter G M U hU v.1
      have hdegv : G.degree v.1.1 = 2 := hdeg v.1.1 (hnotM v)
      have hBdeg := hBdegree v
      rw [hdegv, hBdeg] at hsplit
      have hpos : 0 < (G.neighborFinset v.1.1 ∩ M).card := by
        apply Finset.card_pos.mpr
        refine ⟨w, ?_⟩
        exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G v.1.1 w).mpr hadj, hwM⟩
      omega
    let S : Set α := {x | ∃ v : K, v.1.1 = x}
    obtain ⟨u0, hu0⟩ := K.nonempty_supp
    let vK : K := ⟨u0, hu0⟩
    have hx0S : vK.1.1 ∈ S := ⟨vK, rfl⟩
    obtain ⟨y, hyM⟩ := hMnonempty
    have hy_notS : y ∉ S := by
      intro hyS
      rcases hyS with ⟨v, hv⟩
      have hvU : v.1.1 ∈ U := v.1.2
      have hvnotM : v.1.1 ∉ M := by simpa [hU] using hvU
      rw [hv] at hvnotM
      exact hvnotM hyM
    have hreach : G.Reachable vK.1.1 y := hGconn.preconnected vK.1.1 y
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    obtain ⟨u, huS, w, hw_notS, hadj⟩ :=
      exists_adj_of_walk_mem_of_not_mem G p hx0S hy_notS
    rcases huS with ⟨v, hv⟩
    have hadj' : G.Adj v.1.1 w := by simpa [hv] using hadj
    by_cases hwM : w ∈ M
    · exact hnoM v w hwM hadj'
    · have hwU : w ∈ U := by
        rw [hU]
        exact hwM
      let wU : U := ⟨w, hwU⟩
      have hBadj : B.Adj v.1 wU := by
        change (G.induce U).Adj v.1 wU
        exact (SimpleGraph.induce_adj).mpr hadj'
      have hwK : wU ∈ K.supp := K.mem_supp_of_adj_mem_supp v.2 hBadj
      let wK : K := ⟨wU, hwK⟩
      have hwS : w ∈ S := ⟨wK, rfl⟩
      exact hw_notS hwS
  change (∑ v : K, (2 - B.degree v.1)) = 2
  have hsum_eq2 : (∑ v : K, (2 - B.degree v.1)) = 2 * (s - e) := by
    rw [hsum_eq]
    omega
  rw [hsum_eq2]
  have hsum_le2 : 2 * (s - e) ≤ 2 := by
    rw [← hsum_eq2]
    exact hsum_le
  have hsum_ne2 : 2 * (s - e) ≠ 0 := by
    rw [← hsum_eq2]
    exact hsum_ne
  have hm : s - e = 1 := by omega
  rw [hm]



lemma component_edgeSet_ncard_eq_card_sub_one
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (M : Finset α) (U : Set α)
    (hU : U = {x | x ∉ M})
    (hMnonempty : M.Nonempty) (hGconn : G.Connected)
    (K : (G.induce U).ConnectedComponent)
    (hdeg : ∀ v : α, v ∉ M → G.degree v = 2) :
    K.toSimpleGraph.edgeSet.ncard = Nat.card K - 1 := by
  classical
  let B := G.induce U
  have hsum2 : (∑ v : K, (2 - B.degree v.1)) = 2 :=
    component_boundary_sum_eq_two G M U hU hMnonempty hGconn K hdeg
  have hsum_eq : (∑ v : K, (2 - B.degree v.1)) =
      2 * Nat.card K - 2 * K.toSimpleGraph.edgeSet.ncard :=
    component_boundary_sum_eq G M U hU K hdeg
  have hnotM : ∀ v : K, v.1.1 ∉ M := by
    intro v
    have hvU : v.1.1 ∈ U := v.1.2
    simpa [hU] using hvU
  have hle2 : ∀ v : K, B.degree v.1 ≤ 2 := by
    intro v
    have hsplit := degree_induce_degree_add_inter G M U hU v.1
    have hdegv : G.degree v.1.1 = 2 := hdeg v.1.1 (hnotM v)
    have hle' : B.degree v.1 ≤ G.degree v.1.1 := by
      rw [hsplit]
      exact Nat.le_add_right _ _
    rwa [hdegv] at hle'
  have hsum_two : (∑ v : K, (2 : ℕ)) = 2 * Nat.card K := by
    rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
    simp [mul_comm]
  have hdegsum : (∑ v : K, B.degree v.1) = 2 * K.toSimpleGraph.edgeSet.ncard := by
    have hdeg_eq : (∑ v : K, B.degree v.1) =
        (∑ v : K, K.toSimpleGraph.degree v) := by
      apply Finset.sum_congr rfl
      intro v _
      exact (degree_component_eq B K v).symm
    have hhand := K.toSimpleGraph.sum_degrees_eq_twice_card_edges
    have hcard : K.toSimpleGraph.edgeSet.ncard = K.toSimpleGraph.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [hdeg_eq, hhand, ← hcard]
  have hes : K.toSimpleGraph.edgeSet.ncard ≤ Nat.card K := by
    have hsum_le : (∑ v : K, B.degree v.1) ≤ ∑ v : K, (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro v _
      exact hle2 v
    rw [hdegsum, hsum_two] at hsum_le
    omega
  rw [hsum_eq] at hsum2
  omega


lemma degree_between_eq_complement_inter
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) (v : α) (hv : v ∈ U) :
    (G.between U Uᶜ).degree v = (G.neighborFinset v ∩ Uᶜ.toFinset).card := by
  classical
  have hneighbor : (G.between U Uᶜ).neighborFinset v =
      G.neighborFinset v ∩ Uᶜ.toFinset := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.between_adj, Finset.mem_inter,
      Set.mem_compl_iff, Set.mem_toFinset]
    constructor
    · intro h
      rcases h with ⟨hadj, hmem⟩
      exact ⟨hadj, by
        rcases hmem with ⟨_, hw⟩ | ⟨hvw, _⟩
        · exact hw
        · exact (hvw hv).elim⟩
    · intro h
      refine ⟨h.1, ?_⟩
      exact Or.inl ⟨hv, h.2⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rw [hneighbor]

lemma sum_between_degree_eq_card_edges
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) :
    (∑ v : U, (G.between U Uᶜ).degree v.1) =
      (G.between U Uᶜ).edgeFinset.card := by
  classical
  let H := G.between U Uᶜ
  have hbip : H.IsBipartiteWith (U.toFinset : Set α) ((Uᶜ).toFinset : Set α) := by
    simpa using (SimpleGraph.between_isBipartiteWith (G := G) (s := U) (t := Uᶜ)
      disjoint_compl_right)
  have hsum := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges
    (G := H) (s := U.toFinset) (t := (Uᶜ).toFinset) hbip
  rw [← hsum]
  rw [Finset.sum_subtype (s := U.toFinset) (p := fun x => x ∈ U) (by simp)
    (fun v => H.degree v)]

lemma sum_neighborFinset_inter_eq_between_edges
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) :
    (∑ v : U, (G.neighborFinset v.1 ∩ Uᶜ.toFinset).card) =
      (G.between U Uᶜ).edgeFinset.card := by
  classical
  calc
    (∑ v : U, (G.neighborFinset v.1 ∩ Uᶜ.toFinset).card)
        = ∑ v : U, (G.between U Uᶜ).degree v.1 := by
          apply Finset.sum_congr rfl
          intro v _
          exact (degree_between_eq_complement_inter G U v.1 v.2).symm
    _ = (G.between U Uᶜ).edgeFinset.card :=
      sum_between_degree_eq_card_edges G U


lemma image_induce_edgeSet_eq_edgesWithin
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) :
    Sym2.map (fun x : U => x.1) '' (G.induce U).edgeSet =
      {e : Sym2 α | e ∈ G.edgeSet ∧ e.out.1 ∈ U ∧ e.out.2 ∈ U} := by
  classical
  ext e
  constructor
  · rintro ⟨e0, he0, rfl⟩
    induction e0 using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x.1 y.1 := (SimpleGraph.induce_adj).mp he0
      refine ⟨(SimpleGraph.mem_edgeSet (G := G) (v := x.1) (w := y.1)).mpr hadj, ?_, ?_⟩
      · have hball : ∀ c ∈ (s(x.1, y.1) : Sym2 α), c ∈ U := by
          rw [Sym2.ball]
          exact ⟨x.2, y.2⟩
        exact hball _ (Sym2.out_fst_mem s(x.1, y.1))
      · have hball : ∀ c ∈ (s(x.1, y.1) : Sym2 α), c ∈ U := by
          rw [Sym2.ball]
          exact ⟨x.2, y.2⟩
        exact hball _ (Sym2.out_snd_mem s(x.1, y.1))
  · rintro ⟨heG, hx, hy⟩
    let xU : U := ⟨e.out.1, hx⟩
    let yU : U := ⟨e.out.2, hy⟩
    refine ⟨s(xU, yU), ?_, ?_⟩
    · have hadj : G.Adj e.out.1 e.out.2 := by
        have he : e = s(e.out.1, e.out.2) := e.out_eq.symm
        rw [he] at heG
        exact (SimpleGraph.mem_edgeSet (G := G) (v := e.out.1) (w := e.out.2)).mp heG
      exact (SimpleGraph.induce_adj).mpr hadj
    · simp [xU, yU, e.out_eq]

lemma edgeSet_between_eq_crossing
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) :
    (G.between U Uᶜ).edgeSet =
      {e : Sym2 α | e ∈ G.edgeSet ∧
        ((e.out.1 ∈ U ∧ e.out.2 ∉ U) ∨ (e.out.1 ∉ U ∧ e.out.2 ∈ U))} := by
  classical
  ext e
  constructor
  · intro he
    have hadj : (G.between U Uᶜ).Adj e.out.1 e.out.2 := by
      have he' : e = s(e.out.1, e.out.2) := e.out_eq.symm
      rw [he'] at he
      exact (SimpleGraph.mem_edgeSet (G := G.between U Uᶜ) (v := e.out.1) (w := e.out.2)).mp he
    have hbetween := (SimpleGraph.between_adj).mp hadj
    have hadjG : G.Adj e.out.1 e.out.2 := hbetween.1
    have heG : e ∈ G.edgeSet := by
      rw [show e = s(e.out.1, e.out.2) from e.out_eq.symm]
      exact (SimpleGraph.mem_edgeSet (G := G) (v := e.out.1) (w := e.out.2)).mpr hadjG
    refine ⟨heG, ?_⟩
    rcases hbetween.2 with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  · rintro ⟨heG, hmem⟩
    have hadjG : G.Adj e.out.1 e.out.2 := by
      have he' : e = s(e.out.1, e.out.2) := e.out_eq.symm
      rw [he'] at heG
      exact (SimpleGraph.mem_edgeSet (G := G) (v := e.out.1) (w := e.out.2)).mp heG
    have hbetween : (G.between U Uᶜ).Adj e.out.1 e.out.2 := by
      rw [SimpleGraph.between_adj]
      refine ⟨hadjG, ?_⟩
      rcases hmem with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    have he' : e = s(e.out.1, e.out.2) := e.out_eq.symm
    rw [he']
    exact (SimpleGraph.mem_edgeSet (G := G.between U Uᶜ) (v := e.out.1) (w := e.out.2)).mpr hbetween



lemma edgeSet_ncard_partition
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) :
    G.edgeSet.ncard =
      (G.induce U).edgeSet.ncard +
      (G.between U Uᶜ).edgeFinset.card +
      (G.induce Uᶜ).edgeSet.ncard := by
  classical
  let EU : Set (Sym2 α) := Sym2.map (fun x : U => x.1) '' (G.induce U).edgeSet
  let EM : Set (Sym2 α) := Sym2.map (fun x : {x // x ∈ Uᶜ} => x.1) '' (G.induce Uᶜ).edgeSet
  let EC : Set (Sym2 α) := (G.between U Uᶜ).edgeSet
  have hEU : EU = {e : Sym2 α | e ∈ G.edgeSet ∧ e.out.1 ∈ U ∧ e.out.2 ∈ U} :=
    image_induce_edgeSet_eq_edgesWithin G U
  have hEM : EM = {e : Sym2 α | e ∈ G.edgeSet ∧ e.out.1 ∈ Uᶜ ∧ e.out.2 ∈ Uᶜ} :=
    image_induce_edgeSet_eq_edgesWithin G Uᶜ
  have hEC : EC = {e : Sym2 α | e ∈ G.edgeSet ∧
      ((e.out.1 ∈ U ∧ e.out.2 ∉ U) ∨ (e.out.1 ∉ U ∧ e.out.2 ∈ U))} :=
    edgeSet_between_eq_crossing G U
  let A : Set (Sym2 α) := {e | e ∈ G.edgeSet ∧ e.out.1 ∈ U ∧ e.out.2 ∈ U}
  let B : Set (Sym2 α) := {e | e ∈ G.edgeSet ∧
      ((e.out.1 ∈ U ∧ e.out.2 ∉ U) ∨ (e.out.1 ∉ U ∧ e.out.2 ∈ U))}
  let C : Set (Sym2 α) := {e | e ∈ G.edgeSet ∧ e.out.1 ∈ Uᶜ ∧ e.out.2 ∈ Uᶜ}
  have hEU' : EU = A := hEU
  have hEM' : EM = C := hEM
  have hEC' : EC = B := hEC
  have hpartition : G.edgeSet = A ∪ (B ∪ C) := by
    ext e
    constructor
    · intro he
      by_cases h1 : e.out.1 ∈ U <;> by_cases h2 : e.out.2 ∈ U
      · exact Or.inl ⟨he, h1, h2⟩
      · exact Or.inr (Or.inl ⟨he, Or.inl ⟨h1, h2⟩⟩)
      · exact Or.inr (Or.inl ⟨he, Or.inr ⟨h1, h2⟩⟩)
      · exact Or.inr (Or.inr ⟨he, h1, h2⟩)
    · intro h
      rcases h with ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩
      · exact he
      · exact he
      · exact he
  have hdisjA : Disjoint A (B ∪ C) := by
    rw [Set.disjoint_left]
    intro e heA heBC
    rcases heA with ⟨_, h1, h2⟩
    rcases heBC with hB | hC
    · rcases hB with ⟨_, hBmem⟩
      rcases hBmem with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact h2' h2
      · exact h1' h1
    · rcases hC with ⟨_, h1', h2'⟩
      exact h1' h1
  have hdisjBC : Disjoint B C := by
    rw [Set.disjoint_left]
    intro e heB heC
    rcases heB with ⟨_, hBmem⟩
    rcases heC with ⟨_, h1', h2'⟩
    rcases hBmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1' h1
    · exact h2' h2
  have hcard : G.edgeSet.ncard = A.ncard + (B.ncard + C.ncard) := by
    rw [hpartition, Set.ncard_union_eq hdisjA, Set.ncard_union_eq hdisjBC]
  have hA_ncard : A.ncard = (G.induce U).edgeSet.ncard := by
    rw [← hEU']
    dsimp [EU]
    rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  have hC_ncard : C.ncard = (G.induce Uᶜ).edgeSet.ncard := by
    rw [← hEM']
    dsimp [EM]
    rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  have hB_ncard : B.ncard = (G.between U Uᶜ).edgeFinset.card := by
    rw [← hEC']
    dsimp [EC]
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hcard, hA_ncard, hC_ncard, hB_ncard]
  omega

lemma sum_over_induce_components
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) (f : U → ℕ) :
    (∑ v : U, f v) =
      ∑ K : (G.induce U).ConnectedComponent, ∑ v : K, f v.1 := by
  classical
  let B := G.induce U
  calc
    (∑ v : U, f v) = ∑ x : Σ K : B.ConnectedComponent, K, f x.2.1 := by
      exact Fintype.sum_equiv B.verticesEquivSigmaConnectedComponent f
        (fun x : Σ K : B.ConnectedComponent, K => f x.2.1) (by intro v; rfl)
    _ = ∑ K : B.ConnectedComponent, ∑ v : K, f v.1 := by
      rw [Fintype.sum_sigma]

lemma crossing_count_eq_two_sub_degree
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (M : Finset α) (U : Set α) (hU : U = {x | x ∉ M})
    (hdeg : ∀ v : α, v ∉ M → G.degree v = 2)
    (K : (G.induce U).ConnectedComponent) (v : K) :
    (G.neighborFinset v.1.1 ∩ Uᶜ.toFinset).card =
      2 - (G.induce U).degree v.1 := by
  classical
  have hnotM : v.1.1 ∉ M := by
    have hvU : v.1.1 ∈ U := v.1.2
    simpa [hU] using hvU
  have hdegv : G.degree v.1.1 = 2 := hdeg v.1.1 hnotM
  have hsplit := degree_induce_degree_add_inter G M U hU v.1
  have hle : (G.induce U).degree v.1 ≤ 2 := by
    have hle' : (G.induce U).degree v.1 ≤ G.degree v.1.1 := by
      rw [hsplit]
      exact Nat.le_add_right _ _
    rwa [hdegv] at hle'
  have hUc : Uᶜ.toFinset = M := by
    ext x
    simp [hU]
  rw [hUc]
  rw [hdegv] at hsplit
  omega



lemma crossing_edges_eq_two_mul_components
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (M : Finset α) (U : Set α) (hU : U = {x | x ∉ M})
    (hMnonempty : M.Nonempty) (hGconn : G.Connected)
    (hdeg : ∀ v : α, v ∉ M → G.degree v = 2) :
    (G.between U Uᶜ).edgeFinset.card =
      2 * Fintype.card (G.induce U).ConnectedComponent := by
  classical
  let B := G.induce U
  have h := sum_neighborFinset_inter_eq_between_edges G U
  rw [← h]
  rw [sum_over_induce_components G U
    (fun v : U => (G.neighborFinset v.1 ∩ Uᶜ.toFinset).card)]
  have hsumK : ∀ K : B.ConnectedComponent,
      (∑ v : K, (G.neighborFinset v.1.1 ∩ Uᶜ.toFinset).card) = 2 := by
    intro K
    have h1 : (∑ v : K, (G.neighborFinset v.1.1 ∩ Uᶜ.toFinset).card) =
        ∑ v : K, (2 - B.degree v.1) := by
      apply Finset.sum_congr rfl
      intro v _
      exact crossing_count_eq_two_sub_degree G M U hU hdeg K v
    rw [h1]
    exact component_boundary_sum_eq_two G M U hU hMnonempty hGconn K hdeg
  simp_rw [hsumK]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [mul_comm]



lemma edgeSet_ncard_induce_eq_card_sub_components
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (M : Finset α) (U : Set α) (hU : U = {x | x ∉ M})
    (hMnonempty : M.Nonempty) (hGconn : G.Connected)
    (hdeg : ∀ v : α, v ∉ M → G.degree v = 2) :
    (G.induce U).edgeSet.ncard =
      Nat.card U - Fintype.card (G.induce U).ConnectedComponent := by
  classical
  let B := G.induce U
  have hsum := SimpleGraph.sum_connectedComponent_ncard_edgeSet (G := B)
  have hcomp : ∀ K : B.ConnectedComponent,
      K.toSimpleGraph.edgeSet.ncard = Nat.card K - 1 := by
    intro K
    exact component_edgeSet_ncard_eq_card_sub_one G M U hU hMnonempty hGconn K hdeg
  have hKpos : ∀ K : B.ConnectedComponent, 1 ≤ Nat.card K := by
    intro K
    haveI : Nonempty K := by
      obtain ⟨x, hx⟩ := K.nonempty_supp
      exact ⟨⟨x, hx⟩⟩
    exact Nat.card_pos
  have hsumsub : (∑ K : B.ConnectedComponent, (Nat.card K - 1)) =
      (∑ K : B.ConnectedComponent, Nat.card K) -
        (∑ K : B.ConnectedComponent, (1 : ℕ)) := by
    rw [Finset.sum_tsub_distrib]
    intro K _
    exact hKpos K
  have hsumK : (∑ K : B.ConnectedComponent, Nat.card K) = Nat.card U := by
    have h := SimpleGraph.sum_connectedComponent_ncard_supp (G := B)
    simpa [SimpleGraph.ConnectedComponent.ncard_supp] using h
  have hsum1 : (∑ K : B.ConnectedComponent, (1 : ℕ)) =
      Fintype.card B.ConnectedComponent := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  calc
    B.edgeSet.ncard = ∑ K : B.ConnectedComponent, K.toSimpleGraph.edgeSet.ncard := hsum.symm
    _ = ∑ K : B.ConnectedComponent, (Nat.card K - 1) := by
      apply Finset.sum_congr rfl
      intro K _
      exact hcomp K
    _ = (∑ K : B.ConnectedComponent, Nat.card K) -
        (∑ K : B.ConnectedComponent, (1 : ℕ)) := hsumsub
    _ = Nat.card U - Fintype.card B.ConnectedComponent := by rw [hsumK, hsum1]

lemma card_eq_unmarked_add_marks
    {α : Type*} [Fintype α] [DecidableEq α] (M : Finset α) :
    Nat.card α = Nat.card {x : α // x ∉ M} + M.card := by
  classical
  have hcompl : Fintype.card {x : α // ¬ x ∈ M} =
      Fintype.card α - Fintype.card {x : α // x ∈ M} :=
    Fintype.card_subtype_compl (p := fun x : α => x ∈ M)
  have hMcard : Fintype.card {x : α // x ∈ M} = M.card := by
    exact Fintype.card_of_subtype M (fun x => Iff.rfl)
  have hle : M.card ≤ Fintype.card α := by
    rw [← hMcard]
    exact Fintype.card_subtype_le (fun x : α => x ∈ M)
  rw [hMcard] at hcompl
  have hcompl' : Fintype.card {x : α // x ∉ M} = Fintype.card α - M.card := hcompl
  have hnatα : Nat.card α = Fintype.card α := Nat.card_eq_fintype_card
  have hnatU : Nat.card {x : α // x ∉ M} = Fintype.card {x : α // x ∉ M} :=
    Nat.card_eq_fintype_card
  omega



lemma components_card_le_card {α : Type*} [Fintype α] [DecidableEq α]
    (B : SimpleGraph α) :
    Fintype.card B.ConnectedComponent ≤ Nat.card α := by
  classical
  let rep : B.ConnectedComponent → α := fun K => Classical.choose K.nonempty_supp
  have hrep_mem : ∀ K, rep K ∈ K.supp := fun K => Classical.choose_spec K.nonempty_supp
  have hinj : Function.Injective rep := by
    intro K L h
    have hK := hrep_mem K
    have hL := hrep_mem L
    rw [h] at hK
    exact SimpleGraph.ConnectedComponent.eq_of_common_vertex hK hL
  have h := Fintype.card_le_of_injective rep hinj
  simpa [Nat.card_eq_fintype_card] using h

lemma edgeSet_ncard_eq_components_add_unmarked_add_markEdges
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (M : Finset α) (U : Set α) (hU : U = {x | x ∉ M})
    (hMnonempty : M.Nonempty) (hGconn : G.Connected)
    (hdeg : ∀ v : α, v ∉ M → G.degree v = 2) :
    G.edgeSet.ncard =
      Fintype.card (G.induce U).ConnectedComponent + Nat.card U +
      (G.induce Uᶜ).edgeSet.ncard := by
  classical
  have hpart := edgeSet_ncard_partition G U
  have hEU := edgeSet_ncard_induce_eq_card_sub_components G M U hU hMnonempty hGconn hdeg
  have hcross := crossing_edges_eq_two_mul_components G M U hU hMnonempty hGconn hdeg
  have hc_le_u : Fintype.card (G.induce U).ConnectedComponent ≤ Nat.card U :=
    components_card_le_card (G.induce U)
  omega

lemma chainCount_eq_marks_add_cycleRank_sub_one
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (M : Finset α) (U : Set α) (hU : U = {x | x ∉ M})
    (hMnonempty : M.Nonempty) (hGconn : G.Connected)
    (hdeg : ∀ v : α, v ∉ M → G.degree v = 2)
    (hr : 1 ≤ G.edgeSet.ncard + 1 - Nat.card α) :
    Fintype.card (G.induce U).ConnectedComponent +
      (G.induce Uᶜ).edgeSet.ncard =
    M.card + (G.edgeSet.ncard + 1 - Nat.card α) - 1 := by
  classical
  have he := edgeSet_ncard_eq_components_add_unmarked_add_markEdges G M U hU hMnonempty hGconn hdeg
  have hcard := card_eq_unmarked_add_marks M
  -- hcard : Nat.card α = Nat.card {x // x∉M} + M.card
  have hu : Nat.card U = Nat.card {x : α // x ∉ M} := by
    rw [hU]
    rfl
  omega

abbrev ChainIndex {α : Type*} (G : SimpleGraph α) (U : Set α) : Type _ :=
  (G.induce U).ConnectedComponent ⊕ (G.induce Uᶜ).edgeSet

lemma natCard_chainIndex {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) :
    Nat.card (ChainIndex G U) =
      Fintype.card (G.induce U).ConnectedComponent +
        (G.induce Uᶜ).edgeSet.ncard := by
  classical
  rw [ChainIndex, Nat.card_sum]
  have hconn : Nat.card ((G.induce U).ConnectedComponent) =
      Fintype.card ((G.induce U).ConnectedComponent) := Nat.card_eq_fintype_card
  have hedge : Nat.card ((G.induce Uᶜ).edgeSet) =
      ((G.induce Uᶜ).edgeSet).ncard := Nat.card_coe_set_eq _
  rw [hconn, hedge]

lemma natCard_chainIndex_eq_marks_add_cycleRank_sub_one
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (M : Finset α) (U : Set α) (hU : U = {x | x ∉ M})
    (hMnonempty : M.Nonempty) (hGconn : G.Connected)
    (hdeg : ∀ v : α, v ∉ M → G.degree v = 2)
    (hr : 1 ≤ G.edgeSet.ncard + 1 - Nat.card α) :
    Nat.card (ChainIndex G U) =
      M.card + (G.edgeSet.ncard + 1 - Nat.card α) - 1 := by
  classical
  have hcard := natCard_chainIndex G U
  have hcount := chainCount_eq_marks_add_cycleRank_sub_one G M U hU hMnonempty hGconn hdeg hr
  omega

noncomputable def componentVertices {α : Type*} (G : SimpleGraph α) (U : Set α)
    (K : (G.induce U).ConnectedComponent) : Set α :=
  {x : α | ∃ v : K, v.1.1 = x}

lemma componentVertices_subset {α : Type*} (G : SimpleGraph α) (U : Set α)
    (K : (G.induce U).ConnectedComponent) :
    componentVertices G U K ⊆ U := by
  rintro x ⟨v, rfl⟩
  exact v.1.2

lemma componentVertices_disjoint {α : Type*} (G : SimpleGraph α) (U : Set α)
    {K K' : (G.induce U).ConnectedComponent} (hne : K ≠ K') :
    Disjoint (componentVertices G U K) (componentVertices G U K') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rcases hx with ⟨v, hv⟩
  rcases hx' with ⟨w, hw⟩
  have hvw : v.1 = w.1 := by
    apply Subtype.ext
    exact hv.trans hw.symm
  have hmem : v.1 ∈ K'.supp := by
    simpa [hvw] using w.2
  exact hne (SimpleGraph.ConnectedComponent.eq_of_common_vertex v.2 hmem)

lemma exists_componentVertices_mem {α : Type*} (G : SimpleGraph α) (U : Set α)
    {x : α} (hx : x ∈ U) :
    ∃ K : (G.induce U).ConnectedComponent, x ∈ componentVertices G U K := by
  classical
  let xU : U := ⟨x, hx⟩
  let K := (G.induce U).connectedComponentMk xU
  refine ⟨K, ?_⟩
  refine ⟨⟨xU, ?_⟩, rfl⟩
  exact (K.mem_supp_iff xU).mpr rfl

noncomputable def chainEdges {α : Type*} (G : SimpleGraph α) (U : Set α) :
    ChainIndex G U → Set (Sym2 α)
  | Sum.inl K => {e : Sym2 α | e ∈ G.edgeSet ∧
      (e.out.1 ∈ componentVertices G U K ∨ e.out.2 ∈ componentVertices G U K)}
  | Sum.inr e => {Sym2.map (fun x : {x // x ∈ Uᶜ} => x.1) e}

lemma chainEdges_subset {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) (i : ChainIndex G U) :
    chainEdges G U i ⊆ G.edgeSet := by
  classical
  cases i with
  | inl K =>
    intro e he
    exact he.1
  | inr e =>
    intro e' he'
    have he'' : e' = Sym2.map (fun x : {x // x ∈ Uᶜ} => x.1) e.1 := by
      simpa [chainEdges] using he'
    subst e'
    have himg := image_induce_edgeSet_eq_edgesWithin G Uᶜ
    have hmem : Sym2.map (fun x : {x // x ∈ Uᶜ} => x.1) e.1 ∈
        Sym2.map (fun x : {x // x ∈ Uᶜ} => x.1) '' (G.induce Uᶜ).edgeSet :=
      ⟨e.1, e.2, rfl⟩
    rw [himg] at hmem
    exact hmem.1

lemma chainEdges_cover {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) {e : Sym2 α} (he : e ∈ G.edgeSet) :
    ∃ i : ChainIndex G U, e ∈ chainEdges G U i := by
  classical
  let x := e.out.1
  let y := e.out.2
  have heq : e = s(x, y) := e.out_eq.symm
  have hadj : G.Adj x y := by
    rw [heq] at he
    exact (SimpleGraph.mem_edgeSet (G := G) (v := x) (w := y)).mp he
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
  · -- both endpoints in U
    let xU : U := ⟨x, hx⟩
    let yU : U := ⟨y, hy⟩
    have hadjU : (G.induce U).Adj xU yU := (SimpleGraph.induce_adj).mpr hadj
    let K := (G.induce U).connectedComponentMk xU
    have hxK : xU ∈ K.supp := by simp [K]
    have hyK : yU ∈ K.supp := K.mem_supp_of_adj_mem_supp hxK hadjU
    have hxcomp : x ∈ componentVertices G U K := ⟨⟨xU, hxK⟩, rfl⟩
    refine ⟨Sum.inl K, he, ?_⟩
    exact Or.inl (by simpa [x] using hxcomp)
  · -- x ∈ U, y ∉ U
    obtain ⟨K, hxK⟩ := exists_componentVertices_mem G U hx
    refine ⟨Sum.inl K, he, ?_⟩
    exact Or.inl (by simpa [x] using hxK)
  · -- x ∉ U, y ∈ U
    obtain ⟨K, hyK⟩ := exists_componentVertices_mem G U hy
    refine ⟨Sum.inl K, he, ?_⟩
    exact Or.inr (by simpa [y] using hyK)
  · -- both endpoints outside U
    let xM : {x : α // x ∈ Uᶜ} := ⟨x, hx⟩
    let yM : {x : α // x ∈ Uᶜ} := ⟨y, hy⟩
    have hadjM : (G.induce Uᶜ).Adj xM yM := (SimpleGraph.induce_adj).mpr hadj
    let eM : (G.induce Uᶜ).edgeSet :=
      ⟨s(xM, yM), (SimpleGraph.mem_edgeSet (G := G.induce Uᶜ) (v := xM) (w := yM)).mpr hadjM⟩
    refine ⟨Sum.inr eM, ?_⟩
    simp only [chainEdges, Set.mem_singleton_iff]
    have hmap : Sym2.map (fun x : {x : α // x ∈ Uᶜ} => x.1) eM.1 = e := by
      change Sym2.map (fun x : {x : α // x ∈ Uᶜ} => x.1) (s(xM, yM)) = e
      rw [Sym2.map_mk]
      rw [show xM.1 = x from rfl, show yM.1 = y from rfl]
      exact heq.symm
    exact hmap.symm



lemma connectedComponentMk_eq_of_mem_componentVertices
    {α : Type*} (G : SimpleGraph α) (U : Set α)
    {K : (G.induce U).ConnectedComponent} {x : α}
    (hxK : x ∈ componentVertices G U K) :
    (G.induce U).connectedComponentMk
      ⟨x, componentVertices_subset G U K hxK⟩ = K := by
  have hxKmem : x ∈ componentVertices G U K := hxK
  rcases hxK with ⟨v, hv⟩
  have hval : (⟨x, componentVertices_subset G U K hxKmem⟩ : U) = v.1 := by
    apply Subtype.ext
    exact hv.symm
  rw [hval]
  exact (K.mem_supp_iff v.1).mp v.2

lemma chainEdges_inr_endpoints_not_mem
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α)
    {eM : (G.induce Uᶜ).edgeSet} {e : Sym2 α}
    (he : e ∈ chainEdges G U (Sum.inr eM)) :
    e.out.1 ∉ U ∧ e.out.2 ∉ U := by
  classical
  have he' : e = Sym2.map (fun x : {x // x ∈ Uᶜ} => x.1) eM.1 := by
    simpa [chainEdges] using he
  have himg := image_induce_edgeSet_eq_edgesWithin G Uᶜ
  have hmem : e ∈ Sym2.map (fun x : {x // x ∈ Uᶜ} => x.1) '' (G.induce Uᶜ).edgeSet := by
    rw [he']
    exact ⟨eM.1, eM.2, rfl⟩
  rw [himg] at hmem
  exact ⟨hmem.2.1, hmem.2.2⟩

lemma chainEdges_inl_inl_disjoint
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α)
    {K K' : (G.induce U).ConnectedComponent} (hneK : K ≠ K') :
    Disjoint (chainEdges G U (Sum.inl K)) (chainEdges G U (Sum.inl K')) := by
  classical
  rw [Set.disjoint_left]
  intro e heK heK'
  rcases heK with ⟨heG, hmemK⟩
  rcases heK' with ⟨_, hmemK'⟩
  let x := e.out.1
  let y := e.out.2
  have hdisjK : Disjoint (componentVertices G U K) (componentVertices G U K') :=
    componentVertices_disjoint G U hneK
  have hxU : x ∈ U := by
    by_cases hxK : x ∈ componentVertices G U K
    · exact componentVertices_subset G U K hxK
    · have hyK : y ∈ componentVertices G U K := by
        rcases hmemK with h | h
        · exact (hxK h).elim
        · exact h
      have hyK'not : y ∉ componentVertices G U K' := by
        intro hyK'
        exact (Set.disjoint_left.mp hdisjK) hyK hyK'
      rcases hmemK' with hxK' | hyK'
      · exact componentVertices_subset G U K' hxK'
      · exact (hyK'not hyK').elim
  have hyU : y ∈ U := by
    by_cases hyK : y ∈ componentVertices G U K
    · exact componentVertices_subset G U K hyK
    · have hxK : x ∈ componentVertices G U K := by
        rcases hmemK with h | h
        · exact h
        · exact (hyK h).elim
      have hxK'not : x ∉ componentVertices G U K' := by
        intro hxK'
        exact (Set.disjoint_left.mp hdisjK) hxK hxK'
      rcases hmemK' with hxK' | hyK'
      · exact (hxK'not hxK').elim
      · exact componentVertices_subset G U K' hyK'
  have heq : e = s(x, y) := e.out_eq.symm
  have hadj : G.Adj x y := by
    rw [heq] at heG
    exact (SimpleGraph.mem_edgeSet (G := G) (v := x) (w := y)).mp heG
  let xU : U := ⟨x, hxU⟩
  let yU : U := ⟨y, hyU⟩
  have hadjU : (G.induce U).Adj xU yU := (SimpleGraph.induce_adj).mpr hadj
  have hcomp_eq : (G.induce U).connectedComponentMk xU =
      (G.induce U).connectedComponentMk yU :=
    SimpleGraph.ConnectedComponent.sound hadjU.reachable
  by_cases hxK : x ∈ componentVertices G U K
  · have hKx : (G.induce U).connectedComponentMk xU = K :=
      connectedComponentMk_eq_of_mem_componentVertices G U hxK
    have hyK' : y ∈ componentVertices G U K' := by
      have hxK'not : x ∉ componentVertices G U K' := by
        intro hxK'
        exact (Set.disjoint_left.mp hdisjK) hxK hxK'
      rcases hmemK' with hxK' | hyK'
      · exact (hxK'not hxK').elim
      · exact hyK'
    have hKy : (G.induce U).connectedComponentMk yU = K' :=
      connectedComponentMk_eq_of_mem_componentVertices G U hyK'
    exact hneK (hKx.symm.trans (hcomp_eq.trans hKy))
  · have hyK : y ∈ componentVertices G U K := hmemK.resolve_left hxK
    have hKy : (G.induce U).connectedComponentMk yU = K :=
      connectedComponentMk_eq_of_mem_componentVertices G U hyK
    have hxK' : x ∈ componentVertices G U K' := by
      have hyK'not : y ∉ componentVertices G U K' := by
        intro hyK'
        exact (Set.disjoint_left.mp hdisjK) hyK hyK'
      rcases hmemK' with hxK' | hyK'
      · exact hxK'
      · exact (hyK'not hyK').elim
    have hKx : (G.induce U).connectedComponentMk xU = K' :=
      connectedComponentMk_eq_of_mem_componentVertices G U hxK'
    exact hneK (hKy.symm.trans (hcomp_eq.symm.trans hKx))

lemma chainEdges_inl_inr_disjoint
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α)
    (K : (G.induce U).ConnectedComponent) (eM : (G.induce Uᶜ).edgeSet) :
    Disjoint (chainEdges G U (Sum.inl K)) (chainEdges G U (Sum.inr eM)) := by
  classical
  rw [Set.disjoint_left]
  intro e heK heM
  rcases heK with ⟨_, hmemK⟩
  have hnotU := chainEdges_inr_endpoints_not_mem G U heM
  rcases hmemK with hxK | hyK
  · exact hnotU.1 (componentVertices_subset G U K hxK)
  · exact hnotU.2 (componentVertices_subset G U K hyK)

lemma chainEdges_inr_inr_disjoint
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α)
    {eM eM' : (G.induce Uᶜ).edgeSet} (hne : eM ≠ eM') :
    Disjoint (chainEdges G U (Sum.inr eM)) (chainEdges G U (Sum.inr eM')) := by
  classical
  rw [Set.disjoint_left]
  intro e he1 he2
  have h1 : e = Sym2.map (fun x : {x // x ∈ Uᶜ} => x.1) eM.1 := by
    simpa [chainEdges] using he1
  have h2 : e = Sym2.map (fun x : {x // x ∈ Uᶜ} => x.1) eM'.1 := by
    simpa [chainEdges] using he2
  have hval : eM.1 = eM'.1 := by
    apply Sym2.map.injective Subtype.val_injective
    exact h1.symm.trans h2
  have hmk : eM = eM' := Subtype.ext hval
  exact hne hmk

lemma chainEdges_disjoint
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) :
    Pairwise (fun i j : ChainIndex G U =>
      Disjoint (chainEdges G U i) (chainEdges G U j)) := by
  intro i j hne
  cases i with
  | inl K =>
    cases j with
    | inl K' =>
      have hneK : K ≠ K' := by
        intro h
        exact hne (by rw [h])
      exact chainEdges_inl_inl_disjoint G U hneK
    | inr eM =>
      exact chainEdges_inl_inr_disjoint G U K eM
  | inr eM =>
    cases j with
    | inl K =>
      exact (chainEdges_inl_inr_disjoint G U K eM).symm
    | inr eM' =>
      have hneM : eM ≠ eM' := by
        intro h
        exact hne (by rw [h])
      exact chainEdges_inr_inr_disjoint G U hneM

lemma mem_chainEdges_existsUnique
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) {e : Sym2 α} (he : e ∈ G.edgeSet) :
    ∃! i : ChainIndex G U, e ∈ chainEdges G U i := by
  classical
  obtain ⟨i, hi⟩ := chainEdges_cover G U he
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hij
  exact (Set.disjoint_left.mp (chainEdges_disjoint G U (Ne.symm hij))) hi hj

lemma degree_eq_degree_induce_add_between
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Set α) (v : S) :
    G.degree v.1 = (G.induce S).degree v + (G.between S Sᶜ).degree v.1 := by
  classical
  let M : Finset α := (Sᶜ).toFinset
  have hSU : S = {x | x ∉ M} := by
    ext x
    simp [M]
  have h := degree_induce_degree_add_inter G M S hSU v
  have hM : (G.neighborFinset v.1 ∩ M).card = (G.between S Sᶜ).degree v.1 := by
    have hb := degree_between_eq_complement_inter G S v.1 v.2
    simpa [M] using hb.symm
  rw [h, hM]

lemma sum_degrees_eq_twice_induce_add_between
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Set α) :
    (∑ v : S, G.degree v.1) =
      2 * (G.induce S).edgeSet.ncard + (G.between S Sᶜ).edgeFinset.card := by
  classical
  have hsplit : (∑ v : S, G.degree v.1) =
      (∑ v : S, (G.induce S).degree v) +
        (∑ v : S, (G.between S Sᶜ).degree v.1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    exact degree_eq_degree_induce_add_between G S v
  have h1 : (∑ v : S, (G.induce S).degree v) =
      2 * (G.induce S).edgeSet.ncard := by
    have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (G := G.induce S)
    have hcard : (G.induce S).edgeSet.ncard = (G.induce S).edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [hhand, ← hcard]
  have h2 : (∑ v : S, (G.between S Sᶜ).degree v.1) =
      (G.between S Sᶜ).edgeFinset.card :=
    sum_between_degree_eq_card_edges G S
  rw [hsplit, h1, h2]



lemma induce_componentVertices_edgeSet_ncard
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α)
    (K : (G.induce U).ConnectedComponent) :
    (G.induce (componentVertices G U K)).edgeSet.ncard =
      K.toSimpleGraph.edgeSet.ncard := by
  classical
  let S := componentVertices G U K
  let f : K → S := fun v => ⟨v.1.1, ⟨v, rfl⟩⟩
  have hf_inj : Function.Injective f := by
    intro v w h
    have hval : v.1.1 = w.1.1 := by
      have h' := congrArg (fun x : S => x.1) h
      simpa [f] using h'
    apply Subtype.ext
    apply Subtype.ext
    exact hval
  have hf_surj : Function.Surjective f := by
    intro x
    rcases x with ⟨x, hx⟩
    rcases hx with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    apply Subtype.ext
    exact hv
  let e : K ≃ S := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hadj : ∀ v w : K,
      (G.induce S).Adj (e v) (e w) ↔ K.toSimpleGraph.Adj v w := by
    intro v w
    have h1 : (G.induce S).Adj (e v) (e w) ↔ G.Adj v.1.1 w.1.1 := by
      have h := SimpleGraph.induce_adj (G := G) (s := S) (u := e v) (v := e w)
      have hev : (e v).1 = v.1.1 := rfl
      have hew : (e w).1 = w.1.1 := rfl
      rw [hev, hew] at h
      exact h
    have h2 : K.toSimpleGraph.Adj v w ↔ G.Adj v.1.1 w.1.1 :=
      SimpleGraph.ConnectedComponent.toSimpleGraph_adj K v.2 w.2
    exact h1.trans h2.symm
  let iso : K.toSimpleGraph ≃g G.induce S :=
    ⟨e, by
      intro v w
      exact hadj v w⟩
  have hcardIso := SimpleGraph.Iso.card_edgeFinset_eq iso
  have hKcard : K.toSimpleGraph.edgeSet.ncard = K.toSimpleGraph.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hScard : (G.induce S).edgeSet.ncard = (G.induce S).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hScard, ← hcardIso, hKcard]



lemma natCard_componentVertices
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α)
    (K : (G.induce U).ConnectedComponent) :
    Nat.card (componentVertices G U K) = Nat.card K := by
  classical
  let S := componentVertices G U K
  let f : K → S := fun v => ⟨v.1.1, ⟨v, rfl⟩⟩
  have hf_inj : Function.Injective f := by
    intro v w h
    have hval : v.1.1 = w.1.1 := by
      have h' := congrArg (fun x : S => x.1) h
      simpa [f] using h'
    apply Subtype.ext
    apply Subtype.ext
    exact hval
  have hf_surj : Function.Surjective f := by
    intro x
    rcases x with ⟨x, hx⟩
    rcases hx with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    apply Subtype.ext
    exact hv
  have e : K ≃ S := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  exact (Nat.card_congr e).symm

lemma one_le_natCard_componentVertices
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α)
    (K : (G.induce U).ConnectedComponent) :
    1 ≤ Nat.card (componentVertices G U K) := by
  classical
  rw [natCard_componentVertices]
  haveI : Nonempty K := by
    obtain ⟨x, hx⟩ := K.nonempty_supp
    exact ⟨⟨x, hx⟩⟩
  exact Nat.card_pos

lemma component_between_edgeFinset_card_eq_two
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (M : Finset α) (U : Set α) (hU : U = {x | x ∉ M})
    (hMnonempty : M.Nonempty) (hGconn : G.Connected)
    (hdeg : ∀ v : α, v ∉ M → G.degree v = 2)
    (K : (G.induce U).ConnectedComponent) :
    (G.between (componentVertices G U K) (componentVertices G U K)ᶜ).edgeFinset.card = 2 := by
  classical
  let S := componentVertices G U K
  change (G.between S Sᶜ).edgeFinset.card = 2
  have hdegS : ∀ v : S, G.degree v.1 = 2 := by
    intro v
    rcases v.2 with ⟨k, hk⟩
    have hvU : v.1 ∈ U := by
      rw [← hk]
      exact k.1.2
    have hvnotM : v.1 ∉ M := by simpa [hU] using hvU
    exact hdeg v.1 hvnotM
  have hsum_left : (∑ v : S, G.degree v.1) = 2 * Nat.card S := by
    simp_rw [hdegS]
    rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
    simp [mul_comm]
  have hE : (G.induce S).edgeSet.ncard = Nat.card S - 1 := by
    rw [show (G.induce S).edgeSet.ncard = (G.induce (componentVertices G U K)).edgeSet.ncard by rfl]
    rw [induce_componentVertices_edgeSet_ncard]
    rw [component_edgeSet_ncard_eq_card_sub_one G M U hU hMnonempty hGconn K hdeg]
    rw [natCard_componentVertices]
  have hSpos : 1 ≤ Nat.card S := by
    exact one_le_natCard_componentVertices G U K
  have hsum := sum_degrees_eq_twice_induce_add_between G S
  rw [hsum_left, hE] at hsum
  have hS_eq : Nat.card S = (Nat.card S - 1) + 1 := by omega
  rw [hS_eq] at hsum
  omega

lemma exists_edge_mem_of_walk_mem_of_not_mem {α : Type*} (G : SimpleGraph α) {u v : α}
    (p : G.Walk u v) {K : Set α} (hu : u ∈ K) (hv : v ∉ K) :
    ∃ x ∈ K, ∃ y ∉ K, G.Adj x y ∧ s(x, y) ∈ p.edges := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons u' w _ h q ih =>
      by_cases hw : w ∈ K
      · rcases ih hw hv with ⟨x, hx, y, hy, hadj, hmem⟩
        refine ⟨x, hx, y, hy, hadj, ?_⟩
        rw [SimpleGraph.Walk.edges_cons]
        exact List.mem_cons_of_mem _ hmem
      · refine ⟨u', hu, w, hw, h, ?_⟩
        rw [SimpleGraph.Walk.edges_cons]
        exact List.mem_cons_self

lemma exists_cut_edge_of_component
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Set α)
    (hGconn : G.Connected) (hS : S.Nonempty)
    (C : (G.induce Sᶜ).ConnectedComponent) :
    ∃ x ∈ componentVertices G Sᶜ C, ∃ y ∈ S, G.Adj x y := by
  classical
  let B := G.induce Sᶜ
  let Cset := componentVertices G Sᶜ C
  obtain ⟨c0, hc0⟩ := C.nonempty_supp
  have hx0 : c0.1 ∈ Cset := ⟨⟨c0, hc0⟩, rfl⟩
  obtain ⟨y0, hy0⟩ := hS
  have hy0_notC : y0 ∉ Cset := by
    intro hy
    have hySc : y0 ∈ Sᶜ := componentVertices_subset G Sᶜ C hy
    exact hySc hy0
  have hreach : G.Reachable c0.1 y0 := hGconn.preconnected c0.1 y0
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  obtain ⟨x, hx, y, hy_notC, hadj⟩ :=
    exists_adj_of_walk_mem_of_not_mem G p hx0 hy0_notC
  have hyS : y ∈ S := by
    by_contra hyS
    have hySc : y ∈ Sᶜ := hyS
    have hxSc : x ∈ Sᶜ := componentVertices_subset G Sᶜ C hx
    have hadjB : B.Adj ⟨x, hxSc⟩ ⟨y, hySc⟩ := (SimpleGraph.induce_adj).mpr hadj
    have hx_supp : (⟨x, hxSc⟩ : {x : α // x ∈ Sᶜ}) ∈ C.supp := by
      rcases hx with ⟨w, hw⟩
      have hw_eq : w.1 = ⟨x, hxSc⟩ := by
        apply Subtype.ext
        exact hw
      have hmem : w.1 ∈ C.supp := w.2
      rw [hw_eq] at hmem
      exact hmem
    have hy_supp : (⟨y, hySc⟩ : {x : α // x ∈ Sᶜ}) ∈ C.supp :=
      C.mem_supp_of_adj_mem_supp hx_supp hadjB
    have hyC : y ∈ Cset := ⟨⟨⟨y, hySc⟩, hy_supp⟩, rfl⟩
    exact hy_notC hyC
  exact ⟨x, hx, y, hyS, hadj⟩



lemma between_edge_endpoints_or
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Set α) {e : Sym2 α}
    (he : e ∈ (G.between S Sᶜ).edgeSet) :
    (e.out.1 ∈ S ∧ e.out.2 ∈ Sᶜ) ∨ (e.out.1 ∈ Sᶜ ∧ e.out.2 ∈ S) := by
  classical
  have hadj : (G.between S Sᶜ).Adj e.out.1 e.out.2 := by
    have he' : e = s(e.out.1, e.out.2) := e.out_eq.symm
    rw [he'] at he
    exact (SimpleGraph.mem_edgeSet (G := G.between S Sᶜ) (v := e.out.1) (w := e.out.2)).mp he
  exact (SimpleGraph.between_adj.mp hadj).2

lemma eq_of_mem_Scompl_of_mem_between_edgeFinset
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Set α) {e : Sym2 α}
    (he : e ∈ (G.between S Sᶜ).edgeFinset)
    {x y : α} (hx : x ∈ e) (hxSc : x ∈ Sᶜ) (hy : y ∈ e) (hySc : y ∈ Sᶜ) :
    x = y := by
  classical
  have heSet : e ∈ (G.between S Sᶜ).edgeSet := SimpleGraph.mem_edgeFinset.mp he
  have hbx := between_edge_endpoints_or G S heSet
  have hx_iff : x = e.out.1 ∨ x = e.out.2 := by
    have hxmem : x ∈ (s(e.out.1, e.out.2) : Sym2 α) := by
      have hx' : x ∈ e := hx
      rw [← e.out_eq] at hx'
      exact hx'
    exact Sym2.mem_iff.mp hxmem
  have hy_iff : y = e.out.1 ∨ y = e.out.2 := by
    have hymem : y ∈ (s(e.out.1, e.out.2) : Sym2 α) := by
      have hy' : y ∈ e := hy
      rw [← e.out_eq] at hy'
      exact hy'
    exact Sym2.mem_iff.mp hymem
  rcases hbx with ⟨hout1S, hout2Sc⟩ | ⟨hout1Sc, hout2S⟩
  · have hxeq : x = e.out.2 := by
      rcases hx_iff with h | h
      · exact (hxSc (h ▸ hout1S)).elim
      · exact h
    have hyeq : y = e.out.2 := by
      rcases hy_iff with h | h
      · exact (hySc (h ▸ hout1S)).elim
      · exact h
    exact hxeq.trans hyeq.symm
  · have hxeq : x = e.out.1 := by
      rcases hx_iff with h | h
      · exact h
      · exact (hxSc (h ▸ hout2S)).elim
    have hyeq : y = e.out.1 := by
      rcases hy_iff with h | h
      · exact h
      · exact (hySc (h ▸ hout2S)).elim
    exact hxeq.trans hyeq.symm

lemma exists_other_endpoint_in_S
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Set α) {e : Sym2 α}
    (he : e ∈ (G.between S Sᶜ).edgeFinset)
    {x : α} (hx : x ∈ e) (hxSc : x ∈ Sᶜ) :
    ∃ y ∈ S, e = s(x, y) := by
  classical
  have heSet : e ∈ (G.between S Sᶜ).edgeSet := SimpleGraph.mem_edgeFinset.mp he
  have hbx := between_edge_endpoints_or G S heSet
  have hx_iff : x = e.out.1 ∨ x = e.out.2 := by
    have hxmem : x ∈ (s(e.out.1, e.out.2) : Sym2 α) := by
      have hx' : x ∈ e := hx
      rw [← e.out_eq] at hx'
      exact hx'
    exact Sym2.mem_iff.mp hxmem
  rcases hbx with ⟨hout1S, hout2Sc⟩ | ⟨hout1Sc, hout2S⟩
  · have hxeq : x = e.out.2 := by
      rcases hx_iff with h | h
      · exact (hxSc (h ▸ hout1S)).elim
      · exact h
    refine ⟨e.out.1, hout1S, ?_⟩
    calc
      e = s(e.out.1, e.out.2) := e.out_eq.symm
      _ = s(x, e.out.1) := by rw [hxeq, Sym2.eq_swap]
  · have hxeq : x = e.out.1 := by
      rcases hx_iff with h | h
      · exact h
      · exact (hxSc (h ▸ hout2S)).elim
    refine ⟨e.out.2, hout2S, ?_⟩
    calc
      e = s(e.out.1, e.out.2) := e.out_eq.symm
      _ = s(x, e.out.2) := by rw [hxeq]



noncomputable def cutEdgesOf
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Set α)
    (C : (G.induce Sᶜ).ConnectedComponent) : Finset (Sym2 α) := by
  classical
  exact (G.between S Sᶜ).edgeFinset.filter (fun e =>
    ∃ x ∈ componentVertices G Sᶜ C, x ∈ e)

lemma cutEdgesOf_nonempty
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Set α)
    (hGconn : G.Connected) (hS : S.Nonempty)
    (C : (G.induce Sᶜ).ConnectedComponent) :
    (cutEdgesOf G S C).Nonempty := by
  classical
  obtain ⟨x, hx, y, hy, hadj⟩ := exists_cut_edge_of_component G S hGconn hS C
  let e : Sym2 α := s(x, y)
  have hxSc : x ∈ Sᶜ := componentVertices_subset G Sᶜ C hx
  have hadjBetween : (G.between S Sᶜ).Adj x y := by
    rw [SimpleGraph.between_adj]
    exact ⟨hadj, Or.inr ⟨hxSc, hy⟩⟩
  have heT : e ∈ (G.between S Sᶜ).edgeFinset := by
    exact SimpleGraph.mem_edgeFinset.mpr
      ((SimpleGraph.mem_edgeSet (G := G.between S Sᶜ) (v := x) (w := y)).mpr hadjBetween)
  refine ⟨e, ?_⟩
  exact Finset.mem_filter.mpr ⟨heT, x, hx, Sym2.mem_mk_left x y⟩

lemma cutEdgesOf_disjoint
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Set α)
    {C C' : (G.induce Sᶜ).ConnectedComponent} (hne : C ≠ C') :
    Disjoint (cutEdgesOf G S C) (cutEdgesOf G S C') := by
  classical
  rw [Finset.disjoint_left]
  intro e he he'
  rcases Finset.mem_filter.mp he with ⟨heT, hinc⟩
  rcases Finset.mem_filter.mp he' with ⟨_, hinc'⟩
  rcases hinc with ⟨x, hxC, hxe⟩
  rcases hinc' with ⟨y, hyC', hye⟩
  have hxSc : x ∈ Sᶜ := componentVertices_subset G Sᶜ C hxC
  have hySc : y ∈ Sᶜ := componentVertices_subset G Sᶜ C' hyC'
  have hxy : x = y :=
    eq_of_mem_Scompl_of_mem_between_edgeFinset G S heT hxe hxSc hye hySc
  have hxC' : x ∈ componentVertices G Sᶜ C' := by
    rw [hxy]
    exact hyC'
  exact (Set.disjoint_left.mp (componentVertices_disjoint G Sᶜ hne)) hxC hxC'

lemma connected_induce_compl_of_two_cut_edges
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Set α)
    (hGconn : G.Connected)
    (hnoBridge : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (hSc : Sᶜ.Nonempty)
    (hcut : (G.between S Sᶜ).edgeFinset.card = 2) :
    (G.induce Sᶜ).Connected := by
  classical
  let B := G.induce Sᶜ
  by_contra hnot
  have hS_nonempty : S.Nonempty := by
    have hpos : 0 < (G.between S Sᶜ).edgeFinset.card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    have heSet := SimpleGraph.mem_edgeFinset.mp he
    have hbx := between_edge_endpoints_or G S heSet
    rcases hbx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨e.out.1, h1⟩
    · exact ⟨e.out.2, h2⟩
  have hne1 : Nat.card B.ConnectedComponent ≠ 1 := by
    intro h1
    exact hnot ((SimpleGraph.card_connectedComponent_eq_one_iff).mp h1)
  haveI : Nonempty B.ConnectedComponent := by
    obtain ⟨v, hv⟩ := hSc
    exact ⟨B.connectedComponentMk ⟨v, hv⟩⟩
  have hnotsub : ¬ Subsingleton B.ConnectedComponent := by
    intro hsub
    haveI : Subsingleton B.ConnectedComponent := hsub
    exact hne1 (Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩)
  haveI : Nontrivial B.ConnectedComponent := not_subsingleton_iff_nontrivial.mp hnotsub
  obtain ⟨C1, C2, hneC⟩ := exists_pair_ne B.ConnectedComponent
  let A1 := cutEdgesOf G S C1
  let A2 := cutEdgesOf G S C2
  have hA1ne : A1.Nonempty := cutEdgesOf_nonempty G S hGconn hS_nonempty C1
  have hA2ne : A2.Nonempty := cutEdgesOf_nonempty G S hGconn hS_nonempty C2
  have hdisjA : Disjoint A1 A2 := cutEdgesOf_disjoint G S hneC
  have hsubA : A1 ∪ A2 ⊆ (G.between S Sᶜ).edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · exact (Finset.mem_filter.mp h1).1
    · exact (Finset.mem_filter.mp h2).1
  have hA1pos : 1 ≤ A1.card := Finset.card_pos.mpr hA1ne
  have hA2pos : 1 ≤ A2.card := Finset.card_pos.mpr hA2ne
  have hsum_card : A1.card + A2.card ≤ 2 := by
    rw [← Finset.card_union_of_disjoint hdisjA]
    have h := Finset.card_le_card hsubA
    rwa [hcut] at h
  have hA1card : A1.card = 1 := by omega
  obtain ⟨e1, hA1eq⟩ := Finset.card_eq_one.mp hA1card
  have he1A1 : e1 ∈ A1 := by
    rw [hA1eq]
    simp
  rcases Finset.mem_filter.mp he1A1 with ⟨he1T, hinc1⟩
  rcases hinc1 with ⟨x, hxC1, hxe1⟩
  have hxSc : x ∈ Sᶜ := componentVertices_subset G Sᶜ C1 hxC1
  obtain ⟨y, hyS, he1xy⟩ := exists_other_endpoint_in_S G S he1T hxe1 hxSc
  have he1Set : e1 ∈ (G.between S Sᶜ).edgeSet := SimpleGraph.mem_edgeFinset.mp he1T
  have hadjBetween_xy : (G.between S Sᶜ).Adj x y := by
    have he1Set' : s(x, y) ∈ (G.between S Sᶜ).edgeSet := by
      rw [← he1xy]
      exact he1Set
    exact (SimpleGraph.mem_edgeSet (G := G.between S Sᶜ) (v := x) (w := y)).mp he1Set'
  have hadjG : G.Adj x y := (SimpleGraph.between_adj.mp hadjBetween_xy).1
  have hy_notC1 : y ∉ componentVertices G Sᶜ C1 := by
    intro hyC
    have hySc : y ∈ Sᶜ := componentVertices_subset G Sᶜ C1 hyC
    exact hySc hyS
  have hnotreach : ¬ (G.deleteEdges {e1}).Reachable x y := by
    intro hreach
    obtain ⟨p⟩ := hreach
    obtain ⟨u, huC1, v, hvnotC1, hadjDel⟩ :=
      exists_adj_of_walk_mem_of_not_mem (G.deleteEdges {e1}) p hxC1 hy_notC1
    have hdel := (SimpleGraph.deleteEdges_adj).mp hadjDel
    have hadjGuv : G.Adj u v := hdel.1
    have hneuv : s(u, v) ≠ e1 := by
      simpa using hdel.2
    have huSc : u ∈ Sᶜ := componentVertices_subset G Sᶜ C1 huC1
    have hvS : v ∈ S := by
      by_contra hvS
      have hvSc : v ∈ Sᶜ := hvS
      have hadjB : B.Adj ⟨u, huSc⟩ ⟨v, hvSc⟩ := (SimpleGraph.induce_adj).mpr hadjGuv
      have hu_supp : (⟨u, huSc⟩ : {x : α // x ∈ Sᶜ}) ∈ C1.supp := by
        rcases huC1 with ⟨w, hw⟩
        have hw_eq : w.1 = ⟨u, huSc⟩ := by
          apply Subtype.ext
          exact hw
        have hmem : w.1 ∈ C1.supp := w.2
        rw [hw_eq] at hmem
        exact hmem
      have hv_supp : (⟨v, hvSc⟩ : {x : α // x ∈ Sᶜ}) ∈ C1.supp :=
        C1.mem_supp_of_adj_mem_supp hu_supp hadjB
      have hvC1 : v ∈ componentVertices G Sᶜ C1 := ⟨⟨⟨v, hvSc⟩, hv_supp⟩, rfl⟩
      exact hvnotC1 hvC1
    have hadjBetween_uv : (G.between S Sᶜ).Adj u v := by
      rw [SimpleGraph.between_adj]
      exact ⟨hadjGuv, Or.inr ⟨huSc, hvS⟩⟩
    have huvT : s(u, v) ∈ (G.between S Sᶜ).edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr
        ((SimpleGraph.mem_edgeSet (G := G.between S Sᶜ) (v := u) (w := v)).mpr hadjBetween_uv)
    have huvA1 : s(u, v) ∈ A1 :=
      Finset.mem_filter.mpr ⟨huvT, u, huC1, Sym2.mem_mk_left u v⟩
    have huv_eq_e1 : s(u, v) = e1 := by
      have : s(u, v) ∈ ({e1} : Finset (Sym2 α)) := by
        rw [← hA1eq]
        exact huvA1
      simpa using this
    exact hneuv huv_eq_e1
  have he1G : e1 ∈ G.edgeSet := by
    have h := (SimpleGraph.between_adj.mp hadjBetween_xy).1
    rw [he1xy]
    exact (SimpleGraph.mem_edgeSet (G := G) (v := x) (w := y)).mpr h
  have hnotreach' : ¬ (G.deleteEdges {s(x, y)}).Reachable x y := by
    simpa [he1xy] using hnotreach
  have hbridge : G.IsBridge e1 := by
    rw [he1xy]
    exact (SimpleGraph.isBridge_iff (u := x) (v := y)).mpr hnotreach'
  exact (hnoBridge e1 he1G) hbridge

lemma chain_component_complement_connected
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (M : Finset α) (U : Set α) (hU : U = {x | x ∉ M})
    (hMnonempty : M.Nonempty) (hGconn : G.Connected)
    (hnoBridge : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (hdeg : ∀ v : α, v ∉ M → G.degree v = 2)
    (K : (G.induce U).ConnectedComponent) :
    (G.induce (componentVertices G U K)ᶜ).Connected := by
  classical
  let S := componentVertices G U K
  have hSc : Sᶜ.Nonempty := by
    obtain ⟨m, hm⟩ := hMnonempty
    have hm_notU : m ∉ U := by
      rw [hU]
      simp [hm]
    have hm_notS : m ∉ S := fun h => hm_notU (componentVertices_subset G U K h)
    exact ⟨m, hm_notS⟩
  have hcut : (G.between S Sᶜ).edgeFinset.card = 2 :=
    component_between_edgeFinset_card_eq_two G M U hU hMnonempty hGconn hdeg K
  exact connected_induce_compl_of_two_cut_edges G S hGconn hnoBridge hSc hcut

lemma block_delete_edge_connected
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hGconn : G.Connected)
    (hnoBridge : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    {e : Sym2 α} (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).Connected := by
  classical
  exact hGconn.preconnected.connected_deleteEdges_of_not_isBridge (hnoBridge e he)

lemma cycleRank_component_complement
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (M : Finset α) (U : Set α) (hU : U = {x | x ∉ M})
    (hMnonempty : M.Nonempty) (hGconn : G.Connected)
    (hdeg : ∀ v : α, v ∉ M → G.degree v = 2)
    (K : (G.induce U).ConnectedComponent)
    (hr : 1 ≤ G.edgeSet.ncard + 1 - Nat.card α) :
    (G.induce (componentVertices G U K)ᶜ).edgeSet.ncard + 1 -
        Nat.card {x : α | x ∉ componentVertices G U K} =
      (G.edgeSet.ncard + 1 - Nat.card α) - 1 := by
  classical
  let S := componentVertices G U K
  change (G.induce Sᶜ).edgeSet.ncard + 1 -
      Nat.card {x : α | x ∉ S} =
    (G.edgeSet.ncard + 1 - Nat.card α) - 1
  have hSpos : 1 ≤ Nat.card S := one_le_natCard_componentVertices G U K
  have hEU : (G.induce S).edgeSet.ncard = Nat.card S - 1 := by
    rw [show (G.induce S).edgeSet.ncard =
        (G.induce (componentVertices G U K)).edgeSet.ncard by rfl]
    rw [induce_componentVertices_edgeSet_ncard]
    rw [component_edgeSet_ncard_eq_card_sub_one G M U hU hMnonempty hGconn K hdeg]
    rw [natCard_componentVertices]
  have hcut : (G.between S Sᶜ).edgeFinset.card = 2 :=
    component_between_edgeFinset_card_eq_two G M U hU hMnonempty hGconn hdeg K
  have hpart := edgeSet_ncard_partition G S
  have hScompl_card : Nat.card {x : α | x ∉ S} = Nat.card α - Nat.card S := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_compl S
  rw [hEU, hcut] at hpart
  -- hpart : G.edgeSet.ncard = (Nat.card S - 1) + 2 + (G.induce Sᶜ).edgeSet.ncard
  have hm_le_v : Nat.card S ≤ Nat.card α := by
    rw [Nat.card_coe_set_eq]
    exact Set.ncard_le_card S
  have he' : (G.induce Sᶜ).edgeSet.ncard =
      G.edgeSet.ncard - (Nat.card S + 1) := by
    omega
  rw [he', hScompl_card]
  omega



lemma cycleRank_deleteEdge
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) {e : Sym2 α} (he : e ∈ G.edgeSet)
    (hr : 1 ≤ G.edgeSet.ncard + 1 - Nat.card α) :
    (G.deleteEdges {e}).edgeSet.ncard + 1 - Nat.card α =
      (G.edgeSet.ncard + 1 - Nat.card α) - 1 := by
  classical
  have hsub : ({e} : Set (Sym2 α)) ⊆ G.edgeSet := by simpa using he
  have hepos : 1 ≤ G.edgeSet.ncard := by
    have hpos : 0 < G.edgeSet.ncard := (Set.ncard_pos (s := G.edgeSet)).mpr ⟨e, he⟩
    omega
  have he' : (G.deleteEdges {e}).edgeSet.ncard = G.edgeSet.ncard - 1 := by
    rw [SimpleGraph.edgeSet_deleteEdges]
    rw [Set.ncard_sdiff hsub, Set.ncard_singleton]
  rw [he']
  omega

noncomputable def exteriorEdgeSetOfComponent (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent)
    (K : (outsideBlockGraph H C).ConnectedComponent) : Set (Sym2 V) :=
  Sym2.map (fun u : K => (u.1.1 : V)) '' K.toSimpleGraph.edgeSet

noncomputable def exteriorEdgeSet (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (v : C) : Set (Sym2 V) :=
  exteriorEdgeSetOfComponent H C
    ((outsideBlockGraph H C).connectedComponentMk v.1)

lemma exteriorEdgeSetOfComponent_subset (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent)
    (K : (outsideBlockGraph H C).ConnectedComponent) :
    exteriorEdgeSetOfComponent H C K ⊆ H.sub.edgeSet := by
  classical
  intro e he
  rcases he with ⟨e0, he0, rfl⟩
  induction e0 using Sym2.ind with
  | _ x y =>
      have hadjK : K.toSimpleGraph.Adj x y :=
        (SimpleGraph.mem_edgeSet (G := K.toSimpleGraph) (v := x) (w := y)).mp he0
      have hadjB : (outsideBlockGraph H C).Adj x.1 y.1 :=
        (SimpleGraph.ConnectedComponent.toSimpleGraph_adj K x.2 y.2).mp hadjK
      have hadjCoe : (H.sub.coe).Adj x.1 y.1 :=
        (SimpleGraph.deleteEdges_le (G := H.sub.coe) (s := blockEdgeSet H C)) hadjB
      have hadjH : H.sub.Adj x.1.1 y.1.1 := by
        have h := SimpleGraph.Subgraph.coe_adj H.sub x.1 y.1
        rw [← h]
        exact hadjCoe
      change s(x.1.1, y.1.1) ∈ H.sub.edgeSet
      exact (SimpleGraph.Subgraph.mem_edgeSet (G' := H.sub)).mpr hadjH




noncomputable def blockEdgeSetV (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) : Set (Sym2 V) :=
  Sym2.map (fun v : C => (v.1.1 : V)) '' C.toSimpleGraph.edgeSet

noncomputable def outsideEdgeSetV (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) : Set (Sym2 V) :=
  Sym2.map (fun x : H.sub.verts => (x : V)) '' (outsideBlockGraph H C).edgeSet

lemma blockEdgeSetV_eq_image_blockEdgeSet (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) :
    blockEdgeSetV H C =
      Sym2.map (fun x : H.sub.verts => (x : V)) '' blockEdgeSet H C := by
  classical
  ext e
  constructor
  · rintro ⟨e0, he0, rfl⟩
    refine ⟨Sym2.map (fun v : C => (v.1 : H.sub.verts)) e0, ?_, ?_⟩
    · exact ⟨e0, he0, rfl⟩
    · rw [Sym2.map_map]
      rfl
  · rintro ⟨e1, he1, rfl⟩
    rcases he1 with ⟨e0, he0, rfl⟩
    refine ⟨e0, he0, ?_⟩
    rw [Sym2.map_map]
    rfl

lemma blockEdgeSetV_union_outsideEdgeSetV (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) :
    H.sub.edgeSet = blockEdgeSetV H C ∪ outsideEdgeSetV H C := by
  classical
  have hBsub := blockEdgeSet_subset_coe_edgeSet H C
  have hout : (outsideBlockGraph H C).edgeSet = H.sub.coe.edgeSet \ blockEdgeSet H C := by
    dsimp [outsideBlockGraph]
    rw [SimpleGraph.edgeSet_deleteEdges]
  have hunionCoe : blockEdgeSet H C ∪ (outsideBlockGraph H C).edgeSet = H.sub.coe.edgeSet := by
    rw [hout]
    exact Set.union_sdiff_cancel hBsub
  have himg := congrArg
    (fun s : Set (Sym2 H.sub.verts) => Sym2.map (fun x : H.sub.verts => (x : V)) '' s)
    hunionCoe
  simp only [Set.image_union] at himg
  rw [SimpleGraph.Subgraph.image_coe_edgeSet_coe H.sub] at himg
  rw [← himg, blockEdgeSetV_eq_image_blockEdgeSet H C]
  rfl

lemma blockEdgeSetV_disjoint_outsideEdgeSetV (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) :
    Disjoint (blockEdgeSetV H C) (outsideEdgeSetV H C) := by
  classical
  have hBsub := blockEdgeSet_subset_coe_edgeSet H C
  have hout : (outsideBlockGraph H C).edgeSet = H.sub.coe.edgeSet \ blockEdgeSet H C := by
    dsimp [outsideBlockGraph]
    rw [SimpleGraph.edgeSet_deleteEdges]
  have hdisjCoe : Disjoint (blockEdgeSet H C) (outsideBlockGraph H C).edgeSet := by
    rw [hout]
    exact Set.disjoint_sdiff_right
  rw [blockEdgeSetV_eq_image_blockEdgeSet H C, outsideEdgeSetV]
  rw [Set.disjoint_left]
  intro e he1 he2
  rcases he1 with ⟨e1, he1, h1⟩
  rcases he2 with ⟨e2, he2, h2⟩
  have heq : Sym2.map (fun x : H.sub.verts => (x : V)) e1 =
      Sym2.map (fun x : H.sub.verts => (x : V)) e2 := h1.trans h2.symm
  have he12 : e1 = e2 :=
    (Sym2.map.injective (Subtype.val_injective : Function.Injective (Subtype.val : H.sub.verts → V))) heq
  exact (Set.disjoint_left.mp hdisjCoe) he1 (he12 ▸ he2)




noncomputable def blockChainEdgesV (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (U : Set C)
    (i : ChainIndex (C.toSimpleGraph) U) : Set (Sym2 V) :=
  Sym2.map (fun v : C => (v.1.1 : V)) '' chainEdges (C.toSimpleGraph) U i

lemma blockVertexMap_injective (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) :
    Function.Injective (fun v : C => (v.1.1 : V)) := by
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  exact h

lemma blockChainEdgesV_subset (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (U : Set C)
    (i : ChainIndex (C.toSimpleGraph) U) :
    blockChainEdgesV H C U i ⊆ blockEdgeSetV H C := by
  classical
  intro e he
  rcases he with ⟨e0, he0, rfl⟩
  have he0' : e0 ∈ C.toSimpleGraph.edgeSet :=
    chainEdges_subset (C.toSimpleGraph) U i he0
  exact ⟨e0, he0', rfl⟩

lemma blockChainEdgesV_cover (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (U : Set C)
    {e : Sym2 V} (he : e ∈ blockEdgeSetV H C) :
    ∃ i : ChainIndex (C.toSimpleGraph) U, e ∈ blockChainEdgesV H C U i := by
  classical
  rcases he with ⟨e0, he0, rfl⟩
  obtain ⟨i, hi⟩ := chainEdges_cover (C.toSimpleGraph) U he0
  exact ⟨i, ⟨e0, hi, rfl⟩⟩

lemma blockChainEdgesV_disjoint (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (U : Set C) :
    Pairwise (fun i j : ChainIndex (C.toSimpleGraph) U =>
      Disjoint (blockChainEdgesV H C U i) (blockChainEdgesV H C U j)) := by
  classical
  intro i j hij
  rw [Set.disjoint_left]
  intro e hei hej
  rcases hei with ⟨e1, he1, h1⟩
  rcases hej with ⟨e2, he2, h2⟩
  have he12 : e1 = e2 := Sym2.map.injective (blockVertexMap_injective H C) (h1.trans h2.symm)
  have hdisj : Disjoint (chainEdges (C.toSimpleGraph) U i)
      (chainEdges (C.toSimpleGraph) U j) :=
    chainEdges_disjoint (C.toSimpleGraph) U hij
  exact (Set.disjoint_left.mp hdisj) he1 (he12 ▸ he2)

lemma exteriorEdgeSetOfComponent_subset_outside
    (H : StampedSubgraph G S) (C : (blockGraph H).ConnectedComponent)
    (K : (outsideBlockGraph H C).ConnectedComponent) :
    exteriorEdgeSetOfComponent H C K ⊆ outsideEdgeSetV H C := by
  classical
  intro e he
  rcases he with ⟨e0, he0, rfl⟩
  induction e0 using Sym2.ind with
  | _ x y =>
      have hadjK : K.toSimpleGraph.Adj x y :=
        (SimpleGraph.mem_edgeSet (G := K.toSimpleGraph) (v := x) (w := y)).mp he0
      have hadjB : (outsideBlockGraph H C).Adj x.1 y.1 :=
        (SimpleGraph.ConnectedComponent.toSimpleGraph_adj K x.2 y.2).mp hadjK
      have hmem : s(x.1, y.1) ∈ (outsideBlockGraph H C).edgeSet :=
        (SimpleGraph.mem_edgeSet (G := outsideBlockGraph H C) (v := x.1) (w := y.1)).mpr hadjB
      refine ⟨s(x.1, y.1), hmem, ?_⟩
      simp

lemma exteriorEdgeSetOfComponent_disjoint
    (H : StampedSubgraph G S) (C : (blockGraph H).ConnectedComponent)
    {K K' : (outsideBlockGraph H C).ConnectedComponent} (hne : K ≠ K') :
    Disjoint (exteriorEdgeSetOfComponent H C K) (exteriorEdgeSetOfComponent H C K') := by
  classical
  rw [Set.disjoint_left]
  intro e he he'
  rcases he with ⟨e0, he0, hK⟩
  rcases he' with ⟨e1, he1, hK'⟩
  let x := (Sym2.map (fun u : K => (u.1.1 : V)) e0).out.1
  have hxmemK : x ∈ Sym2.map (fun u : K => (u.1.1 : V)) e0 := Sym2.out_fst_mem _
  have hxmemE : x ∈ e := by
    rw [← hK]
    exact hxmemK
  have hxmemK' : x ∈ Sym2.map (fun u : K' => (u.1.1 : V)) e1 := by
    rw [hK']
    exact hxmemE
  obtain ⟨u, hu, hux⟩ := Sym2.mem_map.mp hxmemK
  obtain ⟨u', hu', hu'x⟩ := Sym2.mem_map.mp hxmemK'
  have hsub : u.1 = u'.1 := by
    apply Subtype.ext
    exact hux.trans hu'x.symm
  have hmemK' : u.1 ∈ K'.supp := by
    rw [hsub]
    exact u'.2
  exact hne (SimpleGraph.ConnectedComponent.eq_of_common_vertex u.2 hmemK')

lemma exteriorEdgeSet_disjoint
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    {v w : C} (hne : v ≠ w) :
    Disjoint (exteriorEdgeSet (H : StampedSubgraph G S) C v)
      (exteriorEdgeSet (H : StampedSubgraph G S) C w) := by
  classical
  have hKne :
      (outsideBlockGraph (H : StampedSubgraph G S) C).connectedComponentMk v.1 ≠
      (outsideBlockGraph (H : StampedSubgraph G S) C).connectedComponentMk w.1 := by
    intro hEq
    apply hne
    apply exterior_component_unique_block_vertex H C
    exact SimpleGraph.ConnectedComponent.exact hEq
  exact exteriorEdgeSetOfComponent_disjoint (H : StampedSubgraph G S) C hKne

lemma exteriorEdgeSet_iUnion
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent) :
    Set.iUnion (fun v : C => exteriorEdgeSet (H : StampedSubgraph G S) C v) =
      outsideEdgeSetV (H : StampedSubgraph G S) C := by
  classical
  ext e
  constructor
  · intro hv
    rw [Set.mem_iUnion] at hv
    rcases hv with ⟨v, hv⟩
    exact exteriorEdgeSetOfComponent_subset_outside (H : StampedSubgraph G S) C _ hv
  · intro he
    rcases he with ⟨e0, he0, rfl⟩
    induction e0 using Sym2.ind with
    | _ x y =>
        have hadjB : (outsideBlockGraph (H : StampedSubgraph G S) C).Adj x y :=
          (SimpleGraph.mem_edgeSet
            (G := outsideBlockGraph (H : StampedSubgraph G S) C) (v := x) (w := y)).mp he0
        obtain ⟨v, hreach⟩ := exterior_component_contains_block_vertex H C x
        let K := (outsideBlockGraph (H : StampedSubgraph G S) C).connectedComponentMk v.1
        have hxK : x ∈ K.supp := by
          refine (K.mem_supp_iff x).mpr ?_
          dsimp [K]
          exact SimpleGraph.ConnectedComponent.sound hreach
        have hyK : y ∈ K.supp := K.mem_supp_of_adj_mem_supp hxK hadjB
        let xK : K := ⟨x, hxK⟩
        let yK : K := ⟨y, hyK⟩
        have hadjK : K.toSimpleGraph.Adj xK yK :=
          (SimpleGraph.ConnectedComponent.toSimpleGraph_adj K hxK hyK).mpr hadjB
        have heK : s(xK, yK) ∈ K.toSimpleGraph.edgeSet :=
          (SimpleGraph.mem_edgeSet (G := K.toSimpleGraph) (v := xK) (w := yK)).mpr hadjK
        refine Set.mem_iUnion.mpr ⟨v, ?_⟩
        refine ⟨s(xK, yK), heK, ?_⟩
        change Sym2.map (fun u : K => (u.1.1 : V)) (s(xK, yK)) = s(x.1, y.1)
        rw [Sym2.map_mk]

noncomputable def chainInteriorVertices {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) : ChainIndex G U → Set α
  | Sum.inl K => componentVertices G U K
  | Sum.inr _ => ∅

lemma chainInteriorVertices_subset {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) (i : ChainIndex G U) :
    chainInteriorVertices G U i ⊆ U := by
  classical
  cases i with
  | inl K => exact componentVertices_subset G U K
  | inr e => simp [chainInteriorVertices]

lemma iUnion_componentVertices {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) :
    Set.iUnion (fun K : (G.induce U).ConnectedComponent => componentVertices G U K) = U := by
  classical
  ext x
  constructor
  · intro hx
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨K, hK⟩
    exact componentVertices_subset G U K hK
  · intro hx
    let xU : U := ⟨x, hx⟩
    let K := (G.induce U).connectedComponentMk xU
    have hxK : x ∈ componentVertices G U K := by
      refine ⟨⟨xU, ?_⟩, rfl⟩
      exact (K.mem_supp_iff xU).mpr rfl
    exact Set.mem_iUnion.mpr ⟨K, hxK⟩

lemma chainInteriorVertices_iUnion {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) :
    Set.iUnion (chainInteriorVertices G U) = U := by
  classical
  ext x
  constructor
  · intro hx
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨i, hi⟩
    cases i with
    | inl K => exact componentVertices_subset G U K hi
    | inr e =>
        simp [chainInteriorVertices] at hi
  · intro hx
    rw [← iUnion_componentVertices G U] at hx
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨K, hK⟩
    exact Set.mem_iUnion.mpr ⟨Sum.inl K, hK⟩

lemma chainInteriorVertices_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) :
    Pairwise (fun i j : ChainIndex G U =>
      Disjoint (chainInteriorVertices G U i) (chainInteriorVertices G U j)) := by
  classical
  intro i j hij
  cases i with
  | inl K =>
    cases j with
    | inl K' =>
      have hne : K ≠ K' := by
        intro h
        exact hij (by rw [h])
      exact componentVertices_disjoint G U hne
    | inr e => simp [chainInteriorVertices]
  | inr e =>
    cases j with
    | inl K => simp [chainInteriorVertices]
    | inr e' => simp [chainInteriorVertices]

lemma exteriorEdgeSet_subset_outside (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (v : C) :
    exteriorEdgeSet H C v ⊆ outsideEdgeSetV H C := by
  exact exteriorEdgeSetOfComponent_subset_outside H C _

noncomputable def chainExteriorEdges (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (U : Set C)
    (i : ChainIndex (C.toSimpleGraph) U) : Set (Sym2 V) :=
  Set.iUnion (fun v : {v : C // v ∈ chainInteriorVertices (C.toSimpleGraph) U i} =>
    exteriorEdgeSet H C v.1)

noncomputable def markExteriorEdges (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) : Set (Sym2 V) :=
  Set.iUnion (fun v : {v : C // v ∈ M} => exteriorEdgeSet H C v.1)

lemma chainExteriorEdges_subset_outside (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (U : Set C)
    (i : ChainIndex (C.toSimpleGraph) U) :
    chainExteriorEdges H C U i ⊆ outsideEdgeSetV H C := by
  classical
  intro e he
  rw [chainExteriorEdges, Set.mem_iUnion] at he
  rcases he with ⟨v, hv⟩
  exact exteriorEdgeSet_subset_outside H C v.1 hv

lemma markExteriorEdges_subset_outside (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) :
    markExteriorEdges H C M ⊆ outsideEdgeSetV H C := by
  classical
  intro e he
  rw [markExteriorEdges, Set.mem_iUnion] at he
  rcases he with ⟨v, hv⟩
  exact exteriorEdgeSet_subset_outside H C v.1 hv




noncomputable def chainCoordEdges (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (U : Set C)
    (i : ChainIndex (C.toSimpleGraph) U) : Set (Sym2 V) :=
  blockChainEdgesV H C U i ∪ chainExteriorEdges H C U i

lemma chainExteriorEdges_disjoint (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent) (U : Set C)
    {i j : ChainIndex (C.toSimpleGraph) U} (hij : i ≠ j) :
    Disjoint (chainExteriorEdges (H : StampedSubgraph G S) C U i)
      (chainExteriorEdges (H : StampedSubgraph G S) C U j) := by
  classical
  rw [Set.disjoint_left]
  intro e hei hej
  rw [chainExteriorEdges, Set.mem_iUnion] at hei hej
  rcases hei with ⟨v, hv⟩
  rcases hej with ⟨w, hw⟩
  by_cases hvw : v.1 = w.1
  · have hvi : v.1 ∈ chainInteriorVertices (C.toSimpleGraph) U i := v.2
    have hvj : v.1 ∈ chainInteriorVertices (C.toSimpleGraph) U j := by
      rw [hvw]
      exact w.2
    have hdisj := chainInteriorVertices_disjoint (C.toSimpleGraph) U hij
    exact (Set.disjoint_left.mp hdisj) hvi hvj
  · have hdisjExt : Disjoint (exteriorEdgeSet (H : StampedSubgraph G S) C v.1)
        (exteriorEdgeSet (H : StampedSubgraph G S) C w.1) :=
      exteriorEdgeSet_disjoint H C hvw
    exact (Set.disjoint_left.mp hdisjExt) hv hw

lemma markExteriorEdges_disjoint_chainExteriorEdges
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {v | v ∉ M})
    (i : ChainIndex (C.toSimpleGraph) U) :
    Disjoint (markExteriorEdges (H : StampedSubgraph G S) C M)
      (chainExteriorEdges (H : StampedSubgraph G S) C U i) := by
  classical
  rw [Set.disjoint_left]
  intro e heM heC
  rw [markExteriorEdges, Set.mem_iUnion] at heM
  rw [chainExteriorEdges, Set.mem_iUnion] at heC
  rcases heM with ⟨v, hv⟩
  rcases heC with ⟨w, hw⟩
  have hwNotM : w.1 ∉ M := by
    have hwU : w.1 ∈ U :=
      chainInteriorVertices_subset (C.toSimpleGraph) U i w.2
    simpa [hU] using hwU
  have hvw : v.1 ≠ w.1 := by
    intro h
    exact hwNotM (by rw [← h]; exact v.2)
  have hdisjExt : Disjoint (exteriorEdgeSet (H : StampedSubgraph G S) C v.1)
      (exteriorEdgeSet (H : StampedSubgraph G S) C w.1) :=
    exteriorEdgeSet_disjoint H C hvw
  exact (Set.disjoint_left.mp hdisjExt) hv hw

lemma chainExteriorEdges_disjoint_blockChainEdges
    (H : StampedSubgraph G S) (C : (blockGraph H).ConnectedComponent)
    (U : Set C) (i j : ChainIndex (C.toSimpleGraph) U) :
    Disjoint (chainExteriorEdges H C U i) (blockChainEdgesV H C U j) := by
  have h1 := chainExteriorEdges_subset_outside H C U i
  have h2 := blockChainEdgesV_subset H C U j
  have h3 := (blockEdgeSetV_disjoint_outsideEdgeSetV H C).symm
  exact Disjoint.mono h1 h2 h3

lemma markExteriorEdges_disjoint_blockChainEdges
    (H : StampedSubgraph G S) (C : (blockGraph H).ConnectedComponent)
    (M : Finset C) (U : Set C) (j : ChainIndex (C.toSimpleGraph) U) :
    Disjoint (markExteriorEdges H C M) (blockChainEdgesV H C U j) := by
  have h1 := markExteriorEdges_subset_outside H C M
  have h2 := blockChainEdgesV_subset H C U j
  have h3 := (blockEdgeSetV_disjoint_outsideEdgeSetV H C).symm
  exact Disjoint.mono h1 h2 h3




lemma iUnion_union_family {α β : Type*} (A B : β → Set α) :
    Set.iUnion (fun i => A i ∪ B i) = Set.iUnion A ∪ Set.iUnion B := by
  ext e
  constructor
  · intro h
    rw [Set.mem_iUnion] at h
    rcases h with ⟨i, hi⟩
    rcases hi with hA | hB
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i, hA⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hB⟩)
  · intro h
    rcases h with hA | hB
    · rw [Set.mem_iUnion] at hA
      rcases hA with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, Or.inl hi⟩
    · rw [Set.mem_iUnion] at hB
      rcases hB with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, Or.inr hi⟩

lemma iUnion_split_marks_unmarked {α : Type*} [Fintype α] [DecidableEq α]
    (M : Finset α) (U : Set α) (hU : U = {x | x ∉ M}) (f : α → Set (Sym2 V)) :
    Set.iUnion (fun x : α => f x) =
      Set.iUnion (fun x : {x : α // x ∈ M} => f x.1) ∪
        Set.iUnion (fun x : U => f x.1) := by
  classical
  ext e
  constructor
  · intro h
    rw [Set.mem_iUnion] at h
    rcases h with ⟨x, hx⟩
    by_cases hxM : x ∈ M
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨x, hxM⟩, hx⟩)
    · have hxU : x ∈ U := by
        rw [hU]
        exact hxM
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨x, hxU⟩, hx⟩)
  · intro h
    rcases h with hM | hU'
    · rw [Set.mem_iUnion] at hM
      rcases hM with ⟨x, hx⟩
      exact Set.mem_iUnion.mpr ⟨x.1, hx⟩
    · rw [Set.mem_iUnion] at hU'
      rcases hU' with ⟨x, hx⟩
      exact Set.mem_iUnion.mpr ⟨x.1, hx⟩

lemma blockChainEdgesV_iUnion (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (U : Set C) :
    Set.iUnion (fun i : ChainIndex (C.toSimpleGraph) U =>
      blockChainEdgesV H C U i) = blockEdgeSetV H C := by
  classical
  ext e
  constructor
  · intro he
    rw [Set.mem_iUnion] at he
    rcases he with ⟨i, hi⟩
    exact blockChainEdgesV_subset H C U i hi
  · intro he
    obtain ⟨i, hi⟩ := blockChainEdgesV_cover H C U he
    exact Set.mem_iUnion.mpr ⟨i, hi⟩

lemma chainExteriorEdges_iUnion (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (U : Set C) :
    Set.iUnion (fun i : ChainIndex (C.toSimpleGraph) U =>
      chainExteriorEdges H C U i) =
      Set.iUnion (fun v : U => exteriorEdgeSet H C v.1) := by
  classical
  ext e
  constructor
  · intro he
    rw [Set.mem_iUnion] at he
    rcases he with ⟨i, hi⟩
    rw [chainExteriorEdges, Set.mem_iUnion] at hi
    rcases hi with ⟨v, hv⟩
    have hvU : v.1 ∈ U :=
      chainInteriorVertices_subset (C.toSimpleGraph) U i v.2
    exact Set.mem_iUnion.mpr ⟨⟨v.1, hvU⟩, hv⟩
  · intro he
    rw [Set.mem_iUnion] at he
    rcases he with ⟨v, hv⟩
    have hmemUnion : v.1 ∈ Set.iUnion (chainInteriorVertices (C.toSimpleGraph) U) := by
      rw [chainInteriorVertices_iUnion]
      exact v.2
    rw [Set.mem_iUnion] at hmemUnion
    rcases hmemUnion with ⟨i, hvi⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [chainExteriorEdges, Set.mem_iUnion]
    exact ⟨⟨v.1, hvi⟩, hv⟩

lemma outsideEdgeSetV_eq_mark_union_chain (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M}) :
    outsideEdgeSetV (H : StampedSubgraph G S) C =
      markExteriorEdges (H : StampedSubgraph G S) C M ∪
        Set.iUnion (fun i : ChainIndex (C.toSimpleGraph) U =>
          chainExteriorEdges (H : StampedSubgraph G S) C U i) := by
  classical
  have hunion := exteriorEdgeSet_iUnion H C
  have hsplit := iUnion_split_marks_unmarked (M := M) (U := U)
    (f := fun v : C => exteriorEdgeSet (H : StampedSubgraph G S) C v) hU
  have hchain := chainExteriorEdges_iUnion (H := (H : StampedSubgraph G S)) C U
  rw [← hunion, hsplit, ← hchain]
  rfl

lemma chainCoordEdges_disjoint (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent) (U : Set C)
    {i j : ChainIndex (C.toSimpleGraph) U} (hij : i ≠ j) :
    Disjoint (chainCoordEdges (H : StampedSubgraph G S) C U i)
      (chainCoordEdges (H : StampedSubgraph G S) C U j) := by
  classical
  have hbb : Disjoint (blockChainEdgesV (H : StampedSubgraph G S) C U i)
      (blockChainEdgesV (H : StampedSubgraph G S) C U j) :=
    blockChainEdgesV_disjoint (H : StampedSubgraph G S) C U hij
  have hbe : Disjoint (blockChainEdgesV (H : StampedSubgraph G S) C U i)
      (chainExteriorEdges (H : StampedSubgraph G S) C U j) :=
    (chainExteriorEdges_disjoint_blockChainEdges (H : StampedSubgraph G S) C U j i).symm
  have heb : Disjoint (chainExteriorEdges (H : StampedSubgraph G S) C U i)
      (blockChainEdgesV (H : StampedSubgraph G S) C U j) :=
    chainExteriorEdges_disjoint_blockChainEdges (H : StampedSubgraph G S) C U i j
  have hee : Disjoint (chainExteriorEdges (H : StampedSubgraph G S) C U i)
      (chainExteriorEdges (H : StampedSubgraph G S) C U j) :=
    chainExteriorEdges_disjoint H C U hij
  have h1 : Disjoint (blockChainEdgesV (H : StampedSubgraph G S) C U i)
      (blockChainEdgesV (H : StampedSubgraph G S) C U j ∪
        chainExteriorEdges (H : StampedSubgraph G S) C U j) :=
    hbb.union_right hbe
  have h2 : Disjoint (chainExteriorEdges (H : StampedSubgraph G S) C U i)
      (blockChainEdgesV (H : StampedSubgraph G S) C U j ∪
        chainExteriorEdges (H : StampedSubgraph G S) C U j) :=
    heb.union_right hee
  exact h1.union_left h2

lemma markExteriorEdges_disjoint_chainCoordEdges
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (i : ChainIndex (C.toSimpleGraph) U) :
    Disjoint (markExteriorEdges (H : StampedSubgraph G S) C M)
      (chainCoordEdges (H : StampedSubgraph G S) C U i) := by
  classical
  have hblock := markExteriorEdges_disjoint_blockChainEdges
    (H : StampedSubgraph G S) C M U i
  have hext := markExteriorEdges_disjoint_chainExteriorEdges H C M U hU i
  exact hblock.union_right hext




lemma union_of_coordinates (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M}) :
    markExteriorEdges (H : StampedSubgraph G S) C M ∪
      Set.iUnion (fun i : ChainIndex (C.toSimpleGraph) U =>
        chainCoordEdges (H : StampedSubgraph G S) C U i) =
    (H : StampedSubgraph G S).sub.edgeSet := by
  classical
  have hH := blockEdgeSetV_union_outsideEdgeSetV (H := (H : StampedSubgraph G S)) C
  have hblock := blockChainEdgesV_iUnion (H := (H : StampedSubgraph G S)) C U
  have houtside := outsideEdgeSetV_eq_mark_union_chain H C M U hU
  have hdist := iUnion_union_family
    (A := fun i : ChainIndex (C.toSimpleGraph) U =>
      blockChainEdgesV (H : StampedSubgraph G S) C U i)
    (B := fun i : ChainIndex (C.toSimpleGraph) U =>
      chainExteriorEdges (H : StampedSubgraph G S) C U i)
  have hcoord : Set.iUnion (fun i : ChainIndex (C.toSimpleGraph) U =>
      chainCoordEdges (H : StampedSubgraph G S) C U i) =
      blockEdgeSetV (H : StampedSubgraph G S) C ∪
        Set.iUnion (fun i : ChainIndex (C.toSimpleGraph) U =>
          chainExteriorEdges (H : StampedSubgraph G S) C U i) := by
    calc
      Set.iUnion (fun i : ChainIndex (C.toSimpleGraph) U =>
          chainCoordEdges (H : StampedSubgraph G S) C U i)
          = Set.iUnion (fun i : ChainIndex (C.toSimpleGraph) U =>
              blockChainEdgesV (H : StampedSubgraph G S) C U i ∪
                chainExteriorEdges (H : StampedSubgraph G S) C U i) := rfl
      _ = Set.iUnion (fun i : ChainIndex (C.toSimpleGraph) U =>
              blockChainEdgesV (H : StampedSubgraph G S) C U i) ∪
            Set.iUnion (fun i : ChainIndex (C.toSimpleGraph) U =>
              chainExteriorEdges (H : StampedSubgraph G S) C U i) := hdist
      _ = blockEdgeSetV (H : StampedSubgraph G S) C ∪
            Set.iUnion (fun i : ChainIndex (C.toSimpleGraph) U =>
              chainExteriorEdges (H : StampedSubgraph G S) C U i) := by rw [hblock]
  rw [hH, hcoord, houtside]
  ac_rfl

noncomputable def largeBlockCoordEdges (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) (U : Set C) :
    Option (ChainIndex (C.toSimpleGraph) U) → Set (Sym2 V)
  | none => markExteriorEdges H C M
  | some i => chainCoordEdges H C U i

lemma largeBlockCoordEdges_iUnion (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M}) :
    Set.iUnion (largeBlockCoordEdges (H : StampedSubgraph G S) C M U) =
      (H : StampedSubgraph G S).sub.edgeSet := by
  classical
  have hunion := union_of_coordinates H C M U hU
  ext e
  constructor
  · intro he
    rw [Set.mem_iUnion] at he
    rcases he with ⟨i, hi⟩
    cases i with
    | none =>
        have hmem : e ∈ markExteriorEdges (H : StampedSubgraph G S) C M ∪
            Set.iUnion (fun i : ChainIndex (C.toSimpleGraph) U =>
              chainCoordEdges (H : StampedSubgraph G S) C U i) := Or.inl hi
        rwa [hunion] at hmem
    | some i =>
        have hmem : e ∈ markExteriorEdges (H : StampedSubgraph G S) C M ∪
            Set.iUnion (fun i : ChainIndex (C.toSimpleGraph) U =>
              chainCoordEdges (H : StampedSubgraph G S) C U i) :=
          Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
        rwa [hunion] at hmem
  · intro he
    rw [← hunion] at he
    rcases he with hM | hC
    · exact Set.mem_iUnion.mpr ⟨none, hM⟩
    · rw [Set.mem_iUnion] at hC
      rcases hC with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨some i, hi⟩

lemma largeBlockCoordEdges_disjoint (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M}) :
    Pairwise (fun i j : Option (ChainIndex (C.toSimpleGraph) U) =>
      Disjoint (largeBlockCoordEdges (H : StampedSubgraph G S) C M U i)
        (largeBlockCoordEdges (H : StampedSubgraph G S) C M U j)) := by
  classical
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some j =>
        exact markExteriorEdges_disjoint_chainCoordEdges H C M U hU j
  | some i =>
    cases j with
    | none =>
        exact (markExteriorEdges_disjoint_chainCoordEdges H C M U hU i).symm
    | some j =>
        have hij' : i ≠ j := by
          intro h
          exact hij (by rw [h])
        exact chainCoordEdges_disjoint H C U hij'

noncomputable def largeBlockCoordEdgesEq (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) (U : Set C)
    (i0 : ChainIndex (C.toSimpleGraph) U)
    (i : ChainIndex (C.toSimpleGraph) U) : Set (Sym2 V) :=
  if i = i0 then chainCoordEdges H C U i ∪ markExteriorEdges H C M
  else chainCoordEdges H C U i

lemma largeBlockCoordEdgesEq_iUnion (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (i0 : ChainIndex (C.toSimpleGraph) U) :
    Set.iUnion (largeBlockCoordEdgesEq (H : StampedSubgraph G S) C M U i0) =
      (H : StampedSubgraph G S).sub.edgeSet := by
  classical
  have hunion := union_of_coordinates H C M U hU
  ext e
  constructor
  · intro he
    rw [Set.mem_iUnion] at he
    rcases he with ⟨i, hi⟩
    by_cases h : i = i0
    · have hi' : e ∈ chainCoordEdges (H : StampedSubgraph G S) C U i ∪
          markExteriorEdges (H : StampedSubgraph G S) C M := by
        simpa [largeBlockCoordEdgesEq, h] using hi
      rcases hi' with hc | hm
      · rw [← hunion]
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, hc⟩)
      · rw [← hunion]
        exact Or.inl hm
    · have hi' : e ∈ chainCoordEdges (H : StampedSubgraph G S) C U i := by
        simpa [largeBlockCoordEdgesEq, h] using hi
      rw [← hunion]
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi'⟩)
  · intro he
    rw [← hunion] at he
    rcases he with hm | hc
    · refine Set.mem_iUnion.mpr ⟨i0, ?_⟩
      simp [largeBlockCoordEdgesEq]
      exact Or.inr hm
    · rw [Set.mem_iUnion] at hc
      rcases hc with ⟨i, hi⟩
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      by_cases h : i = i0
      · subst i
        simp [largeBlockCoordEdgesEq]
        exact Or.inl hi
      · simp [largeBlockCoordEdgesEq, h]
        exact hi

lemma largeBlockCoordEdgesEq_disjoint (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (i0 : ChainIndex (C.toSimpleGraph) U) :
    Pairwise (fun i j : ChainIndex (C.toSimpleGraph) U =>
      Disjoint (largeBlockCoordEdgesEq (H : StampedSubgraph G S) C M U i0 i)
        (largeBlockCoordEdgesEq (H : StampedSubgraph G S) C M U i0 j)) := by
  classical
  intro i j hij
  by_cases hi : i = i0 <;> by_cases hj : j = i0
  · exact (hij (hi.trans hj.symm)).elim
  · have hne : i0 ≠ j := by
      rw [← hi]
      exact hij
    have hcc : Disjoint (chainCoordEdges (H : StampedSubgraph G S) C U i0)
        (chainCoordEdges (H : StampedSubgraph G S) C U j) :=
      chainCoordEdges_disjoint H C U hne
    have hm : Disjoint (markExteriorEdges (H : StampedSubgraph G S) C M)
        (chainCoordEdges (H : StampedSubgraph G S) C U j) :=
      markExteriorEdges_disjoint_chainCoordEdges H C M U hU j
    have hdisj := hcc.union_left hm
    simpa [largeBlockCoordEdgesEq, hi, hj] using hdisj
  · have hne : i ≠ i0 := by
      intro h
      exact hi h
    have hne' : i ≠ i0 := hne
    have hcc : Disjoint (chainCoordEdges (H : StampedSubgraph G S) C U i)
        (chainCoordEdges (H : StampedSubgraph G S) C U i0) :=
      chainCoordEdges_disjoint H C U hne'
    have hm : Disjoint (chainCoordEdges (H : StampedSubgraph G S) C U i)
        (markExteriorEdges (H : StampedSubgraph G S) C M) :=
      (markExteriorEdges_disjoint_chainCoordEdges H C M U hU i).symm
    have hdisj := hcc.union_right hm
    simpa [largeBlockCoordEdgesEq, hi, hj] using hdisj
  · have hdisj := chainCoordEdges_disjoint H C U hij
    simpa [largeBlockCoordEdgesEq, hi, hj] using hdisj

noncomputable def complementEdgeSubgraph (H : StampedSubgraph G S) (E : Set (Sym2 V)) :
    G.Subgraph where
  verts := {x : V | ∃ e ∈ H.sub.edgeSet \ E, x ∈ e}
  Adj := fun x y => s(x, y) ∈ H.sub.edgeSet \ E
  adj_sub := by
    intro x y h
    have hH : s(x, y) ∈ H.sub.edgeSet := (Set.mem_sdiff (s(x, y))).mp h |>.1
    have hAdjH : H.sub.Adj x y := (SimpleGraph.Subgraph.mem_edgeSet).mp hH
    exact H.sub.adj_sub hAdjH
  edge_vert := by
    intro x y h
    exact ⟨s(x, y), h, Sym2.mem_mk_left x y⟩
  symm := ⟨by
    intro x y h
    simpa [Sym2.eq_swap] using h⟩

lemma complementEdgeSubgraph_le (H : StampedSubgraph G S) (E : Set (Sym2 V)) :
    complementEdgeSubgraph H E ≤ H.sub := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases hx with ⟨e, he, hxe⟩
    exact mem_verts_of_mem_edgeSet H ((Set.mem_sdiff _).mp he).1 hxe
  · intro x y h
    exact (SimpleGraph.Subgraph.mem_edgeSet).mp ((Set.mem_sdiff _).mp h).1




noncomputable def complementStamped (H : StampedSubgraph G S) (E : Set (Sym2 V)) :
    StampedSubgraph G S :=
  H.ofSubgraph (complementEdgeSubgraph H E) (complementEdgeSubgraph_le H E)

lemma complementStamped_le (H : StampedSubgraph G S) (E : Set (Sym2 V)) :
    complementStamped H E ≤ H := by
  classical
  exact H.ofSubgraph_le _ _

lemma complementEdgeSubgraph_edgeSet (H : StampedSubgraph G S) (E : Set (Sym2 V)) :
    (complementEdgeSubgraph H E).edgeSet = H.sub.edgeSet \ E := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ x y =>
      simp [complementEdgeSubgraph, SimpleGraph.Subgraph.mem_edgeSet]

lemma complementStamped_edgeSet (H : StampedSubgraph G S) (E : Set (Sym2 V)) :
    (complementStamped H E).sub.edgeSet = H.sub.edgeSet \ E := by
  classical
  rw [complementStamped, StampedSubgraph.ofSubgraph_sub]
  exact complementEdgeSubgraph_edgeSet H E

noncomputable def largeBlockJ (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) (U : Set C)
    (i : Option (ChainIndex (C.toSimpleGraph) U)) : StampedSubgraph G S :=
  complementStamped H (largeBlockCoordEdges H C M U i)

lemma largeBlockJ_le (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) (U : Set C)
    (i : Option (ChainIndex (C.toSimpleGraph) U)) :
    largeBlockJ H C M U i ≤ H := by
  exact complementStamped_le H _

lemma largeBlockJ_edgeSet (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) (U : Set C)
    (i : Option (ChainIndex (C.toSimpleGraph) U)) :
    (largeBlockJ H C M U i).sub.edgeSet =
      H.sub.edgeSet \ largeBlockCoordEdges H C M U i := by
  classical
  exact complementStamped_edgeSet H _

noncomputable def largeBlockJEq (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) (U : Set C)
    (i0 : ChainIndex (C.toSimpleGraph) U) (i : ChainIndex (C.toSimpleGraph) U) :
    StampedSubgraph G S :=
  complementStamped H (largeBlockCoordEdgesEq H C M U i0 i)

lemma largeBlockJEq_le (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) (U : Set C)
    (i0 : ChainIndex (C.toSimpleGraph) U) (i : ChainIndex (C.toSimpleGraph) U) :
    largeBlockJEq H C M U i0 i ≤ H := by
  exact complementStamped_le H _

lemma largeBlockJEq_edgeSet (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) (U : Set C)
    (i0 : ChainIndex (C.toSimpleGraph) U) (i : ChainIndex (C.toSimpleGraph) U) :
    (largeBlockJEq H C M U i0 i).sub.edgeSet =
      H.sub.edgeSet \ largeBlockCoordEdgesEq H C M U i0 i := by
  classical
  exact complementStamped_edgeSet H _

lemma subgraph_connected_of_connected_subgraph_reachable
    (K K0 : G.Subgraph) (hK0conn : K0.Connected) (hK0le : K0 ≤ K)
    (hreach : ∀ x : K.verts, ∃ y : K0.verts, K.coe.Reachable x ⟨y.1, hK0le.1 y.2⟩) :
    K.Connected := by
  classical
  obtain ⟨s0, hs0⟩ :=
    (SimpleGraph.connected_iff_exists_forall_reachable K0.coe).mp hK0conn.coe
  let s0K : K.verts := ⟨s0.1, hK0le.1 s0.2⟩
  let f : K0.coe →g K.coe :=
    { toFun := fun z => ⟨z.1, hK0le.1 z.2⟩
      map_rel' := by
        intro a b hab
        exact hK0le.2 hab }
  have hreachK0 : ∀ y : K0.verts, K.coe.Reachable s0K ⟨y.1, hK0le.1 y.2⟩ := by
    intro y
    obtain ⟨p⟩ := hs0 y
    exact ⟨p.map f⟩
  rw [SimpleGraph.Subgraph.connected_iff']
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨s0K, ?_⟩
  intro x
  rcases hreach x with ⟨y, hxy⟩
  exact (hreachK0 y).trans hxy.symm

noncomputable def graphImageSubgraph {X : Type*} [Fintype X] [DecidableEq X] (B : SimpleGraph X) (f : X → V)
    (hhom : ∀ u v, B.Adj u v → G.Adj (f u) (f v)) : G.Subgraph where
  verts := f '' Set.univ
  Adj x y := ∃ u v : X, f u = x ∧ f v = y ∧ B.Adj u v
  adj_sub := by
    rintro x y ⟨u, v, rfl, rfl, huv⟩
    exact hhom u v huv
  edge_vert := by
    rintro x y ⟨u, v, rfl, rfl, huv⟩
    exact ⟨u, by simp⟩
  symm := ⟨by
    rintro x y ⟨u, v, rfl, rfl, huv⟩
    exact ⟨v, u, rfl, rfl, B.adj_symm huv⟩⟩

lemma graphImageSubgraph_connected {X : Type*} [Fintype X] [DecidableEq X] (B : SimpleGraph X) (f : X → V)
    (hhom : ∀ u v, B.Adj u v → G.Adj (f u) (f v)) (hB : B.Connected) :
    (graphImageSubgraph B f hhom).Connected := by
  classical
  let K := graphImageSubgraph B f hhom
  obtain ⟨s0, hs0⟩ := (SimpleGraph.connected_iff_exists_forall_reachable B).mp hB
  let s0K : K.verts := ⟨f s0, ⟨s0, by simp⟩⟩
  let hom : B →g K.coe :=
    { toFun := fun u => ⟨f u, ⟨u, by simp⟩⟩
      map_rel' := by
        intro u v huv
        exact ⟨u, v, rfl, rfl, huv⟩ }
  rw [SimpleGraph.Subgraph.connected_iff']
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨s0K, ?_⟩
  intro x
  obtain ⟨u, -, hu⟩ := x.2
  obtain ⟨p⟩ := hs0 u
  have hmap : K.coe.Walk s0K x := by
    have h := p.map hom
    have h1 : hom s0 = s0K := by
      apply Subtype.ext
      rfl
    have h2 : hom u = x := by
      apply Subtype.ext
      exact hu
    rw [h1, h2] at h
    exact h
  exact ⟨hmap⟩

lemma graphImageSubgraph_edgeSet {X : Type*} [Fintype X] [DecidableEq X] (B : SimpleGraph X) (f : X → V)
    (hhom : ∀ u v, B.Adj u v → G.Adj (f u) (f v)) :
    (graphImageSubgraph B f hhom).edgeSet = Sym2.map f '' B.edgeSet := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ x y =>
      constructor
      · intro he
        rw [SimpleGraph.Subgraph.mem_edgeSet] at he
        rcases he with ⟨u, v, hux, hvy, huv⟩
        refine ⟨s(u, v), ?_, ?_⟩
        · exact (SimpleGraph.mem_edgeSet (G := B) (v := u) (w := v)).mpr huv
        · rw [Sym2.map_mk, hux, hvy]
      · rintro ⟨e0, he0, he0eq⟩
        induction e0 using Sym2.ind with
        | _ u v =>
            have huv : B.Adj u v :=
              (SimpleGraph.mem_edgeSet (G := B) (v := u) (w := v)).mp he0
            have hpair : f u = x ∧ f v = y ∨ f u = y ∧ f v = x := by
              have h := he0eq
              rw [Sym2.map_mk] at h
              exact Sym2.eq_iff.mp h
            rw [SimpleGraph.Subgraph.mem_edgeSet]
            rcases hpair with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
            · exact ⟨u, v, hux, hvy, huv⟩
            · exact ⟨v, u, hvx, huy, B.adj_symm huv⟩

lemma exteriorAdj_of_toSimpleGraph_adj (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent)
    (K : (outsideBlockGraph H C).ConnectedComponent)
    (u w : K) (huw : K.toSimpleGraph.Adj u w) :
    G.Adj (u.1.1 : V) (w.1.1 : V) := by
  classical
  have hadjB : (outsideBlockGraph H C).Adj u.1 w.1 :=
    (SimpleGraph.ConnectedComponent.toSimpleGraph_adj K u.2 w.2).mp huw
  have hadjCoe : (H.sub.coe).Adj u.1 w.1 :=
    (SimpleGraph.deleteEdges_le (G := H.sub.coe) (s := blockEdgeSet H C)) hadjB
  have hadjH : H.sub.Adj u.1.1 w.1.1 := by
    have h := SimpleGraph.Subgraph.coe_adj H.sub u.1 w.1
    rw [← h]
    exact hadjCoe
  exact H.sub.adj_sub hadjH

noncomputable def exteriorSubgraph (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (v : C) : G.Subgraph :=
  graphImageSubgraph
    (((outsideBlockGraph H C).connectedComponentMk v.1).toSimpleGraph)
    (fun u : ((outsideBlockGraph H C).connectedComponentMk v.1) => (u.1.1 : V))
    (exteriorAdj_of_toSimpleGraph_adj H C
      ((outsideBlockGraph H C).connectedComponentMk v.1))

lemma exteriorSubgraph_edgeSet (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (v : C) :
    (exteriorSubgraph H C v).edgeSet = exteriorEdgeSet H C v := by
  classical
  rw [exteriorSubgraph, graphImageSubgraph_edgeSet]
  rfl

lemma exteriorSubgraph_connected (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (v : C) :
    (exteriorSubgraph H C v).Connected := by
  classical
  let K := (outsideBlockGraph H C).connectedComponentMk v.1
  have hKconn : K.toSimpleGraph.Connected :=
    SimpleGraph.ConnectedComponent.connected_toSimpleGraph K
  exact graphImageSubgraph_connected K.toSimpleGraph (fun u : K => (u.1.1 : V))
    (exteriorAdj_of_toSimpleGraph_adj H C K) hKconn

lemma exteriorSubgraph_self_mem_verts (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (v : C) :
    v.1.1 ∈ (exteriorSubgraph H C v).verts := by
  classical
  let K := (outsideBlockGraph H C).connectedComponentMk v.1
  have hvK : v.1 ∈ K.supp := (K.mem_supp_iff v.1).mpr rfl
  refine ⟨⟨v.1, hvK⟩, ?_, ?_⟩
  · simp
  · rfl

lemma subgraph_connected_of_cover_connected {ι : Type*}
    (K K0 : G.Subgraph) (hK0 : K0.Connected) (hK0le : K0 ≤ K)
    (S : Set ι) (root : ι → V) (E : ι → G.Subgraph)
    (hE_le : ∀ i ∈ S, E i ≤ K)
    (hE_conn : ∀ i ∈ S, (E i).Connected)
    (hroot : ∀ i ∈ S, root i ∈ (E i).verts ∧ root i ∈ K0.verts)
    (hcover : ∀ x ∈ K.verts, x ∈ K0.verts ∨ ∃ i ∈ S, x ∈ (E i).verts) :
    K.Connected := by
  classical
  apply subgraph_connected_of_connected_subgraph_reachable K K0 hK0 hK0le
  intro x
  by_cases hx0 : x.1 ∈ K0.verts
  · let y : K0.verts := ⟨x.1, hx0⟩
    refine ⟨y, ?_⟩
    have hxeq : x = (⟨y.1, hK0le.1 y.2⟩ : K.verts) := Subtype.ext rfl
    rw [hxeq]
  · rcases hcover x.1 x.2 with hxK0 | ⟨i, hiS, hxEi⟩
    · exact (hx0 hxK0).elim
    · have hroot' := hroot i hiS
      let xE : (E i).verts := ⟨x.1, hxEi⟩
      let rE : (E i).verts := ⟨root i, hroot'.1⟩
      obtain ⟨p⟩ := (hE_conn i hiS).preconnected xE rE
      let inc : (E i).coe →g K.coe := SimpleGraph.Subgraph.inclusion (hE_le i hiS)
      have hp : K.coe.Walk (inc xE) (inc rE) := p.map inc
      refine ⟨⟨root i, hroot'.2⟩, ?_⟩
      have hstart : (inc xE : K.verts) = x := Subtype.ext rfl
      have hend : (inc rE : K.verts) = (⟨root i, hK0le.1 hroot'.2⟩ : K.verts) :=
        Subtype.ext rfl
      rw [← hstart, ← hend]
      exact ⟨hp⟩

lemma blockAdj_of_toSimpleGraph_adj (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) {u w : C}
    (huw : C.toSimpleGraph.Adj u w) :
    G.Adj (u.1.1 : V) (w.1.1 : V) := by
  classical
  have hmemC : s(u, w) ∈ C.toSimpleGraph.edgeSet :=
    (SimpleGraph.mem_edgeSet (G := C.toSimpleGraph) (v := u) (w := w)).mpr huw
  have hmemBlock : s(u.1, w.1) ∈ (blockGraph H).edgeSet := by
    have h := toSimpleGraph_edge_mem_blockGraph H C hmemC
    simpa [Sym2.map_mk] using h
  have hmemCoe : s(u.1, w.1) ∈ H.sub.coe.edgeSet :=
    SimpleGraph.edgeSet_mono (blockGraph_le_coe H) hmemBlock
  have hadjCoe : H.sub.coe.Adj u.1 w.1 :=
    (SimpleGraph.mem_edgeSet (G := H.sub.coe) (v := u.1) (w := w.1)).mp hmemCoe
  have hadjH : H.sub.Adj u.1.1 w.1.1 := by
    have h := SimpleGraph.Subgraph.coe_adj H.sub u.1 w.1
    rw [← h]
    exact hadjCoe
  exact H.sub.adj_sub hadjH

noncomputable def fullBlockSubgraph (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) : G.Subgraph :=
  graphImageSubgraph C.toSimpleGraph (fun u : C => (u.1.1 : V))
    (by
      intro u w huw
      exact blockAdj_of_toSimpleGraph_adj H C huw)

noncomputable def inducedBlockSubgraph (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (S : Set C) : G.Subgraph :=
  graphImageSubgraph (C.toSimpleGraph.induce S) (fun u : S => (u.1.1 : V))
    (by
      intro u w huw
      have huw' : C.toSimpleGraph.Adj u.1 w.1 := (SimpleGraph.induce_adj).mp huw
      exact blockAdj_of_toSimpleGraph_adj H C huw')

noncomputable def deleteEdgeBlockSubgraph (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (e : Sym2 C) : G.Subgraph :=
  graphImageSubgraph (C.toSimpleGraph.deleteEdges {e}) (fun u : C => (u.1.1 : V))
    (by
      intro u w huw
      have huw' : C.toSimpleGraph.Adj u w := (SimpleGraph.deleteEdges_adj.mp huw).1
      exact blockAdj_of_toSimpleGraph_adj H C huw')

lemma fullBlockSubgraph_connected (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) :
    (fullBlockSubgraph H C).Connected := by
  classical
  exact graphImageSubgraph_connected C.toSimpleGraph (fun u : C => (u.1.1 : V))
    (by
      intro u w huw
      exact blockAdj_of_toSimpleGraph_adj H C huw)
    (SimpleGraph.ConnectedComponent.connected_toSimpleGraph C)

lemma fullBlockSubgraph_edgeSet (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) :
    (fullBlockSubgraph H C).edgeSet = blockEdgeSetV H C := by
  classical
  rw [fullBlockSubgraph, graphImageSubgraph_edgeSet]
  rfl

lemma exteriorSubgraph_verts_root_or_incident
    (H : StampedSubgraph G S) (C : (blockGraph H).ConnectedComponent) (v : C)
    {x : V} (hx : x ∈ (exteriorSubgraph H C v).verts) :
    x = v.1.1 ∨ ∃ e ∈ (exteriorSubgraph H C v).edgeSet, x ∈ e := by
  classical
  let K := (outsideBlockGraph H C).connectedComponentMk v.1
  rcases hx with ⟨u, -, hux⟩
  by_cases huv : u.1 = v.1
  · left
    have : x = v.1.1 := by
      rw [← hux]
      simp [huv]
    exact this
  · right
    let r : K := ⟨v.1, (K.mem_supp_iff v.1).mpr rfl⟩
    have hune : u ≠ r := by
      intro h
      apply huv
      have h' := congrArg (fun z : K => z.1) h
      simpa [r] using h'
    haveI : Nontrivial K := ⟨u, r, hune⟩
    have hpos : 0 < K.toSimpleGraph.degree u :=
      (SimpleGraph.ConnectedComponent.connected_toSimpleGraph K).preconnected.degree_pos_of_nontrivial u
    obtain ⟨w, huw⟩ := (SimpleGraph.degree_pos_iff_exists_adj K.toSimpleGraph u).mp hpos
    refine ⟨s(u.1.1, w.1.1), ?_, ?_⟩
    · rw [exteriorSubgraph_edgeSet]
      refine ⟨s(u, w), ?_, ?_⟩
      · exact (SimpleGraph.mem_edgeSet (G := K.toSimpleGraph) (v := u) (w := w)).mpr huw
      · simp
    · rw [← hux]
      exact Sym2.mem_mk_left _ _

lemma blockEdgeSetV_subset_H (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) :
    blockEdgeSetV H C ⊆ H.sub.edgeSet := by
  have h := blockEdgeSetV_union_outsideEdgeSetV H C
  rw [h]
  exact Set.subset_union_left

lemma blockEdgeSetV_disjoint_markExteriorEdges (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) :
    Disjoint (blockEdgeSetV H C) (markExteriorEdges H C M) := by
  have h1 := blockEdgeSetV_disjoint_outsideEdgeSetV H C
  have h2 := markExteriorEdges_subset_outside H C M
  exact Disjoint.mono le_rfl h2 h1

lemma blockEdgeSetV_disjoint_chainExteriorEdges (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (U : Set C)
    (i : ChainIndex (C.toSimpleGraph) U) :
    Disjoint (blockEdgeSetV H C) (chainExteriorEdges H C U i) := by
  have h1 := blockEdgeSetV_disjoint_outsideEdgeSetV H C
  have h2 := chainExteriorEdges_subset_outside H C U i
  exact Disjoint.mono le_rfl h2 h1

lemma block_vertex_incident_edge (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (hBlockTwo : 2 ≤ Nat.card C)
    (u : C) : ∃ w : C, C.toSimpleGraph.Adj u w := by
  classical
  haveI : Nontrivial C := by
    rw [← Fintype.one_lt_card_iff_nontrivial]
    have h : 1 < Fintype.card C := by
      have h' : 1 < Nat.card C := by omega
      simpa [Nat.card_eq_fintype_card] using h'
    exact h
  have hconn : C.toSimpleGraph.Connected :=
    SimpleGraph.ConnectedComponent.connected_toSimpleGraph C
  have hpos : 0 < C.toSimpleGraph.degree u :=
    hconn.preconnected.degree_pos_of_nontrivial u
  exact (SimpleGraph.degree_pos_iff_exists_adj C.toSimpleGraph u).mp hpos

lemma fullBlockSubgraph_le_largeBlockJ_none (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) (U : Set C)
    (hBlockTwo : 2 ≤ Nat.card C) :
    fullBlockSubgraph H C ≤ (largeBlockJ H C M U none).sub := by
  classical
  constructor
  · intro x hx
    rcases hx with ⟨u, -, rfl⟩
    obtain ⟨w, huw⟩ := block_vertex_incident_edge H C hBlockTwo u
    have heBlock : s(u.1.1, w.1.1) ∈ blockEdgeSetV H C := by
      refine ⟨s(u, w), ?_, ?_⟩
      · exact (SimpleGraph.mem_edgeSet (G := C.toSimpleGraph) (v := u) (w := w)).mpr huw
      · simp
    have heH : s(u.1.1, w.1.1) ∈ H.sub.edgeSet :=
      blockEdgeSetV_subset_H H C heBlock
    have heNotMark : s(u.1.1, w.1.1) ∉ markExteriorEdges H C M :=
      (Set.disjoint_left.mp (blockEdgeSetV_disjoint_markExteriorEdges H C M)) heBlock
    change ∃ e ∈ H.sub.edgeSet \ markExteriorEdges H C M, u.1.1 ∈ e
    exact ⟨s(u.1.1, w.1.1), ⟨heH, heNotMark⟩, Sym2.mem_mk_left _ _⟩
  · intro x y hxy
    rcases hxy with ⟨u, w, hxu, hyw, huw⟩
    have hxu' : (u.1.1 : V) = x := hxu
    have hyw' : (w.1.1 : V) = y := hyw
    have heBlock : s(x, y) ∈ blockEdgeSetV H C := by
      refine ⟨s(u, w), ?_, ?_⟩
      · exact (SimpleGraph.mem_edgeSet (G := C.toSimpleGraph) (v := u) (w := w)).mpr huw
      · rw [Sym2.map_mk, hxu', hyw']
    have heH : s(x, y) ∈ H.sub.edgeSet :=
      blockEdgeSetV_subset_H H C heBlock
    have heNotMark : s(x, y) ∉ markExteriorEdges H C M :=
      (Set.disjoint_left.mp (blockEdgeSetV_disjoint_markExteriorEdges H C M)) heBlock
    change s(x, y) ∈ H.sub.edgeSet \ markExteriorEdges H C M
    exact ⟨heH, heNotMark⟩

lemma exteriorEdgeSet_subset_H (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (v : C) :
    exteriorEdgeSet H C v ⊆ H.sub.edgeSet := by
  intro e he
  exact exteriorEdgeSetOfComponent_subset H C _ he

lemma exteriorEdgeSet_disjoint_markExteriorEdges
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) {v : C} (hv : v ∉ M) :
    Disjoint (exteriorEdgeSet (H : StampedSubgraph G S) C v)
      (markExteriorEdges (H : StampedSubgraph G S) C M) := by
  classical
  rw [Set.disjoint_left]
  intro e hev heM
  rw [markExteriorEdges, Set.mem_iUnion] at heM
  rcases heM with ⟨w, hw⟩
  have hvw : v ≠ w.1 := by
    intro h
    exact hv (by rw [h]; exact w.2)
  exact (Set.disjoint_left.mp (exteriorEdgeSet_disjoint H C hvw)) hev hw

lemma mem_largeBlockJ_none_verts_iff (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) (U : Set C) {x : V} :
    x ∈ (largeBlockJ H C M U none).sub.verts ↔
      ∃ e ∈ H.sub.edgeSet \ markExteriorEdges H C M, x ∈ e := by
  rfl

lemma exteriorSubgraph_le_largeBlockJ_none
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (hBlockTwo : 2 ≤ Nat.card C) {v : C} (hv : v ∉ M) :
    exteriorSubgraph (H : StampedSubgraph G S) C v ≤
      (largeBlockJ (H : StampedSubgraph G S) C M U none).sub := by
  classical
  constructor
  · intro x hx
    rcases exteriorSubgraph_verts_root_or_incident (H : StampedSubgraph G S) C v hx with
      hroot | ⟨e, he, hxe⟩
    · subst x
      have hxblock : v.1.1 ∈ (fullBlockSubgraph (H : StampedSubgraph G S) C).verts := by
        refine ⟨v, ?_, rfl⟩
        simp
      exact (fullBlockSubgraph_le_largeBlockJ_none (H : StampedSubgraph G S) C M U hBlockTwo).1 hxblock
    · have heExt : e ∈ exteriorEdgeSet (H : StampedSubgraph G S) C v := by
        have h := he
        rw [exteriorSubgraph_edgeSet] at h
        exact h
      have heH : e ∈ (H : StampedSubgraph G S).sub.edgeSet :=
        exteriorEdgeSet_subset_H (H : StampedSubgraph G S) C v heExt
      have heNotMark : e ∉ markExteriorEdges (H : StampedSubgraph G S) C M :=
        (Set.disjoint_left.mp
          (exteriorEdgeSet_disjoint_markExteriorEdges H C M hv)) heExt
      rw [mem_largeBlockJ_none_verts_iff]
      exact ⟨e, ⟨heH, heNotMark⟩, hxe⟩
  · intro x y hxy
    have he : s(x, y) ∈ (exteriorSubgraph (H : StampedSubgraph G S) C v).edgeSet :=
      (SimpleGraph.Subgraph.mem_edgeSet).mpr hxy
    have heExt : s(x, y) ∈ exteriorEdgeSet (H : StampedSubgraph G S) C v := by
      have h := he
      rw [exteriorSubgraph_edgeSet] at h
      exact h
    have heH : s(x, y) ∈ (H : StampedSubgraph G S).sub.edgeSet :=
      exteriorEdgeSet_subset_H (H : StampedSubgraph G S) C v heExt
    have heNotMark : s(x, y) ∉ markExteriorEdges (H : StampedSubgraph G S) C M :=
      (Set.disjoint_left.mp
        (exteriorEdgeSet_disjoint_markExteriorEdges H C M hv)) heExt
    change s(x, y) ∈ (H : StampedSubgraph G S).sub.edgeSet \
      markExteriorEdges (H : StampedSubgraph G S) C M
    exact ⟨heH, heNotMark⟩




lemma largeBlockJ_none_cover
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    {x : V} (hx : x ∈ (largeBlockJ (H : StampedSubgraph G S) C M U none).sub.verts) :
    x ∈ (fullBlockSubgraph (H : StampedSubgraph G S) C).verts ∨
      ∃ v : C, v ∉ M ∧
        x ∈ (exteriorSubgraph (H : StampedSubgraph G S) C v).verts := by
  classical
  rw [mem_largeBlockJ_none_verts_iff] at hx
  rcases hx with ⟨e, he, hxe⟩
  rcases he with ⟨heH, heNotMark⟩
  have hsplit := blockEdgeSetV_union_outsideEdgeSetV (H : StampedSubgraph G S) C
  rw [hsplit] at heH
  rcases heH with heBlock | heOutside
  · rcases heBlock with ⟨e0, he0, he0eq⟩
    have hxmem : x ∈ Sym2.map (fun u : C => (u.1.1 : V)) e0 := by
      have hxe' := hxe
      rw [← he0eq] at hxe'
      exact hxe'
    obtain ⟨u, -, hux⟩ := Sym2.mem_map.mp hxmem
    refine Or.inl ⟨u, ?_, hux⟩
    simp
  · have houtside := outsideEdgeSetV_eq_mark_union_chain H C M U hU
    rw [houtside] at heOutside
    rcases heOutside with hmark | hchain
    · exact (heNotMark hmark).elim
    · rw [chainExteriorEdges_iUnion] at hchain
      rw [Set.mem_iUnion] at hchain
      rcases hchain with ⟨v, hv⟩
      have hvnotM : v.1 ∉ M := by
        have hUmem : v.1 ∈ U := v.2
        simpa [hU] using hUmem
      have heExt : e ∈ exteriorEdgeSet (H : StampedSubgraph G S) C v.1 := hv
      have heSub : e ∈ (exteriorSubgraph (H : StampedSubgraph G S) C v.1).edgeSet := by
        rw [exteriorSubgraph_edgeSet]
        exact heExt
      have hxverts : x ∈ (exteriorSubgraph (H : StampedSubgraph G S) C v.1).verts :=
        SimpleGraph.Subgraph.mem_verts_of_mem_edge heSub hxe
      exact Or.inr ⟨v.1, hvnotM, hxverts⟩

lemma largeBlockJ_none_connected
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (hBlockTwo : 2 ≤ Nat.card C) :
    (largeBlockJ (H : StampedSubgraph G S) C M U none).sub.Connected := by
  classical
  let K := (largeBlockJ (H : StampedSubgraph G S) C M U none).sub
  let K0 := fullBlockSubgraph (H : StampedSubgraph G S) C
  have hK0conn : K0.Connected := fullBlockSubgraph_connected (H : StampedSubgraph G S) C
  have hK0le : K0 ≤ K :=
    fullBlockSubgraph_le_largeBlockJ_none (H : StampedSubgraph G S) C M U hBlockTwo
  let Sset : Set C := {v : C | v ∉ M}
  let root : C → V := fun v => (v.1.1 : V)
  let E : C → G.Subgraph := fun v => exteriorSubgraph (H : StampedSubgraph G S) C v
  have hE_le : ∀ v ∈ Sset, E v ≤ K := by
    intro v hv
    exact exteriorSubgraph_le_largeBlockJ_none H C M U hU hBlockTwo hv
  have hE_conn : ∀ v ∈ Sset, (E v).Connected := by
    intro v hv
    exact exteriorSubgraph_connected (H : StampedSubgraph G S) C v
  have hroot : ∀ v ∈ Sset, root v ∈ (E v).verts ∧ root v ∈ K0.verts := by
    intro v hv
    constructor
    · exact exteriorSubgraph_self_mem_verts (H : StampedSubgraph G S) C v
    · refine ⟨v, ?_, rfl⟩
      simp
  have hcover : ∀ x ∈ K.verts, x ∈ K0.verts ∨ ∃ v ∈ Sset, x ∈ (E v).verts := by
    intro x hx
    rcases largeBlockJ_none_cover H C M U hU hx with hx0 | ⟨v, hvnotM, hvx⟩
    · exact Or.inl hx0
    · exact Or.inr ⟨v, hvnotM, hvx⟩
  exact subgraph_connected_of_cover_connected K K0 hK0conn hK0le
    Sset root E hE_le hE_conn hroot hcover

lemma exteriorSubgraph_le_of (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (v : C) (K : G.Subgraph)
    (hroot : v.1.1 ∈ K.verts)
    (hedge : exteriorEdgeSet H C v ⊆ K.edgeSet) :
    exteriorSubgraph H C v ≤ K := by
  classical
  constructor
  · intro x hx
    rcases exteriorSubgraph_verts_root_or_incident H C v hx with hroot' | ⟨e, he, hxe⟩
    · rw [hroot']
      exact hroot
    · have heExt : e ∈ exteriorEdgeSet H C v := by
        have h := he
        rw [exteriorSubgraph_edgeSet] at h
        exact h
      have heK : e ∈ K.edgeSet := hedge heExt
      exact SimpleGraph.Subgraph.mem_verts_of_mem_edge heK hxe
  · intro x y hxy
    have he : s(x, y) ∈ (exteriorSubgraph H C v).edgeSet :=
      (SimpleGraph.Subgraph.mem_edgeSet).mpr hxy
    have heExt : s(x, y) ∈ exteriorEdgeSet H C v := by
      have h := he
      rw [exteriorSubgraph_edgeSet] at h
      exact h
    have heK : s(x, y) ∈ K.edgeSet := hedge heExt
    exact (SimpleGraph.Subgraph.mem_edgeSet).mp heK

lemma exteriorEdgeSet_disjoint_iUnion (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    {v : C} (Sset : Set C) (hv : v ∉ Sset) :
    Disjoint (exteriorEdgeSet (H : StampedSubgraph G S) C v)
      (Set.iUnion (fun w : {w : C // w ∈ Sset} =>
        exteriorEdgeSet (H : StampedSubgraph G S) C w.1)) := by
  classical
  rw [Set.disjoint_left]
  intro e hev heS
  rw [Set.mem_iUnion] at heS
  rcases heS with ⟨w, hw⟩
  have hne : v ≠ w.1 := by
    intro h
    exact hv (by rw [h]; exact w.2)
  exact (Set.disjoint_left.mp (exteriorEdgeSet_disjoint H C hne)) hev hw

lemma exteriorEdgeSet_disjoint_blockChainEdgesV (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (U : Set C) (v : C)
    (i : ChainIndex (C.toSimpleGraph) U) :
    Disjoint (exteriorEdgeSet H C v) (blockChainEdgesV H C U i) := by
  have h1 := exteriorEdgeSet_subset_outside H C v
  have h2 := blockChainEdgesV_subset H C U i
  have h3 := (blockEdgeSetV_disjoint_outsideEdgeSetV H C).symm
  exact Disjoint.mono h1 h2 h3

noncomputable def chainBaseEdge {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) (eM : (G.induce Uᶜ).edgeSet) : Sym2 α :=
  Sym2.map (fun x : {x // x ∈ Uᶜ} => x.1) eM.1

lemma chainBaseEdge_mem {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) (eM : (G.induce Uᶜ).edgeSet) :
    chainBaseEdge G U eM ∈ G.edgeSet := by
  classical
  have himg := image_induce_edgeSet_eq_edgesWithin G Uᶜ
  have hmem : chainBaseEdge G U eM ∈
      Sym2.map (fun x : {x // x ∈ Uᶜ} => x.1) '' (G.induce Uᶜ).edgeSet :=
    ⟨eM.1, eM.2, rfl⟩
  rw [himg] at hmem
  exact hmem.1

lemma chainEdges_inr {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) (eM : (G.induce Uᶜ).edgeSet) :
    chainEdges G U (Sum.inr eM) = {chainBaseEdge G U eM} := rfl

lemma chainExteriorEdges_inr (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (U : Set C)
    (eM : ((C.toSimpleGraph).induce Uᶜ).edgeSet) :
    chainExteriorEdges H C U (Sum.inr eM) = ∅ := by
  simp [chainExteriorEdges, chainInteriorVertices]

lemma deleteEdgeBlockSubgraph_edgeSet (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (e : Sym2 C) :
    (deleteEdgeBlockSubgraph H C e).edgeSet =
      blockEdgeSetV H C \
        {Sym2.map (fun v : C => (v.1.1 : V)) e} := by
  classical
  rw [deleteEdgeBlockSubgraph, graphImageSubgraph_edgeSet]
  rw [SimpleGraph.edgeSet_deleteEdges]
  rw [Set.image_diff (Sym2.map.injective (blockVertexMap_injective H C))]
  rw [Set.image_singleton]
  rfl

lemma mem_largeBlockJ_verts_iff (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) (U : Set C)
    (i : Option (ChainIndex (C.toSimpleGraph) U)) {x : V} :
    x ∈ (largeBlockJ H C M U i).sub.verts ↔
      ∃ e ∈ H.sub.edgeSet \ largeBlockCoordEdges H C M U i, x ∈ e := by
  rfl

lemma largeBlockCoordEdges_some_inr (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) (U : Set C)
    (eM : ((C.toSimpleGraph).induce Uᶜ).edgeSet) :
    largeBlockCoordEdges H C M U (some (Sum.inr eM)) =
      {Sym2.map (fun v : C => (v.1.1 : V))
        (chainBaseEdge (C.toSimpleGraph) U eM)} := by
  classical
  simp [largeBlockCoordEdges, chainCoordEdges, blockChainEdgesV, chainEdges_inr,
    chainExteriorEdges_inr]

lemma vertex_incident_of_connected_two {X : Type*} [Fintype X] [DecidableEq X]
    (B : SimpleGraph X) (hBconn : B.Connected) (hTwo : 2 ≤ Nat.card X) (u : X) :
    ∃ w, B.Adj u w := by
  classical
  haveI : Nontrivial X := by
    rw [← Fintype.one_lt_card_iff_nontrivial]
    have h' : 1 < Nat.card X := by omega
    simpa [Nat.card_eq_fintype_card] using h'
  have hpos : 0 < B.degree u := hBconn.preconnected.degree_pos_of_nontrivial u
  exact (SimpleGraph.degree_pos_iff_exists_adj B u).mp hpos

lemma largeBlockJ_some_inr_cover
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C)
    (eM : ((C.toSimpleGraph).induce Uᶜ).edgeSet)
    {x : V}
    (hx : x ∈ (largeBlockJ (H : StampedSubgraph G S) C M U
      (some (Sum.inr eM))).sub.verts) :
    x ∈ (deleteEdgeBlockSubgraph (H : StampedSubgraph G S) C
          (chainBaseEdge (C.toSimpleGraph) U eM)).verts ∨
      ∃ v : C, x ∈ (exteriorSubgraph (H : StampedSubgraph G S) C v).verts := by
  classical
  rw [mem_largeBlockJ_verts_iff] at hx
  rcases hx with ⟨e, he, hxe⟩
  rcases he with ⟨heH, heCoord⟩
  have hcoord : largeBlockCoordEdges (H : StampedSubgraph G S) C M U
      (some (Sum.inr eM)) =
      {Sym2.map (fun v : C => (v.1.1 : V))
        (chainBaseEdge (C.toSimpleGraph) U eM)} :=
    largeBlockCoordEdges_some_inr (H : StampedSubgraph G S) C M U eM
  rw [hcoord] at heCoord
  have hsplit := blockEdgeSetV_union_outsideEdgeSetV (H : StampedSubgraph G S) C
  rw [hsplit] at heH
  rcases heH with heBlock | heOutside
  · left
    have heDel : e ∈ (deleteEdgeBlockSubgraph (H : StampedSubgraph G S) C
        (chainBaseEdge (C.toSimpleGraph) U eM)).edgeSet := by
      rw [deleteEdgeBlockSubgraph_edgeSet]
      exact ⟨heBlock, heCoord⟩
    exact SimpleGraph.Subgraph.mem_verts_of_mem_edge heDel hxe
  · right
    have hout := exteriorEdgeSet_iUnion H C
    rw [← hout] at heOutside
    rw [Set.mem_iUnion] at heOutside
    rcases heOutside with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    have heSub : e ∈ (exteriorSubgraph (H : StampedSubgraph G S) C v).edgeSet := by
      rw [exteriorSubgraph_edgeSet]
      exact hv
    exact SimpleGraph.Subgraph.mem_verts_of_mem_edge heSub hxe

lemma largeBlockJ_some_inr_connected
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C)
    (eM : ((C.toSimpleGraph).induce Uᶜ).edgeSet)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    (largeBlockJ (H : StampedSubgraph G S) C M U
      (some (Sum.inr eM))).sub.Connected := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let eC := chainBaseEdge (C.toSimpleGraph) U eM
  let K := (largeBlockJ Ssub C M U (some (Sum.inr eM))).sub
  let K0 := deleteEdgeBlockSubgraph Ssub C eC
  have hBlockTwo : 2 ≤ Nat.card C :=
    two_le_natCard_of_edgeSet_nonempty C.toSimpleGraph hEdge
  have heC : eC ∈ C.toSimpleGraph.edgeSet := chainBaseEdge_mem (C.toSimpleGraph) U eM
  have hdelconn : (C.toSimpleGraph.deleteEdges {eC}).Connected :=
    block_delete_edge_connected C.toSimpleGraph hGconn hnoBridge heC
  have hK0conn : K0.Connected := by
    exact graphImageSubgraph_connected (C.toSimpleGraph.deleteEdges {eC})
      (fun u : C => (u.1.1 : V))
      (by
        intro u w huw
        have huw' : C.toSimpleGraph.Adj u w := (SimpleGraph.deleteEdges_adj.mp huw).1
        exact blockAdj_of_toSimpleGraph_adj Ssub C huw')
      hdelconn
  have hcoord : largeBlockCoordEdges Ssub C M U (some (Sum.inr eM)) =
      {Sym2.map (fun v : C => (v.1.1 : V)) eC} :=
    largeBlockCoordEdges_some_inr Ssub C M U eM
  have hK0edge : K0.edgeSet ⊆ K.edgeSet := by
    intro e he
    rw [largeBlockJ_edgeSet]
    rw [hcoord]
    rw [deleteEdgeBlockSubgraph_edgeSet] at he
    rcases he with ⟨heBlock, heNe⟩
    exact ⟨blockEdgeSetV_subset_H Ssub C heBlock, heNe⟩
  have hK0vert : K0.verts ⊆ K.verts := by
    intro x hx
    rcases hx with ⟨u, -, rfl⟩
    obtain ⟨w, huw⟩ := vertex_incident_of_connected_two
      (C.toSimpleGraph.deleteEdges {eC}) hdelconn hBlockTwo u
    have heK0 : s(u.1.1, w.1.1) ∈ K0.edgeSet := by
      change s(u.1.1, w.1.1) ∈ (deleteEdgeBlockSubgraph Ssub C eC).edgeSet
      rw [deleteEdgeBlockSubgraph, graphImageSubgraph_edgeSet]
      refine ⟨s(u, w), ?_, ?_⟩
      · exact (SimpleGraph.mem_edgeSet
          (G := C.toSimpleGraph.deleteEdges {eC}) (v := u) (w := w)).mpr huw
      · simp
    have heK : s(u.1.1, w.1.1) ∈ K.edgeSet := hK0edge heK0
    exact SimpleGraph.Subgraph.mem_verts_of_mem_edge heK (Sym2.mem_mk_left _ _)
  have hK0le : K0 ≤ K := by
    refine ⟨hK0vert, ?_⟩
    intro x y hxy
    have heK0 : s(x, y) ∈ K0.edgeSet := (SimpleGraph.Subgraph.mem_edgeSet).mpr hxy
    exact (SimpleGraph.Subgraph.mem_edgeSet).mp (hK0edge heK0)
  let Sset : Set C := Set.univ
  let root : C → V := fun v => (v.1.1 : V)
  let E : C → G.Subgraph := fun v => exteriorSubgraph Ssub C v
  have hE_le : ∀ v ∈ Sset, E v ≤ K := by
    intro v hv
    apply exteriorSubgraph_le_of Ssub C v K
    · exact hK0le.1 ⟨v, by simp, rfl⟩
    · intro e he
      rw [largeBlockJ_edgeSet]
      rw [hcoord]
      refine ⟨exteriorEdgeSet_subset_H Ssub C v he, ?_⟩
      have hdisj := exteriorEdgeSet_disjoint_blockChainEdgesV Ssub C U v (Sum.inr eM)
      have hnot : e ∉ blockChainEdgesV Ssub C U (Sum.inr eM) :=
        (Set.disjoint_left.mp hdisj) he
      have hblockChain : blockChainEdgesV Ssub C U (Sum.inr eM) =
          {Sym2.map (fun v : C => (v.1.1 : V)) eC} := by
        simp [blockChainEdgesV, chainEdges_inr, eC]
        rfl
      simpa [hblockChain] using hnot
  have hE_conn : ∀ v ∈ Sset, (E v).Connected := by
    intro v hv
    exact exteriorSubgraph_connected Ssub C v
  have hroot : ∀ v ∈ Sset, root v ∈ (E v).verts ∧ root v ∈ K0.verts := by
    intro v hv
    constructor
    · exact exteriorSubgraph_self_mem_verts Ssub C v
    · exact ⟨v, by simp, rfl⟩
  have hcover : ∀ x ∈ K.verts, x ∈ K0.verts ∨ ∃ v ∈ Sset, x ∈ (E v).verts := by
    intro x hx
    rcases largeBlockJ_some_inr_cover H C M U eM hx with hx0 | ⟨v, hvx⟩
    · exact Or.inl hx0
    · exact Or.inr ⟨v, trivial, hvx⟩
  exact subgraph_connected_of_cover_connected K K0 hK0conn hK0le
    Sset root E hE_le hE_conn hroot hcover

lemma sym2_mem_out_iff {α : Type*} (e : Sym2 α) (x : α) :
    x ∈ e ↔ x = e.out.1 ∨ x = e.out.2 := by
  have he : s(e.out.1, e.out.2) = e := Quot.out_eq (r := Sym2.Rel α) e
  constructor
  · intro hx
    have hx' : x ∈ s(e.out.1, e.out.2) := by
      rwa [he]
    exact Sym2.mem_iff.mp hx'
  · intro h
    rcases h with h | h
    · rw [h]
      exact Sym2.out_fst_mem e
    · rw [h]
      exact Sym2.out_snd_mem e

noncomputable def componentComplementSet {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) (K : (G.induce U).ConnectedComponent) : Set α :=
  {v : α | v ∉ componentVertices G U K}

lemma not_mem_chainEdges_inl_of_endpoints_not_mem {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) (K : (G.induce U).ConnectedComponent)
    {e : Sym2 α} (he : e ∈ G.edgeSet)
    (hout : ∀ x ∈ e, x ∉ componentVertices G U K) :
    e ∉ chainEdges G U (Sum.inl K) := by
  intro hmem
  rcases hmem with ⟨he', hdisj⟩
  rcases hdisj with h1 | h2
  · exact hout e.out.1 (Sym2.out_fst_mem e) h1
  · exact hout e.out.2 (Sym2.out_snd_mem e) h2

lemma inducedBlockSubgraph_disjoint_blockChainEdgesV_inl
    (H : StampedSubgraph G S) (C : (blockGraph H).ConnectedComponent)
    (U : Set C) (K : ((C.toSimpleGraph).induce U).ConnectedComponent) :
    Disjoint
      (inducedBlockSubgraph H C (componentComplementSet (C.toSimpleGraph) U K)).edgeSet
      (blockChainEdgesV H C U (Sum.inl K)) := by
  classical
  rw [Set.disjoint_left]
  intro e heK0 heChain
  rw [inducedBlockSubgraph, graphImageSubgraph_edgeSet] at heK0
  rcases heK0 with ⟨eS, heS, hmap⟩
  let Sset : Set C := componentComplementSet (C.toSimpleGraph) U K
  induction eS using Sym2.ind with
  | _ u w =>
      have hAdjS : (C.toSimpleGraph.induce Sset).Adj u w :=
        (SimpleGraph.mem_edgeSet (G := C.toSimpleGraph.induce Sset)).mp (by simpa [Sset] using heS)
      have hAdjC : C.toSimpleGraph.Adj u.1 w.1 := (SimpleGraph.induce_adj).mp hAdjS
      let eC : Sym2 C := s(u.1, w.1)
      have hCedge : eC ∈ C.toSimpleGraph.edgeSet :=
        (SimpleGraph.mem_edgeSet (G := C.toSimpleGraph)).mpr hAdjC
      have hu : u.1 ∉ componentVertices (C.toSimpleGraph) U K := by
        simpa [Sset, componentComplementSet] using u.2
      have hw : w.1 ∉ componentVertices (C.toSimpleGraph) U K := by
        simpa [Sset, componentComplementSet] using w.2
      have hout : ∀ x ∈ eC, x ∉ componentVertices (C.toSimpleGraph) U K := by
        intro x hx
        have hx' : x = u.1 ∨ x = w.1 := by
          have hmem : x ∈ (s(u.1, w.1) : Sym2 C) := by simpa [eC] using hx
          exact Sym2.mem_iff.mp hmem
        rcases hx' with h | h
        · rw [h]; exact hu
        · rw [h]; exact hw
      have hCnotChain : eC ∉ chainEdges (C.toSimpleGraph) U (Sum.inl K) :=
        not_mem_chainEdges_inl_of_endpoints_not_mem (C.toSimpleGraph) U K hCedge hout
      rcases heChain with ⟨e0, he0Chain, hmap0⟩
      have heCmap : Sym2.map (fun v : C => (v.1.1 : V)) eC = e := by
        rw [← hmap]
        simp [eC]
      have he0eq : e0 = eC := by
        apply Sym2.map.injective (blockVertexMap_injective H C)
        rw [hmap0, heCmap]
      have : eC ∈ chainEdges (C.toSimpleGraph) U (Sum.inl K) := by
        simpa [he0eq] using he0Chain
      exact hCnotChain this

lemma blockEdge_mem_inducedBlockSubgraph_inl
    (H : StampedSubgraph G S) (C : (blockGraph H).ConnectedComponent)
    (U : Set C) (K : ((C.toSimpleGraph).induce U).ConnectedComponent)
    {e : Sym2 V}
    (heBlock : e ∈ blockEdgeSetV H C)
    (heNotChain : e ∉ blockChainEdgesV H C U (Sum.inl K)) :
    e ∈ (inducedBlockSubgraph H C
      (componentComplementSet (C.toSimpleGraph) U K)).edgeSet := by
  classical
  rcases heBlock with ⟨eC, heCedge, hmap⟩
  have hCnotChain : eC ∉ chainEdges (C.toSimpleGraph) U (Sum.inl K) := by
    intro hC
    apply heNotChain
    rw [blockChainEdgesV]
    exact ⟨eC, hC, hmap⟩
  have hout : ∀ x ∈ eC, x ∉ componentVertices (C.toSimpleGraph) U K := by
    intro x hx
    intro hxS
    apply hCnotChain
    have hxout : x = eC.out.1 ∨ x = eC.out.2 := (sym2_mem_out_iff eC x).mp hx
    refine ⟨heCedge, ?_⟩
    rcases hxout with h | h
    · left
      rw [← h]
      exact hxS
    · right
      rw [← h]
      exact hxS
  induction eC using Sym2.ind with
  | _ u v =>
      have hCadj : C.toSimpleGraph.Adj u v :=
        (SimpleGraph.mem_edgeSet (G := C.toSimpleGraph)).mp heCedge
      have hu : u ∉ componentVertices (C.toSimpleGraph) U K := by
        apply hout u
        exact Sym2.mem_mk_left u v
      have hv : v ∉ componentVertices (C.toSimpleGraph) U K := by
        apply hout v
        exact Sym2.mem_mk_right u v
      let uS : componentComplementSet (C.toSimpleGraph) U K := ⟨u, hu⟩
      let vS : componentComplementSet (C.toSimpleGraph) U K := ⟨v, hv⟩
      rw [inducedBlockSubgraph, graphImageSubgraph_edgeSet]
      refine ⟨s(uS, vS), ?_, ?_⟩
      · have hAdjS : (C.toSimpleGraph.induce
            (componentComplementSet (C.toSimpleGraph) U K)).Adj uS vS :=
          (SimpleGraph.induce_adj).mpr hCadj
        exact (SimpleGraph.mem_edgeSet (G := C.toSimpleGraph.induce (componentComplementSet (C.toSimpleGraph) U K))).mpr hAdjS
      · dsimp [uS, vS]
        simpa [Sym2.map_mk] using hmap

lemma two_le_natCard_of_finset_subset {C : Type*} [Fintype C] [DecidableEq C]
    (M : Finset C) (Sset : Set C) (hMsub : (M : Set C) ⊆ Sset)
    (hMcard : 2 ≤ M.card) : 2 ≤ Nat.card Sset := by
  classical
  have h1 : (M : Set C).ncard ≤ Sset.ncard := Set.ncard_le_ncard hMsub
  rw [Set.ncard_coe_finset] at h1
  rw [← Nat.card_coe_set_eq] at h1
  omega

lemma largeBlockCoordEdges_some_inl (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) (U : Set C)
    (K : ((C.toSimpleGraph).induce U).ConnectedComponent) :
    largeBlockCoordEdges H C M U (some (Sum.inl K)) =
      blockChainEdgesV H C U (Sum.inl K) ∪ chainExteriorEdges H C U (Sum.inl K) := by
  rfl

lemma inducedBlockSubgraph_edgeSet_subset_blockEdgeSetV (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (Sset : Set C) :
    (inducedBlockSubgraph H C Sset).edgeSet ⊆ blockEdgeSetV H C := by
  classical
  intro e he
  rw [inducedBlockSubgraph, graphImageSubgraph_edgeSet] at he
  rcases he with ⟨eS, heS, hmap⟩
  let eC := Sym2.map (fun u : Sset => (u.1 : C)) eS
  have hCimg : eC ∈ Sym2.map (fun u : Sset => (u.1 : C)) ''
      (C.toSimpleGraph.induce Sset).edgeSet := ⟨eS, heS, rfl⟩
  rw [image_induce_edgeSet_eq_edgesWithin (C.toSimpleGraph) Sset] at hCimg
  refine ⟨eC, hCimg.1, ?_⟩
  calc
    Sym2.map (fun v : C => (v.1.1 : V)) eC
        = Sym2.map (fun v : C => (v.1.1 : V))
            (Sym2.map (fun u : Sset => (u.1 : C)) eS) := rfl
    _ = Sym2.map (fun u : Sset => (u.1.1 : V)) eS := by
      rw [Sym2.map_map]
      rfl
    _ = e := hmap

lemma inducedBlockSubgraph_disjoint_chainExteriorEdges (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (Sset : Set C) (U : Set C)
    (i : ChainIndex (C.toSimpleGraph) U) :
    Disjoint (inducedBlockSubgraph H C Sset).edgeSet (chainExteriorEdges H C U i) := by
  have h1 := inducedBlockSubgraph_edgeSet_subset_blockEdgeSetV H C Sset
  have h2 := blockEdgeSetV_disjoint_chainExteriorEdges H C U i
  exact Disjoint.mono h1 le_rfl h2

lemma mem_chainExteriorEdges_inl_iff (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (U : Set C)
    (K : ((C.toSimpleGraph).induce U).ConnectedComponent) {e : Sym2 V} :
    e ∈ chainExteriorEdges H C U (Sum.inl K) ↔
      ∃ v : C, v ∈ componentVertices (C.toSimpleGraph) U K ∧
        e ∈ exteriorEdgeSet H C v := by
  classical
  constructor
  · intro he
    rw [chainExteriorEdges, Set.mem_iUnion] at he
    rcases he with ⟨v, hv⟩
    refine ⟨v.1, ?_, hv⟩
    simpa [chainInteriorVertices] using v.2
  · rintro ⟨v, hv, he⟩
    rw [chainExteriorEdges, Set.mem_iUnion]
    refine ⟨⟨v, ?_⟩, he⟩
    simpa [chainInteriorVertices] using hv

lemma largeBlockJ_some_inl_cover
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (K : ((C.toSimpleGraph).induce U).ConnectedComponent)
    {x : V}
    (hx : x ∈ (largeBlockJ (H : StampedSubgraph G S) C M U
      (some (Sum.inl K))).sub.verts) :
    x ∈ (inducedBlockSubgraph (H : StampedSubgraph G S) C
          (componentComplementSet (C.toSimpleGraph) U K)).verts ∨
      ∃ v : C, v ∈ componentComplementSet (C.toSimpleGraph) U K ∧
        x ∈ (exteriorSubgraph (H : StampedSubgraph G S) C v).verts := by
  classical
  rw [mem_largeBlockJ_verts_iff] at hx
  rcases hx with ⟨e, he, hxe⟩
  rcases he with ⟨heH, heCoord⟩
  have hcoord : largeBlockCoordEdges (H : StampedSubgraph G S) C M U
      (some (Sum.inl K)) =
      blockChainEdgesV (H : StampedSubgraph G S) C U (Sum.inl K) ∪
        chainExteriorEdges (H : StampedSubgraph G S) C U (Sum.inl K) :=
    largeBlockCoordEdges_some_inl (H : StampedSubgraph G S) C M U K
  rw [hcoord] at heCoord
  have hnotBlock : e ∉ blockChainEdgesV (H : StampedSubgraph G S) C U (Sum.inl K) := by
    intro h
    exact heCoord (Set.mem_union_left _ h)
  have hnotExt : e ∉ chainExteriorEdges (H : StampedSubgraph G S) C U (Sum.inl K) := by
    intro h
    exact heCoord (Set.mem_union_right _ h)
  have hsplit := blockEdgeSetV_union_outsideEdgeSetV (H : StampedSubgraph G S) C
  rw [hsplit] at heH
  rcases heH with heBlock | heOutside
  · left
    have heK0 : e ∈ (inducedBlockSubgraph (H : StampedSubgraph G S) C
        (componentComplementSet (C.toSimpleGraph) U K)).edgeSet :=
      blockEdge_mem_inducedBlockSubgraph_inl (H : StampedSubgraph G S) C U K heBlock hnotBlock
    exact SimpleGraph.Subgraph.mem_verts_of_mem_edge heK0 hxe
  · right
    have hout := exteriorEdgeSet_iUnion H C
    rw [← hout] at heOutside
    rw [Set.mem_iUnion] at heOutside
    rcases heOutside with ⟨v, hv⟩
    have hv_not : v ∉ componentVertices (C.toSimpleGraph) U K := by
      intro hvS
      apply hnotExt
      rw [mem_chainExteriorEdges_inl_iff]
      exact ⟨v, hvS, hv⟩
    refine ⟨v, ?_, ?_⟩
    · simpa [componentComplementSet] using hv_not
    · have heSub : e ∈ (exteriorSubgraph (H : StampedSubgraph G S) C v).edgeSet := by
        rw [exteriorSubgraph_edgeSet]
        exact hv
      exact SimpleGraph.Subgraph.mem_verts_of_mem_edge heSub hxe

lemma largeBlockJ_some_inl_connected
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (K : ((C.toSimpleGraph).induce U).ConnectedComponent)
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2) :
    (largeBlockJ (H : StampedSubgraph G S) C M U
      (some (Sum.inl K))).sub.Connected := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let Sset : Set C := componentComplementSet (C.toSimpleGraph) U K
  let J := (largeBlockJ Ssub C M U (some (Sum.inl K))).sub
  let K0 := inducedBlockSubgraph Ssub C Sset
  have hMnonempty : M.Nonempty := Finset.card_pos.mp (by omega : 0 < M.card)
  have hMsub : (M : Set C) ⊆ Sset := by
    intro m hm
    show m ∉ componentVertices (C.toSimpleGraph) U K
    intro hmS
    have hmU : m ∈ U := componentVertices_subset (C.toSimpleGraph) U K hmS
    have hmnotU : m ∉ U := by
      rw [hU]
      simpa using hm
    exact hmnotU hmU
  have hTwoS : 2 ≤ Nat.card Sset :=
    two_le_natCard_of_finset_subset M Sset hMsub hMcard
  have hSconn : (C.toSimpleGraph.induce Sset).Connected := by
    change (C.toSimpleGraph.induce (componentVertices (C.toSimpleGraph) U K)ᶜ).Connected
    exact chain_component_complement_connected (C.toSimpleGraph) M U hU
      hMnonempty hGconn hnoBridge hdeg K
  have hK0conn : K0.Connected := by
    exact graphImageSubgraph_connected (C.toSimpleGraph.induce Sset)
      (fun u : Sset => (u.1.1 : V))
      (by
        intro u w huw
        have huw' : C.toSimpleGraph.Adj u.1 w.1 := (SimpleGraph.induce_adj).mp huw
        exact blockAdj_of_toSimpleGraph_adj Ssub C huw')
      hSconn
  have hK0edge : K0.edgeSet ⊆ J.edgeSet := by
    intro e he
    change e ∈ (largeBlockJ Ssub C M U (some (Sum.inl K))).sub.edgeSet
    rw [largeBlockJ_edgeSet]
    rw [largeBlockCoordEdges_some_inl Ssub C M U K]
    have heBlock : e ∈ blockEdgeSetV Ssub C :=
      inducedBlockSubgraph_edgeSet_subset_blockEdgeSetV Ssub C Sset he
    refine ⟨blockEdgeSetV_subset_H Ssub C heBlock, ?_⟩
    intro hmem
    rw [Set.mem_union] at hmem
    rcases hmem with hBC | hExt
    · exact (Set.disjoint_left.mp
        (inducedBlockSubgraph_disjoint_blockChainEdgesV_inl Ssub C U K)) he hBC
    · exact (Set.disjoint_left.mp
        (inducedBlockSubgraph_disjoint_chainExteriorEdges Ssub C Sset U (Sum.inl K))) he hExt
  have hK0vert : K0.verts ⊆ J.verts := by
    intro x hx
    rcases hx with ⟨u, -, rfl⟩
    obtain ⟨w, huw⟩ := vertex_incident_of_connected_two
      (C.toSimpleGraph.induce Sset) hSconn hTwoS u
    have heK0 : s((u.1.1 : V), (w.1.1 : V)) ∈ K0.edgeSet := by
      change s((u.1.1 : V), (w.1.1 : V)) ∈ (inducedBlockSubgraph Ssub C Sset).edgeSet
      rw [inducedBlockSubgraph, graphImageSubgraph_edgeSet]
      refine ⟨s(u, w), ?_, ?_⟩
      · exact (SimpleGraph.mem_edgeSet (G := C.toSimpleGraph.induce Sset)).mpr huw
      · simp
    have heK : s((u.1.1 : V), (w.1.1 : V)) ∈ J.edgeSet := hK0edge heK0
    exact SimpleGraph.Subgraph.mem_verts_of_mem_edge heK (Sym2.mem_mk_left _ _)
  have hK0le : K0 ≤ J := by
    refine ⟨hK0vert, ?_⟩
    intro x y hxy
    have heK0 : s(x, y) ∈ K0.edgeSet := (SimpleGraph.Subgraph.mem_edgeSet).mpr hxy
    exact (SimpleGraph.Subgraph.mem_edgeSet).mp (hK0edge heK0)
  let root : C → V := fun v => (v.1.1 : V)
  let E : C → G.Subgraph := fun v => exteriorSubgraph Ssub C v
  have hE_le : ∀ v ∈ Sset, E v ≤ J := by
    intro v hv
    apply exteriorSubgraph_le_of Ssub C v J
    · exact hK0le.1 ⟨⟨v, hv⟩, by simp, rfl⟩
    · intro e he
      change e ∈ (largeBlockJ Ssub C M U (some (Sum.inl K))).sub.edgeSet
      rw [largeBlockJ_edgeSet]
      rw [largeBlockCoordEdges_some_inl Ssub C M U K]
      refine ⟨exteriorEdgeSet_subset_H Ssub C v he, ?_⟩
      have hv_not : v ∉ componentVertices (C.toSimpleGraph) U K := by
        simpa [Sset, componentComplementSet] using hv
      have hnotExt : e ∉ chainExteriorEdges Ssub C U (Sum.inl K) := by
        have hdisjExt := exteriorEdgeSet_disjoint_iUnion H C
          (componentVertices (C.toSimpleGraph) U K) hv_not
        have hnotUnion := (Set.disjoint_left.mp hdisjExt) he
        simpa [chainExteriorEdges, chainInteriorVertices] using hnotUnion
      intro hmem
      rw [Set.mem_union] at hmem
      rcases hmem with hBC | hExt
      · exact (Set.disjoint_left.mp
          (exteriorEdgeSet_disjoint_blockChainEdgesV Ssub C U v (Sum.inl K))) he hBC
      · exact hnotExt hExt
  have hE_conn : ∀ v ∈ Sset, (E v).Connected := by
    intro v hv
    exact exteriorSubgraph_connected Ssub C v
  have hroot : ∀ v ∈ Sset, root v ∈ (E v).verts ∧ root v ∈ K0.verts := by
    intro v hv
    constructor
    · exact exteriorSubgraph_self_mem_verts Ssub C v
    · exact ⟨⟨v, hv⟩, by simp, rfl⟩
  have hcover : ∀ x ∈ J.verts, x ∈ K0.verts ∨ ∃ v ∈ Sset, x ∈ (E v).verts := by
    intro x hx
    rcases largeBlockJ_some_inl_cover H C M U hU K hx with hx0 | ⟨v, hv, hvx⟩
    · exact Or.inl hx0
    · exact Or.inr ⟨v, hv, hvx⟩
  exact subgraph_connected_of_cover_connected J K0 hK0conn hK0le
    Sset root E hE_le hE_conn hroot hcover

lemma mem_largeBlockJEq_verts_iff (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) (U : Set C)
    (i0 i : ChainIndex (C.toSimpleGraph) U) {x : V} :
    x ∈ (largeBlockJEq H C M U i0 i).sub.verts ↔
      ∃ e ∈ H.sub.edgeSet \ largeBlockCoordEdgesEq H C M U i0 i, x ∈ e := by
  rfl

lemma largeBlockCoordEdgesEq_self_inr (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) (U : Set C)
    (eM : ((C.toSimpleGraph).induce Uᶜ).edgeSet) :
    largeBlockCoordEdgesEq H C M U (Sum.inr eM) (Sum.inr eM) =
      blockChainEdgesV H C U (Sum.inr eM) ∪ markExteriorEdges H C M := by
  classical
  simp [largeBlockCoordEdgesEq, chainCoordEdges, chainExteriorEdges_inr]

lemma largeBlockJEq_some_inr_cover_self
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C)
    (eM : ((C.toSimpleGraph).induce Uᶜ).edgeSet)
    {x : V}
    (hx : x ∈ (largeBlockJEq (H : StampedSubgraph G S) C M U
      (Sum.inr eM) (Sum.inr eM)).sub.verts) :
    x ∈ (deleteEdgeBlockSubgraph (H : StampedSubgraph G S) C
          (chainBaseEdge (C.toSimpleGraph) U eM)).verts ∨
      ∃ v : C, v ∉ M ∧ x ∈ (exteriorSubgraph (H : StampedSubgraph G S) C v).verts := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let eC := chainBaseEdge (C.toSimpleGraph) U eM
  rw [mem_largeBlockJEq_verts_iff] at hx
  rcases hx with ⟨e, he, hxe⟩
  rcases he with ⟨heH, heCoord⟩
  have hcoord : largeBlockCoordEdgesEq Ssub C M U
      (Sum.inr eM) (Sum.inr eM) =
      blockChainEdgesV Ssub C U (Sum.inr eM) ∪ markExteriorEdges Ssub C M :=
    largeBlockCoordEdgesEq_self_inr Ssub C M U eM
  rw [hcoord] at heCoord
  have hnotBlock : e ∉ blockChainEdgesV Ssub C U (Sum.inr eM) := by
    intro h
    apply heCoord
    rw [Set.mem_union]
    exact Or.inl h
  have hnotMark : e ∉ markExteriorEdges Ssub C M := by
    intro h
    apply heCoord
    rw [Set.mem_union]
    exact Or.inr h
  have hsplit := blockEdgeSetV_union_outsideEdgeSetV Ssub C
  rw [hsplit] at heH
  rcases heH with heBlock | heOutside
  · left
    have heDel : e ∈ (deleteEdgeBlockSubgraph Ssub C eC).edgeSet := by
      rw [deleteEdgeBlockSubgraph_edgeSet]
      refine ⟨heBlock, ?_⟩
      have hblockChain : blockChainEdgesV Ssub C U (Sum.inr eM) =
          {Sym2.map (fun v : C => (v.1.1 : V)) eC} := by
        simp [blockChainEdgesV, chainEdges_inr, eC]
        rfl
      simpa [hblockChain] using hnotBlock
    exact SimpleGraph.Subgraph.mem_verts_of_mem_edge heDel hxe
  · right
    have hout := exteriorEdgeSet_iUnion H C
    rw [← hout] at heOutside
    rw [Set.mem_iUnion] at heOutside
    rcases heOutside with ⟨v, hv⟩
    have hvnotM : v ∉ M := by
      intro hvM
      apply hnotMark
      rw [markExteriorEdges, Set.mem_iUnion]
      exact ⟨⟨v, hvM⟩, hv⟩
    refine ⟨v, hvnotM, ?_⟩
    have heSub : e ∈ (exteriorSubgraph Ssub C v).edgeSet := by
      rw [exteriorSubgraph_edgeSet]
      exact hv
    exact SimpleGraph.Subgraph.mem_verts_of_mem_edge heSub hxe

lemma largeBlockJEq_some_inr_connected_self
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C)
    (eM : ((C.toSimpleGraph).induce Uᶜ).edgeSet)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    (largeBlockJEq (H : StampedSubgraph G S) C M U
      (Sum.inr eM) (Sum.inr eM)).sub.Connected := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let eC := chainBaseEdge (C.toSimpleGraph) U eM
  let J := (largeBlockJEq Ssub C M U (Sum.inr eM) (Sum.inr eM)).sub
  let K0 := deleteEdgeBlockSubgraph Ssub C eC
  have hBlockTwo : 2 ≤ Nat.card C :=
    two_le_natCard_of_edgeSet_nonempty C.toSimpleGraph hEdge
  have heC : eC ∈ C.toSimpleGraph.edgeSet := chainBaseEdge_mem (C.toSimpleGraph) U eM
  have hdelconn : (C.toSimpleGraph.deleteEdges {eC}).Connected :=
    block_delete_edge_connected C.toSimpleGraph hGconn hnoBridge heC
  have hK0conn : K0.Connected := by
    exact graphImageSubgraph_connected (C.toSimpleGraph.deleteEdges {eC})
      (fun u : C => (u.1.1 : V))
      (by
        intro u w huw
        have huw' : C.toSimpleGraph.Adj u w := (SimpleGraph.deleteEdges_adj.mp huw).1
        exact blockAdj_of_toSimpleGraph_adj Ssub C huw')
      hdelconn
  have hcoord : largeBlockCoordEdgesEq Ssub C M U
      (Sum.inr eM) (Sum.inr eM) =
      blockChainEdgesV Ssub C U (Sum.inr eM) ∪ markExteriorEdges Ssub C M :=
    largeBlockCoordEdgesEq_self_inr Ssub C M U eM
  have hblockChain : blockChainEdgesV Ssub C U (Sum.inr eM) =
      {Sym2.map (fun v : C => (v.1.1 : V)) eC} := by
    simp [blockChainEdgesV, chainEdges_inr, eC]
    rfl
  have hK0edge : K0.edgeSet ⊆ J.edgeSet := by
    intro e he
    change e ∈ (largeBlockJEq Ssub C M U (Sum.inr eM) (Sum.inr eM)).sub.edgeSet
    rw [largeBlockJEq_edgeSet]
    rw [hcoord]
    rw [deleteEdgeBlockSubgraph_edgeSet] at he
    rcases he with ⟨heBlock, heNe⟩
    refine ⟨blockEdgeSetV_subset_H Ssub C heBlock, ?_⟩
    intro hmem
    rw [Set.mem_union] at hmem
    rcases hmem with hBC | hMark
    · rw [hblockChain] at hBC
      exact heNe hBC
    · exact (Set.disjoint_left.mp (blockEdgeSetV_disjoint_markExteriorEdges Ssub C M)) heBlock hMark
  have hK0vert : K0.verts ⊆ J.verts := by
    intro x hx
    rcases hx with ⟨u, -, rfl⟩
    obtain ⟨w, huw⟩ := vertex_incident_of_connected_two
      (C.toSimpleGraph.deleteEdges {eC}) hdelconn hBlockTwo u
    have heK0 : s((u.1.1 : V), (w.1.1 : V)) ∈ K0.edgeSet := by
      change s((u.1.1 : V), (w.1.1 : V)) ∈ (deleteEdgeBlockSubgraph Ssub C eC).edgeSet
      rw [deleteEdgeBlockSubgraph, graphImageSubgraph_edgeSet]
      refine ⟨s(u, w), ?_, ?_⟩
      · exact (SimpleGraph.mem_edgeSet
          (G := C.toSimpleGraph.deleteEdges {eC})).mpr huw
      · simp
    have heK : s((u.1.1 : V), (w.1.1 : V)) ∈ J.edgeSet := hK0edge heK0
    exact SimpleGraph.Subgraph.mem_verts_of_mem_edge heK (Sym2.mem_mk_left _ _)
  have hK0le : K0 ≤ J := by
    refine ⟨hK0vert, ?_⟩
    intro x y hxy
    have heK0 : s(x, y) ∈ K0.edgeSet := (SimpleGraph.Subgraph.mem_edgeSet).mpr hxy
    exact (SimpleGraph.Subgraph.mem_edgeSet).mp (hK0edge heK0)
  let Sset : Set C := {v : C | v ∉ M}
  let root : C → V := fun v => (v.1.1 : V)
  let E : C → G.Subgraph := fun v => exteriorSubgraph Ssub C v
  have hE_le : ∀ v ∈ Sset, E v ≤ J := by
    intro v hv
    apply exteriorSubgraph_le_of Ssub C v J
    · exact hK0le.1 ⟨v, by simp, rfl⟩
    · intro e he
      change e ∈ (largeBlockJEq Ssub C M U (Sum.inr eM) (Sum.inr eM)).sub.edgeSet
      rw [largeBlockJEq_edgeSet]
      rw [hcoord]
      refine ⟨exteriorEdgeSet_subset_H Ssub C v he, ?_⟩
      have hvnotM : v ∉ M := hv
      intro hmem
      rw [Set.mem_union] at hmem
      rcases hmem with hBC | hMark
      · exact (Set.disjoint_left.mp
          (exteriorEdgeSet_disjoint_blockChainEdgesV Ssub C U v (Sum.inr eM))) he hBC
      · exact (Set.disjoint_left.mp
          (exteriorEdgeSet_disjoint_markExteriorEdges H C M hvnotM)) he hMark
  have hE_conn : ∀ v ∈ Sset, (E v).Connected := by
    intro v hv
    exact exteriorSubgraph_connected Ssub C v
  have hroot : ∀ v ∈ Sset, root v ∈ (E v).verts ∧ root v ∈ K0.verts := by
    intro v hv
    constructor
    · exact exteriorSubgraph_self_mem_verts Ssub C v
    · exact ⟨v, by simp, rfl⟩
  have hcover : ∀ x ∈ J.verts, x ∈ K0.verts ∨ ∃ v ∈ Sset, x ∈ (E v).verts := by
    intro x hx
    rcases largeBlockJEq_some_inr_cover_self H C M U eM hx with hx0 | ⟨v, hvnotM, hvx⟩
    · exact Or.inl hx0
    · exact Or.inr ⟨v, hvnotM, hvx⟩
  exact subgraph_connected_of_cover_connected J K0 hK0conn hK0le
    Sset root E hE_le hE_conn hroot hcover

lemma largeBlockCoordEdgesEq_self_inl (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) (U : Set C)
    (K : ((C.toSimpleGraph).induce U).ConnectedComponent) :
    largeBlockCoordEdgesEq H C M U (Sum.inl K) (Sum.inl K) =
      (blockChainEdgesV H C U (Sum.inl K) ∪
        chainExteriorEdges H C U (Sum.inl K)) ∪ markExteriorEdges H C M := by
  classical
  simp [largeBlockCoordEdgesEq, chainCoordEdges]

lemma largeBlockJEq_some_inl_cover_self
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C)
    (K : ((C.toSimpleGraph).induce U).ConnectedComponent)
    {x : V}
    (hx : x ∈ (largeBlockJEq (H : StampedSubgraph G S) C M U
      (Sum.inl K) (Sum.inl K)).sub.verts) :
    x ∈ (inducedBlockSubgraph (H : StampedSubgraph G S) C
          (componentComplementSet (C.toSimpleGraph) U K)).verts ∨
      ∃ v : C, v ∈ componentComplementSet (C.toSimpleGraph) U K ∧ v ∉ M ∧
        x ∈ (exteriorSubgraph (H : StampedSubgraph G S) C v).verts := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  rw [mem_largeBlockJEq_verts_iff] at hx
  rcases hx with ⟨e, he, hxe⟩
  rcases he with ⟨heH, heCoord⟩
  have hcoord : largeBlockCoordEdgesEq Ssub C M U
      (Sum.inl K) (Sum.inl K) =
      (blockChainEdgesV Ssub C U (Sum.inl K) ∪
        chainExteriorEdges Ssub C U (Sum.inl K)) ∪ markExteriorEdges Ssub C M :=
    largeBlockCoordEdgesEq_self_inl Ssub C M U K
  rw [hcoord] at heCoord
  have hnotBlock : e ∉ blockChainEdgesV Ssub C U (Sum.inl K) := by
    intro h
    apply heCoord
    rw [Set.mem_union]
    left
    rw [Set.mem_union]
    left
    exact h
  have hnotExt : e ∉ chainExteriorEdges Ssub C U (Sum.inl K) := by
    intro h
    apply heCoord
    rw [Set.mem_union]
    left
    rw [Set.mem_union]
    right
    exact h
  have hnotMark : e ∉ markExteriorEdges Ssub C M := by
    intro h
    apply heCoord
    rw [Set.mem_union]
    right
    exact h
  have hsplit := blockEdgeSetV_union_outsideEdgeSetV Ssub C
  rw [hsplit] at heH
  rcases heH with heBlock | heOutside
  · left
    have heK0 : e ∈ (inducedBlockSubgraph Ssub C
        (componentComplementSet (C.toSimpleGraph) U K)).edgeSet :=
      blockEdge_mem_inducedBlockSubgraph_inl Ssub C U K heBlock hnotBlock
    exact SimpleGraph.Subgraph.mem_verts_of_mem_edge heK0 hxe
  · right
    have hout := exteriorEdgeSet_iUnion H C
    rw [← hout] at heOutside
    rw [Set.mem_iUnion] at heOutside
    rcases heOutside with ⟨v, hv⟩
    have hv_not : v ∉ componentVertices (C.toSimpleGraph) U K := by
      intro hvS
      apply hnotExt
      rw [mem_chainExteriorEdges_inl_iff]
      exact ⟨v, hvS, hv⟩
    have hvnotM : v ∉ M := by
      intro hvM
      apply hnotMark
      rw [markExteriorEdges, Set.mem_iUnion]
      exact ⟨⟨v, hvM⟩, hv⟩
    refine ⟨v, ?_, hvnotM, ?_⟩
    · simpa [componentComplementSet] using hv_not
    · have heSub : e ∈ (exteriorSubgraph Ssub C v).edgeSet := by
        rw [exteriorSubgraph_edgeSet]
        exact hv
      exact SimpleGraph.Subgraph.mem_verts_of_mem_edge heSub hxe

lemma largeBlockJEq_some_inl_connected_self
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (K : ((C.toSimpleGraph).induce U).ConnectedComponent)
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2) :
    (largeBlockJEq (H : StampedSubgraph G S) C M U
      (Sum.inl K) (Sum.inl K)).sub.Connected := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let Sset : Set C := componentComplementSet (C.toSimpleGraph) U K
  let J := (largeBlockJEq Ssub C M U (Sum.inl K) (Sum.inl K)).sub
  let K0 := inducedBlockSubgraph Ssub C Sset
  have hMnonempty : M.Nonempty := Finset.card_pos.mp (by omega : 0 < M.card)
  have hMsub : (M : Set C) ⊆ Sset := by
    intro m hm
    show m ∉ componentVertices (C.toSimpleGraph) U K
    intro hmS
    have hmU : m ∈ U := componentVertices_subset (C.toSimpleGraph) U K hmS
    have hmnotU : m ∉ U := by
      rw [hU]
      simpa using hm
    exact hmnotU hmU
  have hTwoS : 2 ≤ Nat.card Sset :=
    two_le_natCard_of_finset_subset M Sset hMsub hMcard
  have hSconn : (C.toSimpleGraph.induce Sset).Connected := by
    change (C.toSimpleGraph.induce (componentVertices (C.toSimpleGraph) U K)ᶜ).Connected
    exact chain_component_complement_connected (C.toSimpleGraph) M U hU
      hMnonempty hGconn hnoBridge hdeg K
  have hK0conn : K0.Connected := by
    exact graphImageSubgraph_connected (C.toSimpleGraph.induce Sset)
      (fun u : Sset => (u.1.1 : V))
      (by
        intro u w huw
        have huw' : C.toSimpleGraph.Adj u.1 w.1 := (SimpleGraph.induce_adj).mp huw
        exact blockAdj_of_toSimpleGraph_adj Ssub C huw')
      hSconn
  have hcoord : largeBlockCoordEdgesEq Ssub C M U
      (Sum.inl K) (Sum.inl K) =
      (blockChainEdgesV Ssub C U (Sum.inl K) ∪
        chainExteriorEdges Ssub C U (Sum.inl K)) ∪ markExteriorEdges Ssub C M :=
    largeBlockCoordEdgesEq_self_inl Ssub C M U K
  have hK0edge : K0.edgeSet ⊆ J.edgeSet := by
    intro e he
    change e ∈ (largeBlockJEq Ssub C M U (Sum.inl K) (Sum.inl K)).sub.edgeSet
    rw [largeBlockJEq_edgeSet]
    rw [hcoord]
    have heBlock : e ∈ blockEdgeSetV Ssub C :=
      inducedBlockSubgraph_edgeSet_subset_blockEdgeSetV Ssub C Sset he
    refine ⟨blockEdgeSetV_subset_H Ssub C heBlock, ?_⟩
    intro hmem
    rw [Set.mem_union] at hmem
    rcases hmem with hAB | hMark
    · rw [Set.mem_union] at hAB
      rcases hAB with hBC | hExt
      · exact (Set.disjoint_left.mp
          (inducedBlockSubgraph_disjoint_blockChainEdgesV_inl Ssub C U K)) he hBC
      · exact (Set.disjoint_left.mp
          (inducedBlockSubgraph_disjoint_chainExteriorEdges Ssub C Sset U (Sum.inl K))) he hExt
    · exact (Set.disjoint_left.mp (blockEdgeSetV_disjoint_markExteriorEdges Ssub C M)) heBlock hMark
  have hK0vert : K0.verts ⊆ J.verts := by
    intro x hx
    rcases hx with ⟨u, -, rfl⟩
    obtain ⟨w, huw⟩ := vertex_incident_of_connected_two
      (C.toSimpleGraph.induce Sset) hSconn hTwoS u
    have heK0 : s((u.1.1 : V), (w.1.1 : V)) ∈ K0.edgeSet := by
      change s((u.1.1 : V), (w.1.1 : V)) ∈ (inducedBlockSubgraph Ssub C Sset).edgeSet
      rw [inducedBlockSubgraph, graphImageSubgraph_edgeSet]
      refine ⟨s(u, w), ?_, ?_⟩
      · exact (SimpleGraph.mem_edgeSet (G := C.toSimpleGraph.induce Sset)).mpr huw
      · simp
    have heK : s((u.1.1 : V), (w.1.1 : V)) ∈ J.edgeSet := hK0edge heK0
    exact SimpleGraph.Subgraph.mem_verts_of_mem_edge heK (Sym2.mem_mk_left _ _)
  have hK0le : K0 ≤ J := by
    refine ⟨hK0vert, ?_⟩
    intro x y hxy
    have heK0 : s(x, y) ∈ K0.edgeSet := (SimpleGraph.Subgraph.mem_edgeSet).mpr hxy
    exact (SimpleGraph.Subgraph.mem_edgeSet).mp (hK0edge heK0)
  let Sset' : Set C := {v : C | v ∈ Sset ∧ v ∉ M}
  let root : C → V := fun v => (v.1.1 : V)
  let E : C → G.Subgraph := fun v => exteriorSubgraph Ssub C v
  have hE_le : ∀ v ∈ Sset', E v ≤ J := by
    intro v hv
    have hvS : v ∈ Sset := hv.1
    have hvnotM : v ∉ M := hv.2
    apply exteriorSubgraph_le_of Ssub C v J
    · exact hK0le.1 ⟨⟨v, hvS⟩, by simp, rfl⟩
    · intro e he
      change e ∈ (largeBlockJEq Ssub C M U (Sum.inl K) (Sum.inl K)).sub.edgeSet
      rw [largeBlockJEq_edgeSet]
      rw [hcoord]
      refine ⟨exteriorEdgeSet_subset_H Ssub C v he, ?_⟩
      have hv_not : v ∉ componentVertices (C.toSimpleGraph) U K := by
        simpa [Sset, componentComplementSet] using hvS
      have hnotExt : e ∉ chainExteriorEdges Ssub C U (Sum.inl K) := by
        have hdisjExt := exteriorEdgeSet_disjoint_iUnion H C
          (componentVertices (C.toSimpleGraph) U K) hv_not
        have hnotUnion := (Set.disjoint_left.mp hdisjExt) he
        simpa [chainExteriorEdges, chainInteriorVertices] using hnotUnion
      have hnotMark : e ∉ markExteriorEdges Ssub C M :=
        (Set.disjoint_left.mp (exteriorEdgeSet_disjoint_markExteriorEdges H C M hvnotM)) he
      intro hmem
      rw [Set.mem_union] at hmem
      rcases hmem with hAB | hMark
      · rw [Set.mem_union] at hAB
        rcases hAB with hBC | hExt
        · exact (Set.disjoint_left.mp
            (exteriorEdgeSet_disjoint_blockChainEdgesV Ssub C U v (Sum.inl K))) he hBC
        · exact hnotExt hExt
      · exact hnotMark hMark
  have hE_conn : ∀ v ∈ Sset', (E v).Connected := by
    intro v hv
    exact exteriorSubgraph_connected Ssub C v
  have hroot : ∀ v ∈ Sset', root v ∈ (E v).verts ∧ root v ∈ K0.verts := by
    intro v hv
    have hvS : v ∈ Sset := hv.1
    constructor
    · exact exteriorSubgraph_self_mem_verts Ssub C v
    · exact ⟨⟨v, hvS⟩, by simp, rfl⟩
  have hcover : ∀ x ∈ J.verts, x ∈ K0.verts ∨ ∃ v ∈ Sset', x ∈ (E v).verts := by
    intro x hx
    rcases largeBlockJEq_some_inl_cover_self H C M U K hx with hx0 | ⟨v, hvS, hvnotM, hvx⟩
    · exact Or.inl hx0
    · exact Or.inr ⟨v, ⟨hvS, hvnotM⟩, hvx⟩
  exact subgraph_connected_of_cover_connected J K0 hK0conn hK0le
    Sset' root E hE_le hE_conn hroot hcover

lemma largeBlockJEq_eq_largeBlockJ_of_ne (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) (U : Set C)
    (i0 i : ChainIndex (C.toSimpleGraph) U) (h : i ≠ i0) :
    largeBlockJEq H C M U i0 i = largeBlockJ H C M U (some i) := by
  classical
  simp [largeBlockJEq, largeBlockJ, largeBlockCoordEdgesEq, largeBlockCoordEdges, h]

lemma largeBlockJEq_connected_of_ne
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (i0 i : ChainIndex (C.toSimpleGraph) U) (h : i ≠ i0)
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    (largeBlockJEq (H : StampedSubgraph G S) C M U i0 i).sub.Connected := by
  rw [largeBlockJEq_eq_largeBlockJ_of_ne (H : StampedSubgraph G S) C M U i0 i h]
  cases i with
  | inl K =>
      exact largeBlockJ_some_inl_connected H C M U hU K hMcard hGconn hnoBridge hdeg
  | inr eM =>
      exact largeBlockJ_some_inr_connected H C M U eM hGconn hnoBridge hEdge

lemma largeBlockJEq_self_connected
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (i0 : ChainIndex (C.toSimpleGraph) U)
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    (largeBlockJEq (H : StampedSubgraph G S) C M U i0 i0).sub.Connected := by
  cases i0 with
  | inl K =>
      exact largeBlockJEq_some_inl_connected_self H C M U hU K hMcard
        hGconn hnoBridge hdeg
  | inr eM =>
      exact largeBlockJEq_some_inr_connected_self H C M U eM hGconn hnoBridge hEdge

lemma largeBlockJEq_connected
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (i0 i : ChainIndex (C.toSimpleGraph) U)
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    (largeBlockJEq (H : StampedSubgraph G S) C M U i0 i).sub.Connected := by
  by_cases h : i = i0
  · subst i
    exact largeBlockJEq_self_connected H C M U hU i0 hMcard hGconn hnoBridge hdeg hEdge
  · exact largeBlockJEq_connected_of_ne H C M U hU i0 i h hMcard hGconn hnoBridge hdeg hEdge

lemma largeBlockJ_connected
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (i : Option (ChainIndex (C.toSimpleGraph) U))
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    (largeBlockJ (H : StampedSubgraph G S) C M U i).sub.Connected := by
  cases i with
  | none =>
      exact largeBlockJ_none_connected H C M U hU
        (two_le_natCard_of_edgeSet_nonempty C.toSimpleGraph hEdge)
  | some i =>
      cases i with
      | inl K =>
          exact largeBlockJ_some_inl_connected H C M U hU K hMcard hGconn hnoBridge hdeg
      | inr eM =>
          exact largeBlockJ_some_inr_connected H C M U eM hGconn hnoBridge hEdge

lemma chainEdges_inl_nonempty {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) (K : (G.induce U).ConnectedComponent)
    (hdeg : ∀ v : α, 2 ≤ G.degree v) :
    (chainEdges G U (Sum.inl K)).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := K.nonempty_supp
  have hxcomp : (G.induce U).connectedComponentMk x = K := (K.mem_supp_iff x).mp hx
  have hxS : x.1 ∈ componentVertices G U K := by
    refine ⟨⟨x, hxcomp⟩, ?_⟩
    rfl
  have hpos : 0 < G.degree x.1 := by
    have := hdeg x.1
    omega
  obtain ⟨y, hxy⟩ := (SimpleGraph.degree_pos_iff_exists_adj G x.1).mp hpos
  refine ⟨s(x.1, y), ?_⟩
  have hout : (s(x.1, y)).out.1 ∈ componentVertices G U K ∨
      (s(x.1, y)).out.2 ∈ componentVertices G U K := by
    have hmem : x.1 = (s(x.1, y)).out.1 ∨ x.1 = (s(x.1, y)).out.2 :=
      (sym2_mem_out_iff (s(x.1, y)) x.1).mp (Sym2.mem_mk_left x.1 y)
    rcases hmem with h | h
    · left
      rw [← h]
      exact hxS
    · right
      rw [← h]
      exact hxS
  exact ⟨(SimpleGraph.mem_edgeSet (G := G)).mpr hxy, hout⟩

lemma chainEdges_inr_nonempty {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) (eM : (G.induce Uᶜ).edgeSet) :
    (chainEdges G U (Sum.inr eM)).Nonempty := by
  refine ⟨chainBaseEdge G U eM, ?_⟩
  rw [chainEdges_inr]
  exact Set.mem_singleton _

lemma blockChainEdgesV_nonempty (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (U : Set C)
    (i : ChainIndex (C.toSimpleGraph) U)
    (h : (chainEdges (C.toSimpleGraph) U i).Nonempty) :
    (blockChainEdgesV H C U i).Nonempty := by
  rcases h with ⟨e, he⟩
  refine ⟨Sym2.map (fun v : C => (v.1.1 : V)) e, ?_⟩
  exact ⟨e, he, rfl⟩

lemma largeBlockChainEdgesV_nonempty (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (U : Set C)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (i : ChainIndex (C.toSimpleGraph) U) :
    (blockChainEdgesV H C U i).Nonempty := by
  classical
  cases i with
  | inl K =>
      apply blockChainEdgesV_nonempty H C U (Sum.inl K)
      exact chainEdges_inl_nonempty (C.toSimpleGraph) U K
        (blockComponent_degree_ge_two H C hEdge)
  | inr eM =>
      apply blockChainEdgesV_nonempty H C U (Sum.inr eM)
      exact chainEdges_inr_nonempty (C.toSimpleGraph) U eM

lemma positiveExteriorVertices_nonempty
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (h : blockRank F (H : StampedSubgraph G S) C <
      stampedRank F (H : StampedSubgraph G S)) :
    (positiveExteriorVertices F H C).Nonempty := by
  classical
  let Hs := (H : StampedSubgraph G S)
  let B := outsideBlockGraph Hs C
  have hsum : stampedRank F Hs = blockRank F Hs C +
      ∑ K : B.ConnectedComponent, exteriorRank F Hs C K := by
    simpa [Hs, B] using stampedRank_eq_blockRank_add_sum_exteriorRank F H C
  have h' : blockRank F Hs C < stampedRank F Hs := by simpa [Hs] using h
  have hsumpos : 0 < ∑ K : B.ConnectedComponent, exteriorRank F Hs C K := by
    omega
  have hsumne : (∑ K : B.ConnectedComponent, exteriorRank F Hs C K) ≠ 0 := by omega
  have hsumne' : (∑ K ∈ (Finset.univ : Finset B.ConnectedComponent),
      exteriorRank F Hs C K) ≠ 0 := by simpa using hsumne
  obtain ⟨K, -, hKne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsumne'
  have hKpos : 0 < exteriorRank F Hs C K := Nat.pos_of_ne_zero hKne
  obtain ⟨v, hv⟩ := (exteriorComponent_bijective H C).2 K
  refine ⟨v, ?_⟩
  change v ∈ Finset.univ.filter (fun v : C =>
    0 < exteriorRank F Hs C (exteriorComponent H C v))
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  simpa [hv] using hKpos

lemma exteriorEdgeSet_nonempty_of_positive_exteriorRank
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (v : C)
    (hpos : 0 < exteriorRank F (H : StampedSubgraph G S) C
      (exteriorComponent H C v)) :
    (exteriorEdgeSet (H : StampedSubgraph G S) C v).Nonempty := by
  classical
  let Hs := (H : StampedSubgraph G S)
  let K := exteriorComponent H C v
  by_contra hnon
  have hempty : K.toSimpleGraph.edgeSet = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    have he' : Sym2.map (fun x : K => (x.1.1 : V)) e ∈
        exteriorEdgeSet Hs C v := by
      change Sym2.map (fun x : K => (x.1.1 : V)) e ∈
        exteriorEdgeSetOfComponent Hs C K
      exact ⟨e, he, rfl⟩
    exact hnon ⟨_, he'⟩
  have hcardLe : Nat.card K ≤ K.toSimpleGraph.edgeSet.ncard + 1 :=
    card_le_edgeSet_ncard_add_one_of_connected K.toSimpleGraph
      (SimpleGraph.ConnectedComponent.connected_toSimpleGraph K)
  have hKnonempty : Nonempty K := by
    obtain ⟨x, hx⟩ := K.nonempty_supp
    exact ⟨⟨x, (K.mem_supp_iff x).mp hx⟩⟩
  have hKpos : 0 < Nat.card K :=
    Nat.card_pos_iff.mpr ⟨hKnonempty, inferInstance⟩
  have hcardLe' : Nat.card K ≤ 1 := by
    have h := hcardLe
    rw [hempty] at h
    simpa using h
  have hcardK : Nat.card K = 1 := by omega
  have hdist0 : exteriorDistinguished F Hs C K = 0 := by
    rw [exteriorDistinguished]
    rw [Set.ncard_eq_zero]
    rw [hempty]
    simp
  have hrank0 : exteriorRank F Hs C K = 0 := by
    rw [exteriorRank, hempty, hdist0]
    rw [hcardK]
    simp
  have hpos' : 0 < exteriorRank F Hs C K := hpos
  omega

lemma markExteriorEdges_nonempty
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C)
    (hMsub : blockBasicMarks F H C ⊆ M)
    (h : blockRank F (H : StampedSubgraph G S) C <
      stampedRank F (H : StampedSubgraph G S)) :
    (markExteriorEdges (H : StampedSubgraph G S) C M).Nonempty := by
  classical
  obtain ⟨v, hv⟩ := positiveExteriorVertices_nonempty F H C h
  have hvM : v ∈ M := by
    apply hMsub
    have hsub : positiveExteriorVertices F H C ⊆ blockBasicMarks F H C := by
      intro x hx
      simp [blockBasicMarks]
      exact Or.inr (Or.inr hx)
    exact hsub hv
  have hrankpos : 0 < exteriorRank F (H : StampedSubgraph G S) C
      (exteriorComponent H C v) := by
    simpa [positiveExteriorVertices] using (Finset.mem_filter.mp hv).2
  obtain ⟨e, he⟩ := exteriorEdgeSet_nonempty_of_positive_exteriorRank F H C v hrankpos
  refine ⟨e, ?_⟩
  rw [markExteriorEdges, Set.mem_iUnion]
  exact ⟨⟨v, hvM⟩, he⟩

lemma exists_ne_of_two_le_natCard {ι : Type*} [Fintype ι]
    (h : 2 ≤ Nat.card ι) (i : ι) : ∃ j, j ≠ i := by
  classical
  by_contra hnone
  push_neg at hnone
  have hcard : Fintype.card ι = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨i, fun j => hnone j⟩
  have hnat : Nat.card ι = 1 := by
    rw [Nat.card_eq_fintype_card, hcard]
  omega

lemma complement_nonempty_of_partition {α ι : Type*} [Fintype ι]
    (S : Set α) (X : ι → Set α)
    (hcover : Set.iUnion X = S)
    (hdisj : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hnonempty : ∀ i, (X i).Nonempty)
    (hcard : 2 ≤ Nat.card ι) (i : ι) :
    (S \ X i).Nonempty := by
  classical
  obtain ⟨j, hji⟩ := exists_ne_of_two_le_natCard hcard i
  rcases hnonempty j with ⟨e, he⟩
  have heS : e ∈ S := by
    rw [← hcover]
    exact Set.mem_iUnion.mpr ⟨j, he⟩
  have heNot : e ∉ X i := by
    have hdisj' := hdisj hji
    exact (Set.disjoint_left.mp hdisj') he
  exact ⟨e, heS, heNot⟩

lemma exactCover_multiplicity_of_partition {α ι : Type*} [Fintype ι]
    (S : Set α) (X : ι → Set α) (J : ι → Set α)
    (hcover : Set.iUnion X = S)
    (hdisj : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hJ : ∀ i, J i = S \ X i)
    (e : α) (he : e ∈ S) :
    Nat.card {i : ι // e ∈ J i} = Nat.card ι - 1 := by
  classical
  have hex : ∃ i, e ∈ X i := by
    have hmem : e ∈ Set.iUnion X := by
      rwa [hcover]
    exact Set.mem_iUnion.mp hmem
  obtain ⟨i0, hi0⟩ := hex
  have huniq : ∀ i, e ∈ X i → i = i0 := by
    intro i hi
    by_contra hne
    have hdis := hdisj hne
    exact (Set.disjoint_left.mp hdis) hi hi0
  have hsubsing : Subsingleton {i : ι // e ∈ X i} := by
    constructor
    intro a b
    apply Subtype.ext
    exact (huniq a.1 a.2).trans (huniq b.1 b.2).symm
  have hnonemptyX : Nonempty {i : ι // e ∈ X i} := ⟨⟨i0, hi0⟩⟩
  have hcardX : Nat.card {i : ι // e ∈ X i} = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨hsubsing, hnonemptyX⟩
  let eJ : {i : ι // e ∈ J i} ≃ {i : ι // e ∉ X i} :=
    { toFun := fun i => ⟨i.1, by
        have h := i.2
        rw [hJ i.1] at h
        exact h.2⟩
      invFun := fun i => ⟨i.1, by
        have h := i.2
        rw [hJ i.1]
        exact ⟨he, h⟩⟩
      left_inv := by intro i; rfl
      right_inv := by intro i; rfl }
  have hcardJ : Nat.card {i : ι // e ∈ J i} =
      Nat.card {i : ι // e ∉ X i} :=
    Nat.card_congr eJ
  have hcardXf : Fintype.card {i : ι // e ∈ X i} = 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact hcardX
  have hcompF : Fintype.card {i : ι // e ∉ X i} =
      Fintype.card ι - Fintype.card {i : ι // e ∈ X i} :=
    Fintype.card_subtype_compl (fun i => e ∈ X i)
  have hcomp : Nat.card {i : ι // e ∉ X i} = Nat.card ι - 1 := by
    rw [Nat.card_eq_fintype_card, hcompF, hcardXf, Nat.card_eq_fintype_card]
  rw [hcardJ, hcomp]

lemma chainCoordEdges_nonempty (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (U : Set C)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (i : ChainIndex (C.toSimpleGraph) U) :
    (chainCoordEdges H C U i).Nonempty := by
  classical
  rcases largeBlockChainEdgesV_nonempty H C U hEdge i with ⟨e, he⟩
  refine ⟨e, ?_⟩
  rw [chainCoordEdges, Set.mem_union]
  exact Or.inl he

lemma largeBlockCoordEdges_nonempty
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C)
    (hMsub : blockBasicMarks F H C ⊆ M)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (hlt : blockRank F (H : StampedSubgraph G S) C <
      stampedRank F (H : StampedSubgraph G S))
    (i : Option (ChainIndex (C.toSimpleGraph) U)) :
    (largeBlockCoordEdges (H : StampedSubgraph G S) C M U i).Nonempty := by
  classical
  cases i with
  | none =>
      have h := markExteriorEdges_nonempty F H C M hMsub hlt
      simpa [largeBlockCoordEdges] using h
  | some j =>
      rcases chainCoordEdges_nonempty (H : StampedSubgraph G S) C U hEdge j with ⟨e, he⟩
      refine ⟨e, ?_⟩
      simpa [largeBlockCoordEdges] using he

lemma largeBlockCoordEdgesEq_nonempty
    (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) (U : Set C)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (i0 i : ChainIndex (C.toSimpleGraph) U) :
    (largeBlockCoordEdgesEq H C M U i0 i).Nonempty := by
  classical
  rcases chainCoordEdges_nonempty H C U hEdge i with ⟨e, he⟩
  refine ⟨e, ?_⟩
  by_cases h : i = i0
  · rw [largeBlockCoordEdgesEq, if_pos h]
    exact Or.inl he
  · rw [largeBlockCoordEdgesEq, if_neg h]
    exact he

lemma natCard_option {α : Type*} [Fintype α] : Nat.card (Option α) = Nat.card α + 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]

lemma two_le_natCard_chainIndex
    (H : StampedSubgraph G S) (C : (blockGraph H).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    2 ≤ Nat.card (ChainIndex (C.toSimpleGraph) U) := by
  classical
  have hMnonempty : M.Nonempty := Finset.card_pos.mp (by omega : 0 < M.card)
  have hr : 1 ≤ C.toSimpleGraph.edgeSet.ncard + 1 - Nat.card C :=
    one_le_blockCycleRank H C hEdge
  have hcard := natCard_chainIndex_eq_marks_add_cycleRank_sub_one
    (C.toSimpleGraph) M U hU hMnonempty hGconn hdeg hr
  omega

lemma two_le_natCard_option_chainIndex
    (H : StampedSubgraph G S) (C : (blockGraph H).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    2 ≤ Nat.card (Option (ChainIndex (C.toSimpleGraph) U)) := by
  have h := two_le_natCard_chainIndex H C M U hU hMcard hGconn hdeg hEdge
  rw [natCard_option]
  omega

noncomputable instance chainIndexFintype {α : Type*} [Fintype α]
    (G : SimpleGraph α) (U : Set α) : Fintype (ChainIndex G U) := by
  classical
  infer_instance

noncomputable def largeBlockJConn
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (i : Option (ChainIndex (C.toSimpleGraph) U)) :
    ConnStampedSubgraph G S :=
  ConnStampedSubgraph.mk (largeBlockJ (H : StampedSubgraph G S) C M U i)
    (largeBlockJ_connected H C M U hU i hMcard hGconn hnoBridge hdeg hEdge)

lemma largeBlockJConn_le
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (i : Option (ChainIndex (C.toSimpleGraph) U)) :
    (largeBlockJConn H C M U hU hMcard hGconn hnoBridge hdeg hEdge i :
        StampedSubgraph G S) ≤ H := by
  change largeBlockJ (H : StampedSubgraph G S) C M U i ≤ H
  exact largeBlockJ_le (H : StampedSubgraph G S) C M U i

lemma largeBlockJConn_exactCover
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (hMsub : blockBasicMarks F H C ⊆ M)
    (hlt : blockRank F (H : StampedSubgraph G S) C <
      stampedRank F (H : StampedSubgraph G S)) :
    IsExactCover (ι := Option (ChainIndex (C.toSimpleGraph) U))
      H (Nat.card (ChainIndex (C.toSimpleGraph) U))
      (largeBlockJConn H C M U hU hMcard hGconn hnoBridge hdeg hEdge) := by
  classical
  let J := largeBlockJConn H C M U hU hMcard hGconn hnoBridge hdeg hEdge
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact largeBlockJConn_le H C M U hU hMcard hGconn hnoBridge hdeg hEdge i
  · intro i
    have hXcover := largeBlockCoordEdges_iUnion H C M U hU
    have hXdisj := largeBlockCoordEdges_disjoint H C M U hU
    have hXnonempty := largeBlockCoordEdges_nonempty F H C M U hMsub hEdge hlt
    have hcard : 2 ≤ Nat.card (Option (ChainIndex (C.toSimpleGraph) U)) :=
      two_le_natCard_option_chainIndex (H : StampedSubgraph G S) C M U hU
        hMcard hGconn hdeg hEdge
    have hnonempty := complement_nonempty_of_partition
      (H : StampedSubgraph G S).sub.edgeSet
      (largeBlockCoordEdges (H : StampedSubgraph G S) C M U)
      hXcover hXdisj hXnonempty hcard i
    have hJedge : (J i : StampedSubgraph G S).sub.edgeSet =
        (H : StampedSubgraph G S).sub.edgeSet \
          largeBlockCoordEdges (H : StampedSubgraph G S) C M U i := by
      dsimp only [J, largeBlockJConn]
      change (largeBlockJ (H : StampedSubgraph G S) C M U i).sub.edgeSet =
        (H : StampedSubgraph G S).sub.edgeSet \
          largeBlockCoordEdges (H : StampedSubgraph G S) C M U i
      exact largeBlockJ_edgeSet (H : StampedSubgraph G S) C M U i
    rw [edgeCount_eq_ncard, hJedge]
    have hpos : 0 < ((H : StampedSubgraph G S).sub.edgeSet \
        largeBlockCoordEdges (H : StampedSubgraph G S) C M U i).ncard := by
      rw [Set.ncard_pos]
      exact hnonempty
    omega
  · intro e he
    have hXcover := largeBlockCoordEdges_iUnion H C M U hU
    have hXdisj := largeBlockCoordEdges_disjoint H C M U hU
    have hJedge : ∀ i, (J i : StampedSubgraph G S).sub.edgeSet =
        (H : StampedSubgraph G S).sub.edgeSet \
          largeBlockCoordEdges (H : StampedSubgraph G S) C M U i := by
      intro i
      dsimp only [J, largeBlockJConn]
      change (largeBlockJ (H : StampedSubgraph G S) C M U i).sub.edgeSet =
        (H : StampedSubgraph G S).sub.edgeSet \
          largeBlockCoordEdges (H : StampedSubgraph G S) C M U i
      exact largeBlockJ_edgeSet (H : StampedSubgraph G S) C M U i
    have hmult := exactCover_multiplicity_of_partition
      (H : StampedSubgraph G S).sub.edgeSet
      (largeBlockCoordEdges (H : StampedSubgraph G S) C M U)
      (fun i => (J i : StampedSubgraph G S).sub.edgeSet)
      hXcover hXdisj hJedge e he
    rw [hmult, natCard_option]
    simp

noncomputable def largeBlockJEqConn
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (i0 : ChainIndex (C.toSimpleGraph) U)
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (i : ChainIndex (C.toSimpleGraph) U) :
    ConnStampedSubgraph G S :=
  ConnStampedSubgraph.mk (largeBlockJEq (H : StampedSubgraph G S) C M U i0 i)
    (largeBlockJEq_connected H C M U hU i0 i hMcard hGconn hnoBridge hdeg hEdge)

lemma largeBlockJEqConn_le
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (i0 : ChainIndex (C.toSimpleGraph) U)
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (i : ChainIndex (C.toSimpleGraph) U) :
    (largeBlockJEqConn H C M U hU i0 hMcard hGconn hnoBridge hdeg hEdge i :
        StampedSubgraph G S) ≤ H := by
  change largeBlockJEq (H : StampedSubgraph G S) C M U i0 i ≤ H
  exact largeBlockJEq_le (H : StampedSubgraph G S) C M U i0 i

lemma largeBlockJEqConn_exactCover
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (i0 : ChainIndex (C.toSimpleGraph) U)
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    IsExactCover (ι := ChainIndex (C.toSimpleGraph) U)
      H (Nat.card (ChainIndex (C.toSimpleGraph) U) - 1)
      (largeBlockJEqConn H C M U hU i0 hMcard hGconn hnoBridge hdeg hEdge) := by
  classical
  let J := largeBlockJEqConn H C M U hU i0 hMcard hGconn hnoBridge hdeg hEdge
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact largeBlockJEqConn_le H C M U hU i0 hMcard hGconn hnoBridge hdeg hEdge i
  · intro i
    have hXcover := largeBlockCoordEdgesEq_iUnion H C M U hU i0
    have hXdisj := largeBlockCoordEdgesEq_disjoint H C M U hU i0
    have hXnonempty := largeBlockCoordEdgesEq_nonempty (H : StampedSubgraph G S) C M U hEdge i0
    have hcard : 2 ≤ Nat.card (ChainIndex (C.toSimpleGraph) U) :=
      two_le_natCard_chainIndex (H : StampedSubgraph G S) C M U hU
        hMcard hGconn hdeg hEdge
    have hnonempty := complement_nonempty_of_partition
      (H : StampedSubgraph G S).sub.edgeSet
      (largeBlockCoordEdgesEq (H : StampedSubgraph G S) C M U i0)
      hXcover hXdisj hXnonempty hcard i
    have hJedge : (J i : StampedSubgraph G S).sub.edgeSet =
        (H : StampedSubgraph G S).sub.edgeSet \
          largeBlockCoordEdgesEq (H : StampedSubgraph G S) C M U i0 i := by
      dsimp only [J, largeBlockJEqConn]
      change (largeBlockJEq (H : StampedSubgraph G S) C M U i0 i).sub.edgeSet =
        (H : StampedSubgraph G S).sub.edgeSet \
          largeBlockCoordEdgesEq (H : StampedSubgraph G S) C M U i0 i
      exact largeBlockJEq_edgeSet (H : StampedSubgraph G S) C M U i0 i
    rw [edgeCount_eq_ncard, hJedge]
    have hpos : 0 < ((H : StampedSubgraph G S).sub.edgeSet \
        largeBlockCoordEdgesEq (H : StampedSubgraph G S) C M U i0 i).ncard := by
      rw [Set.ncard_pos]
      exact hnonempty
    omega
  · intro e he
    have hXcover := largeBlockCoordEdgesEq_iUnion H C M U hU i0
    have hXdisj := largeBlockCoordEdgesEq_disjoint H C M U hU i0
    have hJedge : ∀ i, (J i : StampedSubgraph G S).sub.edgeSet =
        (H : StampedSubgraph G S).sub.edgeSet \
          largeBlockCoordEdgesEq (H : StampedSubgraph G S) C M U i0 i := by
      intro i
      dsimp only [J, largeBlockJEqConn]
      change (largeBlockJEq (H : StampedSubgraph G S) C M U i0 i).sub.edgeSet =
        (H : StampedSubgraph G S).sub.edgeSet \
          largeBlockCoordEdgesEq (H : StampedSubgraph G S) C M U i0 i
      exact largeBlockJEq_edgeSet (H : StampedSubgraph G S) C M U i0 i
    have hmult := exactCover_multiplicity_of_partition
      (H : StampedSubgraph G S).sub.edgeSet
      (largeBlockCoordEdgesEq (H : StampedSubgraph G S) C M U i0)
      (fun i => (J i : StampedSubgraph G S).sub.edgeSet)
      hXcover hXdisj hJedge e he
    exact hmult

lemma stampedRank_sub_complement
    (F : Finset (Sym2 V)) (H J : StampedSubgraph G S) (X : Set (Sym2 V))
    (hJle : J ≤ H)
    (hJedge : J.sub.edgeSet = H.sub.edgeSet \ X)
    (hXsub : X ⊆ H.sub.edgeSet)
    (hvH : vertexCount H ≤ edgeCount H + 1 + distinguishedCount F H)
    (hvJ : vertexCount J ≤ edgeCount J + 1 + distinguishedCount F J) :
    stampedRank F H + (H.sub.verts \ J.sub.verts).ncard =
      stampedRank F J + X.ncard + (((F : Set (Sym2 V)) ∩ X).ncard) := by
  classical
  let FX : Set (Sym2 V) := (F : Set (Sym2 V)) ∩ X
  have hE : edgeCount H = edgeCount J + X.ncard := by
    change H.sub.edgeSet.ncard = J.sub.edgeSet.ncard + X.ncard
    rw [hJedge]
    have hle : X.ncard ≤ H.sub.edgeSet.ncard := Set.ncard_le_ncard hXsub
    rw [Set.ncard_sdiff hXsub]
    omega
  have hD : distinguishedCount F H = distinguishedCount F J + FX.ncard := by
    change (H.sub.edgeSet ∩ ((F : Set (Sym2 V)))).ncard =
      (J.sub.edgeSet ∩ ((F : Set (Sym2 V)))).ncard + FX.ncard
    rw [hJedge]
    have hset : (H.sub.edgeSet \ X) ∩ ((F : Set (Sym2 V))) =
        (H.sub.edgeSet ∩ ((F : Set (Sym2 V)))) \ FX := by
      ext e
      simp [FX]
      tauto
    rw [hset]
    have hsub : FX ⊆ H.sub.edgeSet ∩ ((F : Set (Sym2 V))) := by
      intro e he
      exact ⟨hXsub he.2, he.1⟩
    rw [Set.ncard_sdiff hsub]
    have hle : FX.ncard ≤ (H.sub.edgeSet ∩ ((F : Set (Sym2 V)))).ncard :=
      Set.ncard_le_ncard hsub
    omega
  have hV : vertexCount H = vertexCount J + (H.sub.verts \ J.sub.verts).ncard := by
    have hsub : J.sub.verts ⊆ H.sub.verts := hJle.1.1
    have hle : J.sub.verts.ncard ≤ H.sub.verts.ncard := Set.ncard_le_ncard hsub
    change H.sub.verts.ncard = J.sub.verts.ncard + (H.sub.verts \ J.sub.verts).ncard
    rw [Set.ncard_sdiff hsub]
    omega
  have hRankH : stampedRank F H + vertexCount H =
      edgeCount H + 1 + distinguishedCount F H := by
    rw [stampedRank]
    exact Nat.sub_add_cancel hvH
  have hRankJ : stampedRank F J + vertexCount J =
      edgeCount J + 1 + distinguishedCount F J := by
    rw [stampedRank]
    exact Nat.sub_add_cancel hvJ
  have hRH : stampedRank F H + vertexCount H =
      (stampedRank F J + vertexCount J) + X.ncard + FX.ncard := by
    rw [hRankH, hRankJ, hE, hD]
    omega
  have hFX : FX.ncard = (((F : Set (Sym2 V)) ∩ X).ncard) := rfl
  rw [hFX] at hRH hD
  omega

lemma mem_exteriorSubgraph_verts_of_reachable
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (v : C) {x : (H : StampedSubgraph G S).sub.verts}
    (hreach : (outsideBlockGraph (H : StampedSubgraph G S) C).Reachable x v.1) :
    (x : V) ∈ (exteriorSubgraph (H : StampedSubgraph G S) C v).verts := by
  classical
  let B := outsideBlockGraph (H : StampedSubgraph G S) C
  let K := B.connectedComponentMk v.1
  have hKx : x ∈ K.supp := by
    have hcomp : B.connectedComponentMk x = K :=
      SimpleGraph.ConnectedComponent.sound hreach
    exact (K.mem_supp_iff x).mpr hcomp
  refine ⟨⟨x, hKx⟩, ?_, ?_⟩
  · simp
  · rfl

lemma exists_incident_edge_ne {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (v : α) (eC : Sym2 α) (hdeg : 2 ≤ G.degree v) :
    ∃ e' ∈ G.incidenceFinset v, e' ≠ eC := by
  classical
  let I := G.incidenceFinset v
  have hIcard : I.card = G.degree v := by
    dsimp only [I]
    exact SimpleGraph.card_incidenceFinset_eq_degree G v
  have hIcard2 : 2 ≤ I.card := by omega
  by_cases hmem : eC ∈ I
  · have hcard' : 1 ≤ (I.erase eC).card := by
      rw [Finset.card_erase_of_mem hmem]
      omega
    obtain ⟨e', he'⟩ := Finset.card_pos.mp (by omega : 0 < (I.erase eC).card)
    exact ⟨e', (Finset.mem_erase.mp he').2, (Finset.mem_erase.mp he').1⟩
  · obtain ⟨e', he'⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    exact ⟨e', he', fun h => hmem (h ▸ he')⟩

lemma blockVertex_mem_largeBlockJ_some_inr_verts
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C)
    (eM : ((C.toSimpleGraph).induce Uᶜ).edgeSet)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (v : C) :
    (v.1.1 : V) ∈ (largeBlockJ (H : StampedSubgraph G S) C M U
      (some (Sum.inr eM))).sub.verts := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let eC := chainBaseEdge (C.toSimpleGraph) U eM
  let J := (largeBlockJ Ssub C M U (some (Sum.inr eM))).sub
  have hdeg : 2 ≤ C.toSimpleGraph.degree v :=
    blockComponent_degree_ge_two Ssub C hEdge v
  obtain ⟨e', he'I, he'ne⟩ := exists_incident_edge_ne (C.toSimpleGraph) v eC hdeg
  have hinc := SimpleGraph.mem_incidenceFinset.mp he'I
  have he'edge : e' ∈ C.toSimpleGraph.edgeSet := hinc.1
  have hv_e' : v ∈ e' := hinc.2
  let eImg : Sym2 V := Sym2.map (fun u : C => (u.1.1 : V)) e'
  have heImg_block : eImg ∈ blockEdgeSetV Ssub C := ⟨e', he'edge, rfl⟩
  have heImg_H : eImg ∈ Ssub.sub.edgeSet := blockEdgeSetV_subset_H Ssub C heImg_block
  have heImg_ne : eImg ≠ Sym2.map (fun u : C => (u.1.1 : V)) eC := by
    intro h
    apply he'ne
    exact Sym2.map.injective (blockVertexMap_injective Ssub C) h
  have heImg_J : eImg ∈ J.edgeSet := by
    rw [largeBlockJ_edgeSet, largeBlockCoordEdges_some_inr]
    exact ⟨heImg_H, heImg_ne⟩
  have hv_eImg : (v.1.1 : V) ∈ eImg := by
    change (v.1.1 : V) ∈ Sym2.map (fun u : C => (u.1.1 : V)) e'
    exact Sym2.mem_map.mpr ⟨v, hv_e', rfl⟩
  exact SimpleGraph.Subgraph.mem_verts_of_mem_edge heImg_J hv_eImg




lemma exteriorSubgraph_le_largeBlockJ_some_inr
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C)
    (eM : ((C.toSimpleGraph).induce Uᶜ).edgeSet)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (v : C) :
    exteriorSubgraph (H : StampedSubgraph G S) C v ≤
      (largeBlockJ (H : StampedSubgraph G S) C M U
        (some (Sum.inr eM))).sub := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let eC := chainBaseEdge (C.toSimpleGraph) U eM
  let J := (largeBlockJ Ssub C M U (some (Sum.inr eM))).sub
  apply exteriorSubgraph_le_of Ssub C v J
  · exact blockVertex_mem_largeBlockJ_some_inr_verts H C M U eM hEdge v
  · intro e he
    rw [largeBlockJ_edgeSet, largeBlockCoordEdges_some_inr]
    refine ⟨exteriorEdgeSet_subset_H Ssub C v he, ?_⟩
    have hdisj := exteriorEdgeSet_disjoint_blockChainEdgesV Ssub C U v (Sum.inr eM)
    have hnot : e ∉ blockChainEdgesV Ssub C U (Sum.inr eM) :=
      (Set.disjoint_left.mp hdisj) he
    have hblockChain : blockChainEdgesV Ssub C U (Sum.inr eM) =
        {Sym2.map (fun v : C => (v.1.1 : V)) eC} := by
      simp [blockChainEdgesV, chainEdges_inr, eC]
      rfl
    simpa [hblockChain] using hnot




lemma largeBlockJ_some_inr_verts_eq
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C)
    (eM : ((C.toSimpleGraph).induce Uᶜ).edgeSet)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    (largeBlockJ (H : StampedSubgraph G S) C M U
      (some (Sum.inr eM))).sub.verts =
      (H : StampedSubgraph G S).sub.verts := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let J := (largeBlockJ Ssub C M U (some (Sum.inr eM))).sub
  apply Set.Subset.antisymm
  · intro x hx
    exact (largeBlockJ_le Ssub C M U (some (Sum.inr eM))).1.1 hx
  · intro x hx
    let xv : Ssub.sub.verts := ⟨x, hx⟩
    obtain ⟨v, hreach⟩ := exterior_component_contains_block_vertex H C xv
    have hxExt : x ∈ (exteriorSubgraph Ssub C v).verts := by
      have h := mem_exteriorSubgraph_verts_of_reachable H C v hreach
      simpa using h
    exact (exteriorSubgraph_le_largeBlockJ_some_inr H C M U eM hEdge v).1 hxExt

lemma largeBlockJ_some_inr_rank
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C)
    (eM : ((C.toSimpleGraph).induce Uᶜ).edgeSet)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    stampedRank F (largeBlockJ (H : StampedSubgraph G S) C M U
      (some (Sum.inr eM))) +
      (if Sym2.map (fun v : C => (v.1.1 : V))
          (chainBaseEdge (C.toSimpleGraph) U eM) ∈ F then 2 else 1)
      = stampedRank F (H : StampedSubgraph G S) := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let eC := chainBaseEdge (C.toSimpleGraph) U eM
  let eImg : Sym2 V := Sym2.map (fun v : C => (v.1.1 : V)) eC
  let X : Set (Sym2 V) := largeBlockCoordEdges Ssub C M U (some (Sum.inr eM))
  let J : StampedSubgraph G S := largeBlockJ Ssub C M U (some (Sum.inr eM))
  have hJle : J ≤ Ssub := largeBlockJ_le Ssub C M U (some (Sum.inr eM))
  have hJedge : J.sub.edgeSet = Ssub.sub.edgeSet \ X := by
    simpa [J, X] using largeBlockJ_edgeSet Ssub C M U (some (Sum.inr eM))
  have hXsub : X ⊆ Ssub.sub.edgeSet := by
    change largeBlockCoordEdges Ssub C M U (some (Sum.inr eM)) ⊆ Ssub.sub.edgeSet
    rw [largeBlockCoordEdges_some_inr, Set.singleton_subset_iff]
    have heC_mem : eC ∈ C.toSimpleGraph.edgeSet := chainBaseEdge_mem (C.toSimpleGraph) U eM
    exact blockEdgeSetV_subset_H Ssub C ⟨eC, heC_mem, rfl⟩
  have hverts : J.sub.verts = Ssub.sub.verts := by
    simpa [J, Ssub] using largeBlockJ_some_inr_verts_eq H C M U eM hEdge
  have hrem : (Ssub.sub.verts \ J.sub.verts).ncard = 0 := by
    rw [hverts]
    simp
  have hXcard : X.ncard = 1 := by
    change (largeBlockCoordEdges Ssub C M U (some (Sum.inr eM))).ncard = 1
    rw [largeBlockCoordEdges_some_inr]
    simp
  have hFX : (((F : Set (Sym2 V)) ∩ X).ncard) = if eImg ∈ F then 1 else 0 := by
    change (((F : Set (Sym2 V)) ∩
      largeBlockCoordEdges Ssub C M U (some (Sum.inr eM))).ncard) = if eImg ∈ F then 1 else 0
    rw [largeBlockCoordEdges_some_inr]
    change (((F : Set (Sym2 V)) ∩ {eImg}).ncard) = if eImg ∈ F then 1 else 0
    by_cases h : eImg ∈ F <;> simp [h]
  have hvH : vertexCount Ssub ≤ edgeCount Ssub + 1 + distinguishedCount F Ssub := by
    have h := vertexCount_le_edgeCount_add_one H
    have h' : vertexCount Ssub ≤ edgeCount Ssub + 1 := by simpa using h
    omega
  have hconnJ : J.sub.Connected := by
    simpa [J, Ssub] using largeBlockJ_some_inr_connected H C M U eM hGconn hnoBridge hEdge
  let Jconn : ConnStampedSubgraph G S := ConnStampedSubgraph.mk J hconnJ
  have hvJ : vertexCount J ≤ edgeCount J + 1 + distinguishedCount F J := by
    have h := vertexCount_le_edgeCount_add_one Jconn
    change vertexCount J ≤ edgeCount J + 1 at h
    omega
  have hdrop := stampedRank_sub_complement F Ssub J X hJle hJedge hXsub hvH hvJ
  rw [hrem, hXcard, hFX] at hdrop
  change stampedRank F J + (if eImg ∈ F then 2 else 1) = stampedRank F Ssub
  by_cases hF : eImg ∈ F
  · simp [hF] at hdrop
    simp [hF]
    omega
  · simp [hF] at hdrop
    simp [hF]
    omega

lemma exteriorSubgraph_verts_ncard
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (v : C) :
    (exteriorSubgraph (H : StampedSubgraph G S) C v).verts.ncard =
      Nat.card (exteriorComponent H C v) := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let K := exteriorComponent H C v
  have hInj : Function.Injective (fun u : K => (u.1.1 : V)) := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact h
  change ((fun u : K => (u.1.1 : V)) '' Set.univ).ncard = Nat.card K
  rw [Set.ncard_image_of_injective Set.univ hInj, Set.ncard_univ]

lemma exteriorSubgraph_verts_disjoint
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    {v w : C} (hvw : v ≠ w) :
    Disjoint (exteriorSubgraph (H : StampedSubgraph G S) C v).verts
      (exteriorSubgraph (H : StampedSubgraph G S) C w).verts := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let B := outsideBlockGraph Ssub C
  rw [Set.disjoint_left]
  intro x hxv hxw
  rcases hxv with ⟨u, -, hux⟩
  rcases hxw with ⟨u', -, hu'x⟩
  have hval : u.1.1 = u'.1.1 := hux.trans hu'x.symm
  have hsub : u.1 = u'.1 := Subtype.ext hval
  have hu'Kv : u'.1 ∈ B.connectedComponentMk v.1 := by
    rw [← hsub]
    exact u.2
  have hu'Kw : u'.1 ∈ B.connectedComponentMk w.1 := u'.2
  have hKv : B.connectedComponentMk u'.1 = B.connectedComponentMk v.1 :=
    ((B.connectedComponentMk v.1).mem_supp_iff u'.1).mp hu'Kv
  have hKw : B.connectedComponentMk u'.1 = B.connectedComponentMk w.1 :=
    ((B.connectedComponentMk w.1).mem_supp_iff u'.1).mp hu'Kw
  have hK : exteriorComponent H C v = exteriorComponent H C w := by
    change B.connectedComponentMk v.1 = B.connectedComponentMk w.1
    rw [← hKv, hKw]
  have := (exteriorComponent_bijective H C).1 hK
  exact hvw this

lemma H_verts_eq_iUnion_exteriorSubgraph
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent) :
    (H : StampedSubgraph G S).sub.verts =
      Set.iUnion (fun v : C => (exteriorSubgraph (H : StampedSubgraph G S) C v).verts) := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  ext x
  constructor
  · intro hx
    let xv : Ssub.sub.verts := ⟨x, hx⟩
    obtain ⟨v, hreach⟩ := exterior_component_contains_block_vertex H C xv
    have hxext : x ∈ (exteriorSubgraph Ssub C v).verts := by
      have h := mem_exteriorSubgraph_verts_of_reachable H C v hreach
      simpa using h
    exact Set.mem_iUnion.mpr ⟨v, hxext⟩
  · intro hx
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨v, hv⟩
    rcases hv with ⟨u, -, hux⟩
    rw [← hux]
    exact u.1.2

lemma positiveExteriorVertices_subset_blockBasicMarks
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent) :
    positiveExteriorVertices F H C ⊆ blockBasicMarks F H C := by
  intro x hx
  simp [blockBasicMarks]
  exact Or.inr (Or.inr hx)

lemma exteriorRank_eq_zero_of_not_mem_marks
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C)
    (hMsub : blockBasicMarks F H C ⊆ M)
    {v : C} (hv : v ∉ M) :
    exteriorRank F (H : StampedSubgraph G S) C (exteriorComponent H C v) = 0 := by
  classical
  have hvnotPos : v ∉ positiveExteriorVertices F H C := by
    intro hpos
    exact hv (hMsub (positiveExteriorVertices_subset_blockBasicMarks F H C hpos))
  have hnotpos : ¬ 0 < exteriorRank F (H : StampedSubgraph G S) C
      (exteriorComponent H C v) := by
    intro hpos
    apply hvnotPos
    change v ∈ Finset.univ.filter (fun v : C =>
      0 < exteriorRank F (H : StampedSubgraph G S) C (exteriorComponent H C v))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
  omega

lemma exteriorDistinguished_eq_zero_and_edgeSet_ncard_of_rank_zero
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (K : (outsideBlockGraph (H : StampedSubgraph G S) C).ConnectedComponent)
    (hrank : exteriorRank F (H : StampedSubgraph G S) C K = 0) :
    exteriorDistinguished F (H : StampedSubgraph G S) C K = 0 ∧
      K.toSimpleGraph.edgeSet.ncard = Nat.card K - 1 := by
  classical
  let Hs := (H : StampedSubgraph G S)
  let e := K.toSimpleGraph.edgeSet.ncard
  let v := Nat.card K
  let d := exteriorDistinguished F Hs C K
  have hvLe : v ≤ e + 1 := by
    dsimp [e, v]
    exact card_le_edgeSet_ncard_add_one_of_connected K.toSimpleGraph
      (SimpleGraph.ConnectedComponent.connected_toSimpleGraph K)
  have hrank' : e + 1 + d - v = 0 := by
    simpa [e, v, d, exteriorRank] using hrank
  have hsub : e + 1 + d - v = (e + 1 - v) + d := by omega
  have hzero : (e + 1 - v) + d = 0 := by
    rw [← hsub]
    exact hrank'
  have hd : d = 0 := (Nat.add_eq_zero.mp hzero).2
  have hev : e + 1 - v = 0 := (Nat.add_eq_zero.mp hzero).1
  have he : e = v - 1 := by omega
  constructor
  · exact hd
  · exact he

lemma ncard_iUnion_of_pairwise_disjoint {α ι : Type*} [Fintype ι]
    (f : ι → Set α) (hf : ∀ i, (f i).Finite)
    (hdisj : Pairwise (fun i j => Disjoint (f i) (f j))) :
    (Set.iUnion f).ncard = ∑ i, (f i).ncard := by
  rw [Set.ncard_iUnion_of_finite (s := f) hf (by simpa [Function.onFun] using hdisj)]
  exact finsum_eq_sum_of_fintype _

lemma exteriorEdgeSet_ncard
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (v : C) :
    (exteriorEdgeSet (H : StampedSubgraph G S) C v).ncard =
      (exteriorComponent H C v).toSimpleGraph.edgeSet.ncard := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let K := exteriorComponent H C v
  have hInjV : Function.Injective (fun x : K => (x.1.1 : V)) := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact h
  have hInjE : Function.Injective (Sym2.map (fun x : K => (x.1.1 : V))) :=
    Sym2.map.injective hInjV
  change (Sym2.map (fun x : K => (x.1.1 : V)) '' K.toSimpleGraph.edgeSet).ncard =
    K.toSimpleGraph.edgeSet.ncard
  exact Set.ncard_image_of_injective _ hInjE

lemma exteriorSubgraph_verts_subset_largeBlockJ_some_inl
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (K : ((C.toSimpleGraph).induce U).ConnectedComponent)
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (v : C) (hv : v ∈ componentComplementSet (C.toSimpleGraph) U K) :
    (exteriorSubgraph (H : StampedSubgraph G S) C v).verts ⊆
      (largeBlockJ (H : StampedSubgraph G S) C M U
        (some (Sum.inl K))).sub.verts := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let Sset : Set C := componentComplementSet (C.toSimpleGraph) U K
  let J := (largeBlockJ Ssub C M U (some (Sum.inl K))).sub
  have hMnonempty : M.Nonempty := Finset.card_pos.mp (by omega : 0 < M.card)
  have hMsub : (M : Set C) ⊆ Sset := by
    intro m hm
    show m ∉ componentVertices (C.toSimpleGraph) U K
    intro hmS
    have hmU : m ∈ U := componentVertices_subset (C.toSimpleGraph) U K hmS
    have hmnotU : m ∉ U := by
      rw [hU]
      simpa using hm
    exact hmnotU hmU
  have hTwoS : 2 ≤ Nat.card Sset :=
    two_le_natCard_of_finset_subset M Sset hMsub hMcard
  have hSconn : (C.toSimpleGraph.induce Sset).Connected := by
    change (C.toSimpleGraph.induce (componentVertices (C.toSimpleGraph) U K)ᶜ).Connected
    exact chain_component_complement_connected (C.toSimpleGraph) M U hU
      hMnonempty hGconn hnoBridge hdeg K
  intro x hx
  rcases exteriorSubgraph_verts_root_or_incident Ssub C v hx with hroot | ⟨e, he, hxe⟩
  · subst x
    let vS : Sset := ⟨v, by simpa [Sset, componentComplementSet] using hv⟩
    obtain ⟨w, huw⟩ := vertex_incident_of_connected_two
      (C.toSimpleGraph.induce Sset) hSconn hTwoS vS
    have heK0 : s((vS.1.1 : V), (w.1.1 : V)) ∈
        (inducedBlockSubgraph Ssub C Sset).edgeSet := by
      rw [inducedBlockSubgraph, graphImageSubgraph_edgeSet]
      refine ⟨s(vS, w), ?_, ?_⟩
      · exact (SimpleGraph.mem_edgeSet
          (G := C.toSimpleGraph.induce Sset)).mpr huw
      · simp
    have heJ : s((vS.1.1 : V), (w.1.1 : V)) ∈ J.edgeSet := by
      change s((vS.1.1 : V), (w.1.1 : V)) ∈
        (largeBlockJ Ssub C M U (some (Sum.inl K))).sub.edgeSet
      rw [largeBlockJ_edgeSet, largeBlockCoordEdges_some_inl]
      have heBlock : s((vS.1.1 : V), (w.1.1 : V)) ∈ blockEdgeSetV Ssub C :=
        inducedBlockSubgraph_edgeSet_subset_blockEdgeSetV Ssub C Sset heK0
      refine ⟨blockEdgeSetV_subset_H Ssub C heBlock, ?_⟩
      intro hmem
      rw [Set.mem_union] at hmem
      rcases hmem with hBC | hExt
      · exact (Set.disjoint_left.mp
          (inducedBlockSubgraph_disjoint_blockChainEdgesV_inl Ssub C U K)) heK0 hBC
      · exact (Set.disjoint_left.mp
          (inducedBlockSubgraph_disjoint_chainExteriorEdges Ssub C Sset U
            (Sum.inl K))) heK0 hExt
    exact SimpleGraph.Subgraph.mem_verts_of_mem_edge heJ (Sym2.mem_mk_left _ _)
  · have heExt : e ∈ exteriorEdgeSet Ssub C v := by
      have h := he
      rw [exteriorSubgraph_edgeSet] at h
      exact h
    have heH : e ∈ Ssub.sub.edgeSet := exteriorEdgeSet_subset_H Ssub C v heExt
    have hv_not : v ∉ componentVertices (C.toSimpleGraph) U K := by
      simpa [Sset, componentComplementSet] using hv
    have hnotBlock : e ∉ blockChainEdgesV Ssub C U (Sum.inl K) :=
      (Set.disjoint_left.mp
        (exteriorEdgeSet_disjoint_blockChainEdgesV Ssub C U v (Sum.inl K))) heExt
    have hnotExt : e ∉ chainExteriorEdges Ssub C U (Sum.inl K) := by
      have hdisj := exteriorEdgeSet_disjoint_iUnion H C
        (componentVertices (C.toSimpleGraph) U K) hv_not
      have hnotUnion := (Set.disjoint_left.mp hdisj) heExt
      simpa [chainExteriorEdges, chainInteriorVertices] using hnotUnion
    have heJ : e ∈ J.edgeSet := by
      change e ∈ (largeBlockJ Ssub C M U (some (Sum.inl K))).sub.edgeSet
      rw [largeBlockJ_edgeSet, largeBlockCoordEdges_some_inl]
      refine ⟨heH, ?_⟩
      intro hmem
      rw [Set.mem_union] at hmem
      rcases hmem with hBC | hExt
      · exact hnotBlock hBC
      · exact hnotExt hExt
    exact SimpleGraph.Subgraph.mem_verts_of_mem_edge heJ hxe




lemma largeBlockJ_some_inl_verts_eq
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (K : ((C.toSimpleGraph).induce U).ConnectedComponent)
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    (largeBlockJ (H : StampedSubgraph G S) C M U
      (some (Sum.inl K))).sub.verts =
      Set.iUnion (fun v : componentComplementSet (C.toSimpleGraph) U K =>
        (exteriorSubgraph (H : StampedSubgraph G S) C v.1).verts) := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  ext x
  constructor
  · intro hx
    rcases largeBlockJ_some_inl_cover H C M U hU K hx with hx0 | ⟨v, hv, hxv⟩
    · rcases hx0 with ⟨u, -, rfl⟩
      exact Set.mem_iUnion.mpr
        ⟨u, exteriorSubgraph_self_mem_verts Ssub C u.1⟩
    · exact Set.mem_iUnion.mpr ⟨⟨v, hv⟩, hxv⟩
  · intro hx
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨v, hv⟩
    exact (exteriorSubgraph_verts_subset_largeBlockJ_some_inl H C M U hU K
      hMcard hGconn hnoBridge hdeg hEdge v.1 v.2) hv

lemma out_mem_or_iff {α : Type*} (e : Sym2 α) (S : Set α) :
    (e.out.1 ∈ S ∨ e.out.2 ∈ S) ↔ ∃ x ∈ e, x ∈ S := by
  constructor
  · rintro (h | h)
    · exact ⟨e.out.1, Sym2.out_fst_mem e, h⟩
    · exact ⟨e.out.2, Sym2.out_snd_mem e, h⟩
  · rintro ⟨x, hxe, hxS⟩
    have hxout : x = e.out.1 ∨ x = e.out.2 := (sym2_mem_out_iff e x).mp hxe
    rcases hxout with h | h
    · left
      rw [← h]
      exact hxS
    · right
      rw [← h]
      exact hxS

lemma chainEdges_inl_eq_union {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U : Set α) (K : (G.induce U).ConnectedComponent) :
    chainEdges G U (Sum.inl K) =
      Sym2.map (fun x : componentVertices G U K => x.1) ''
          (G.induce (componentVertices G U K)).edgeSet ∪
        (G.between (componentVertices G U K) (componentVertices G U K)ᶜ).edgeSet := by
  classical
  let S := componentVertices G U K
  ext e
  induction e using Sym2.ind with
  | _ a b =>
      have himg : s(a, b) ∈ Sym2.map (fun x : S => x.1) '' (G.induce S).edgeSet ↔
          G.Adj a b ∧ a ∈ S ∧ b ∈ S := by
        rw [image_induce_edgeSet_eq_edgesWithin G S]
        constructor
        · rintro ⟨he, hout1, hout2⟩
          refine ⟨(SimpleGraph.mem_edgeSet (G := G)).mp he, ?_, ?_⟩
          · have hmem : a ∈ (s(a, b) : Sym2 α) := Sym2.mem_mk_left a b
            have hout : a = (s(a, b)).out.1 ∨ a = (s(a, b)).out.2 :=
              (sym2_mem_out_iff (s(a, b)) a).mp hmem
            rcases hout with h | h
            · rw [h]
              exact hout1
            · rw [h]
              exact hout2
          · have hmem : b ∈ (s(a, b) : Sym2 α) := Sym2.mem_mk_right a b
            have hout : b = (s(a, b)).out.1 ∨ b = (s(a, b)).out.2 :=
              (sym2_mem_out_iff (s(a, b)) b).mp hmem
            rcases hout with h | h
            · rw [h]
              exact hout1
            · rw [h]
              exact hout2
        · rintro ⟨hAdj, ha, hb⟩
          refine ⟨(SimpleGraph.mem_edgeSet (G := G)).mpr hAdj, ?_, ?_⟩
          · have hmem : (s(a, b)).out.1 ∈ (s(a, b) : Sym2 α) :=
              Sym2.out_fst_mem (s(a, b))
            have hout : (s(a, b)).out.1 = a ∨ (s(a, b)).out.1 = b :=
              Sym2.mem_iff.mp hmem
            rcases hout with h | h
            · rw [h]
              exact ha
            · rw [h]
              exact hb
          · have hmem : (s(a, b)).out.2 ∈ (s(a, b) : Sym2 α) :=
              Sym2.out_snd_mem (s(a, b))
            have hout : (s(a, b)).out.2 = a ∨ (s(a, b)).out.2 = b :=
              Sym2.mem_iff.mp hmem
            rcases hout with h | h
            · rw [h]
              exact ha
            · rw [h]
              exact hb
      have hbetween : s(a, b) ∈ (G.between S Sᶜ).edgeSet ↔
          G.Adj a b ∧ ((a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S)) := by
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.between_adj]
        simp [Set.mem_compl_iff]
      have hchain : s(a, b) ∈ chainEdges G U (Sum.inl K) ↔
          G.Adj a b ∧ (a ∈ S ∨ b ∈ S) := by
        rw [chainEdges]
        change (s(a, b) ∈ G.edgeSet ∧
            ((s(a, b)).out.1 ∈ S ∨ (s(a, b)).out.2 ∈ S)) ↔
          G.Adj a b ∧ (a ∈ S ∨ b ∈ S)
        rw [SimpleGraph.mem_edgeSet (G := G)]
        constructor
        · rintro ⟨hAdj, hout⟩
          refine ⟨hAdj, ?_⟩
          have hex : ∃ x ∈ (s(a, b) : Sym2 α), x ∈ S :=
            (out_mem_or_iff (s(a, b)) S).mp hout
          rcases hex with ⟨x, hx, hxS⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact Or.inl hxS
          · exact Or.inr hxS
        · rintro ⟨hAdj, ha | hb⟩
          · exact ⟨hAdj, (out_mem_or_iff (s(a, b)) S).mpr
              ⟨a, Sym2.mem_mk_left a b, ha⟩⟩
          · exact ⟨hAdj, (out_mem_or_iff (s(a, b)) S).mpr
              ⟨b, Sym2.mem_mk_right a b, hb⟩⟩
      rw [Set.mem_union, hchain, himg, hbetween]
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]

lemma chainEdges_inl_ncard
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (M : Finset α) (U : Set α) (hU : U = {x | x ∉ M})
    (hMnonempty : M.Nonempty) (hGconn : G.Connected)
    (hdeg : ∀ v : α, v ∉ M → G.degree v = 2)
    (K : (G.induce U).ConnectedComponent) :
    (chainEdges G U (Sum.inl K)).ncard =
      Nat.card (componentVertices G U K) + 1 := by
  classical
  let S := componentVertices G U K
  rw [chainEdges_inl_eq_union]
  change (Sym2.map (fun x : S => x.1) '' (G.induce S).edgeSet ∪
      (G.between S Sᶜ).edgeSet).ncard = Nat.card S + 1
  have hdisj : Disjoint (Sym2.map (fun x : S => x.1) '' (G.induce S).edgeSet)
      (G.between S Sᶜ).edgeSet := by
    rw [Set.disjoint_left]
    intro e heInt heBetw
    induction e using Sym2.ind with
    | _ a b =>
        rw [image_induce_edgeSet_eq_edgesWithin G S] at heInt
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.between_adj] at heBetw
        have haS : a ∈ S := by
          have hmem : a ∈ (s(a, b) : Sym2 α) := Sym2.mem_mk_left a b
          have hout : a = (s(a, b)).out.1 ∨ a = (s(a, b)).out.2 :=
            (sym2_mem_out_iff (s(a, b)) a).mp hmem
          rcases hout with h | h
          · rw [h]
            exact heInt.2.1
          · rw [h]
            exact heInt.2.2
        have hbS : b ∈ S := by
          have hmem : b ∈ (s(a, b) : Sym2 α) := Sym2.mem_mk_right a b
          have hout : b = (s(a, b)).out.1 ∨ b = (s(a, b)).out.2 :=
            (sym2_mem_out_iff (s(a, b)) b).mp hmem
          rcases hout with h | h
          · rw [h]
            exact heInt.2.1
          · rw [h]
            exact heInt.2.2
        rcases heBetw.2 with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact hb hbS
        · exact ha haS
  rw [Set.ncard_union_eq hdisj]
  have himg : (Sym2.map (fun x : S => x.1) '' (G.induce S).edgeSet).ncard =
      Nat.card S - 1 := by
    have hInjV : Function.Injective (fun x : S => x.1) := Subtype.val_injective
    have hInjE : Function.Injective (Sym2.map (fun x : S => x.1)) :=
      Sym2.map.injective hInjV
    rw [Set.ncard_image_of_injective _ hInjE]
    rw [induce_componentVertices_edgeSet_ncard G U K]
    rw [component_edgeSet_ncard_eq_card_sub_one G M U hU hMnonempty hGconn K hdeg]
    rw [natCard_componentVertices G U K]
  have hbetween : (G.between S Sᶜ).edgeSet.ncard = 2 := by
    have h := component_between_edgeFinset_card_eq_two G M U hU hMnonempty hGconn hdeg K
    have hcard : (G.between S Sᶜ).edgeSet.ncard =
        (G.between S Sᶜ).edgeFinset.card := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      rw [← SimpleGraph.edgeFinset_card]
    rw [hcard, h]
  rw [himg, hbetween]
  have hSpos : 1 ≤ Nat.card S := one_le_natCard_componentVertices G U K
  omega

lemma largeBlockJ_some_inl_removed_verts
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (K : ((C.toSimpleGraph).induce U).ConnectedComponent)
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    ((H : StampedSubgraph G S).sub.verts \
      (largeBlockJ (H : StampedSubgraph G S) C M U
        (some (Sum.inl K))).sub.verts) =
      Set.iUnion (fun v : {v : C // v ∈ componentVertices (C.toSimpleGraph) U K} =>
        (exteriorSubgraph (H : StampedSubgraph G S) C v.1).verts) := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hxH, hxNotJ⟩
    rw [H_verts_eq_iUnion_exteriorSubgraph H C] at hxH
    rw [Set.mem_iUnion] at hxH
    rcases hxH with ⟨v, hv⟩
    have hvNotS : v ∉ componentComplementSet (C.toSimpleGraph) U K := by
      intro hvS
      apply hxNotJ
      rw [largeBlockJ_some_inl_verts_eq H C M U hU K hMcard hGconn hnoBridge hdeg hEdge]
      rw [Set.mem_iUnion]
      exact ⟨⟨v, hvS⟩, hv⟩
    have hvS_K : v ∈ componentVertices (C.toSimpleGraph) U K := by
      by_contra h
      apply hvNotS
      simpa [componentComplementSet] using h
    rw [Set.mem_iUnion]
    exact ⟨⟨v, hvS_K⟩, hv⟩
  · intro hx
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨v, hv⟩
    constructor
    · rw [H_verts_eq_iUnion_exteriorSubgraph H C]
      rw [Set.mem_iUnion]
      exact ⟨v.1, hv⟩
    · intro hxJ
      rw [largeBlockJ_some_inl_verts_eq H C M U hU K hMcard hGconn hnoBridge hdeg hEdge] at hxJ
      rw [Set.mem_iUnion] at hxJ
      rcases hxJ with ⟨w, hw⟩
      have hne : v.1 ≠ w.1 := by
        intro h
        have hvComp : v.1 ∈ componentComplementSet (C.toSimpleGraph) U K := by
          rw [h]
          exact w.2
        have hvS_K : v.1 ∈ componentVertices (C.toSimpleGraph) U K := v.2
        have hnot : v.1 ∉ componentVertices (C.toSimpleGraph) U K := by
          simpa [componentComplementSet] using hvComp
        exact hnot hvS_K
      have hdisj := exteriorSubgraph_verts_disjoint H C hne
      exact Set.disjoint_left.mp hdisj hv hw

lemma blockChainEdgesV_ncard (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (U : Set C)
    (i : ChainIndex (C.toSimpleGraph) U) :
    (blockChainEdgesV H C U i).ncard = (chainEdges (C.toSimpleGraph) U i).ncard := by
  classical
  have hInj : Function.Injective (Sym2.map (fun v : C => (v.1.1 : V))) :=
    Sym2.map.injective (blockVertexMap_injective H C)
  change (Sym2.map (fun v : C => (v.1.1 : V)) '' chainEdges (C.toSimpleGraph) U i).ncard =
    (chainEdges (C.toSimpleGraph) U i).ncard
  exact Set.ncard_image_of_injective _ hInj

lemma chainExteriorEdges_inl_ncard
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (K : ((C.toSimpleGraph).induce U).ConnectedComponent)
    (hMsub : blockBasicMarks F H C ⊆ M) :
    (chainExteriorEdges (H : StampedSubgraph G S) C U (Sum.inl K)).ncard =
      ∑ v : {v : C // v ∈ componentVertices (C.toSimpleGraph) U K},
        (Nat.card (exteriorComponent H C v.1) - 1) := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let I := {v : C // v ∈ componentVertices (C.toSimpleGraph) U K}
  have hset : chainExteriorEdges Ssub C U (Sum.inl K) =
      Set.iUnion (fun v : I => exteriorEdgeSet Ssub C v.1) := by
    ext e
    rw [mem_chainExteriorEdges_inl_iff]
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨v, hvS, he⟩
      exact ⟨⟨v, hvS⟩, he⟩
    · rintro ⟨v, he⟩
      exact ⟨v.1, v.2, he⟩
  rw [hset]
  rw [ncard_iUnion_of_pairwise_disjoint
    (fun v : I => exteriorEdgeSet Ssub C v.1)
    (by intro v; exact Set.toFinite _)
    (by
      intro v w hvw
      apply exteriorEdgeSet_disjoint H C
      intro h
      apply hvw
      apply Subtype.ext
      exact h)]
  apply Finset.sum_congr rfl
  intro v hv
  rw [exteriorEdgeSet_ncard]
  have hvU : v.1 ∈ U := componentVertices_subset (C.toSimpleGraph) U K v.2
  have hvnotM : v.1 ∉ M := by simpa [hU] using hvU
  have hrank0 : exteriorRank F Ssub C (exteriorComponent H C v.1) = 0 :=
    exteriorRank_eq_zero_of_not_mem_marks F H C M hMsub hvnotM
  exact (exteriorDistinguished_eq_zero_and_edgeSet_ncard_of_rank_zero F H C
    (exteriorComponent H C v.1) hrank0).2

lemma largeBlockJ_some_inl_removed_verts_ncard
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (K : ((C.toSimpleGraph).induce U).ConnectedComponent)
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    ((H : StampedSubgraph G S).sub.verts \
      (largeBlockJ (H : StampedSubgraph G S) C M U
        (some (Sum.inl K))).sub.verts).ncard =
      ∑ v : {v : C // v ∈ componentVertices (C.toSimpleGraph) U K},
        Nat.card (exteriorComponent H C v.1) := by
  classical
  rw [largeBlockJ_some_inl_removed_verts H C M U hU K hMcard hGconn hnoBridge hdeg hEdge]
  rw [ncard_iUnion_of_pairwise_disjoint
    (fun v : {v : C // v ∈ componentVertices (C.toSimpleGraph) U K} =>
      (exteriorSubgraph (H : StampedSubgraph G S) C v.1).verts)
    (by intro v; exact Set.toFinite _)
    (by
      intro v w hvw
      apply exteriorSubgraph_verts_disjoint H C
      intro h
      apply hvw
      apply Subtype.ext
      exact h)]
  apply Finset.sum_congr rfl
  intro v hv
  exact exteriorSubgraph_verts_ncard H C v.1

lemma largeBlockCoordEdges_some_inl_ncard
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (K : ((C.toSimpleGraph).induce U).ConnectedComponent)
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hMsub : blockBasicMarks F H C ⊆ M) :
    (largeBlockCoordEdges (H : StampedSubgraph G S) C M U
      (some (Sum.inl K))).ncard =
      (Nat.card (componentVertices (C.toSimpleGraph) U K) + 1) +
        ∑ v : {v : C // v ∈ componentVertices (C.toSimpleGraph) U K},
          (Nat.card (exteriorComponent H C v.1) - 1) := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  have hMnonempty : M.Nonempty := Finset.card_pos.mp (by omega : 0 < M.card)
  rw [largeBlockCoordEdges_some_inl Ssub C M U K]
  have hdisj : Disjoint (blockChainEdgesV Ssub C U (Sum.inl K))
      (chainExteriorEdges Ssub C U (Sum.inl K)) := by
    have h1 : blockChainEdgesV Ssub C U (Sum.inl K) ⊆ blockEdgeSetV Ssub C :=
      blockChainEdgesV_subset Ssub C U (Sum.inl K)
    have h2 : chainExteriorEdges Ssub C U (Sum.inl K) ⊆ outsideEdgeSetV Ssub C :=
      chainExteriorEdges_subset_outside Ssub C U (Sum.inl K)
    exact Disjoint.mono h1 h2 (blockEdgeSetV_disjoint_outsideEdgeSetV Ssub C)
  rw [Set.ncard_union_eq hdisj]
  rw [blockChainEdgesV_ncard]
  rw [chainEdges_inl_ncard (C.toSimpleGraph) M U hU hMnonempty hGconn hdeg K]
  rw [chainExteriorEdges_inl_ncard F H C M U hU K hMsub]

lemma F_inter_exteriorEdgeSet_ncard
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (v : C) :
    (((F : Set (Sym2 V)) ∩ exteriorEdgeSet (H : StampedSubgraph G S) C v).ncard) =
      exteriorDistinguished F (H : StampedSubgraph G S) C (exteriorComponent H C v) := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let K := exteriorComponent H C v
  let fV : K → V := fun u => (u.1.1 : V)
  let fE : Sym2 K → Sym2 V := Sym2.map fV
  have hInjV : Function.Injective fV := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact h
  have hInjE : Function.Injective fE := Sym2.map.injective hInjV
  let g : Sym2 K → Sym2 V := fun e =>
    Sym2.map (fun y : Ssub.sub.verts => (y : V))
      (Sym2.map (fun x : K => (x : Ssub.sub.verts)) e)
  have hg : g = fE := by
    funext e
    simp [g, fE, fV, Sym2.map_map]
  have hset : ((F : Set (Sym2 V)) ∩ exteriorEdgeSet Ssub C v) =
      fE '' (K.toSimpleGraph.edgeSet ∩ fE ⁻¹' (F : Set (Sym2 V))) := by
    change ((F : Set (Sym2 V)) ∩ (fE '' K.toSimpleGraph.edgeSet)) = _
    rw [Set.inter_comm, ← Set.image_inter_preimage]
  have hdist : exteriorDistinguished F Ssub C K =
      (K.toSimpleGraph.edgeSet ∩ fE ⁻¹' (F : Set (Sym2 V))).ncard := by
    simp only [exteriorDistinguished]
    change (K.toSimpleGraph.edgeSet ∩ {e | g e ∈ F}).ncard =
      (K.toSimpleGraph.edgeSet ∩ fE ⁻¹' (F : Set (Sym2 V))).ncard
    have hsetpre : (K.toSimpleGraph.edgeSet ∩ {e | g e ∈ F}) =
        (K.toSimpleGraph.edgeSet ∩ fE ⁻¹' (F : Set (Sym2 V))) := by
      ext e
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]
      simp [hg]
    rw [hsetpre]
  rw [hset, Set.ncard_image_of_injective _ hInjE]
  exact hdist.symm

lemma F_inter_chainExteriorEdges_ncard_eq_zero
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (K : ((C.toSimpleGraph).induce U).ConnectedComponent)
    (hMsub : blockBasicMarks F H C ⊆ M) :
    (((F : Set (Sym2 V)) ∩
      chainExteriorEdges (H : StampedSubgraph G S) C U (Sum.inl K)).ncard) = 0 := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let I := {v : C // v ∈ componentVertices (C.toSimpleGraph) U K}
  have hset : ((F : Set (Sym2 V)) ∩ chainExteriorEdges Ssub C U (Sum.inl K)) =
      Set.iUnion (fun v : I => (F : Set (Sym2 V)) ∩ exteriorEdgeSet Ssub C v.1) := by
    ext e
    rw [Set.mem_inter_iff, mem_chainExteriorEdges_inl_iff]
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨hF, v, hvS, he⟩
      exact ⟨⟨v, hvS⟩, hF, he⟩
    · rintro ⟨v, hF, he⟩
      exact ⟨hF, v.1, v.2, he⟩
  rw [hset]
  rw [ncard_iUnion_of_pairwise_disjoint
    (fun v : I => (F : Set (Sym2 V)) ∩ exteriorEdgeSet Ssub C v.1)
    (by intro v; exact Set.toFinite _)
    (by
      intro v w hvw
      rw [Set.disjoint_left]
      intro e hev hew
      have hne : v.1 ≠ w.1 := by
        intro h
        apply hvw
        apply Subtype.ext
        exact h
      exact (Set.disjoint_left.mp (exteriorEdgeSet_disjoint H C hne)) hev.2 hew.2)]
  apply Finset.sum_eq_zero
  intro v hv
  rw [F_inter_exteriorEdgeSet_ncard]
  have hvU : v.1 ∈ U := componentVertices_subset (C.toSimpleGraph) U K v.2
  have hvnotM : v.1 ∉ M := by simpa [hU] using hvU
  have hrank0 : exteriorRank F Ssub C (exteriorComponent H C v.1) = 0 :=
    exteriorRank_eq_zero_of_not_mem_marks F H C M hMsub hvnotM
  exact (exteriorDistinguished_eq_zero_and_edgeSet_ncard_of_rank_zero F H C
    (exteriorComponent H C v.1) hrank0).1

lemma blockDistinguishedEndpoints_subset_blockBasicMarks
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent) :
    blockDistinguishedEndpoints F (H : StampedSubgraph G S) C ⊆
      blockBasicMarks F H C := by
  intro x hx
  simp [blockBasicMarks]
  tauto

lemma F_inter_blockChainEdgesV_some_inl_disjoint
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (K : ((C.toSimpleGraph).induce U).ConnectedComponent)
    (hMsub : blockBasicMarks F H C ⊆ M) :
    Disjoint (blockChainEdgesV (H : StampedSubgraph G S) C U (Sum.inl K))
      (F : Set (Sym2 V)) := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  rw [Set.disjoint_left]
  intro e heChain heF
  rw [blockChainEdgesV] at heChain
  rcases heChain with ⟨eC, heCchain, hmap⟩
  have heCedge : eC ∈ C.toSimpleGraph.edgeSet := heCchain.1
  have hcomp : Sym2.map (fun y : Ssub.sub.verts => (y : V))
      (Sym2.map (fun x : C => (x : Ssub.sub.verts)) eC) = e := by
    calc
      Sym2.map (fun y : Ssub.sub.verts => (y : V))
          (Sym2.map (fun x : C => (x : Ssub.sub.verts)) eC)
          = Sym2.map (fun x : C => (x.1.1 : V)) eC := by
            simp [Sym2.map_map]
      _ = e := hmap
  have hmemFinset : eC ∈ blockDistinguishedFinset F H C := by
    simp [blockDistinguishedFinset]
    refine ⟨heCedge, ?_⟩
    rw [hcomp]
    exact heF
  have hmemEndpoints1 : eC.out.1 ∈ blockDistinguishedEndpoints F H C := by
    simp [blockDistinguishedEndpoints]
    exact ⟨eC, hmemFinset, Sym2.out_fst_mem eC⟩
  have hmemEndpoints2 : eC.out.2 ∈ blockDistinguishedEndpoints F H C := by
    simp [blockDistinguishedEndpoints]
    exact ⟨eC, hmemFinset, Sym2.out_snd_mem eC⟩
  rcases heCchain.2 with hout1 | hout2
  · have hblock : eC.out.1 ∈ blockBasicMarks F H C :=
      blockDistinguishedEndpoints_subset_blockBasicMarks F H C hmemEndpoints1
    have hM : eC.out.1 ∈ M := hMsub hblock
    have hUmem : eC.out.1 ∈ U := componentVertices_subset (C.toSimpleGraph) U K hout1
    have hnotM : eC.out.1 ∉ M := by simpa [hU] using hUmem
    exact hnotM hM
  · have hblock : eC.out.2 ∈ blockBasicMarks F H C :=
      blockDistinguishedEndpoints_subset_blockBasicMarks F H C hmemEndpoints2
    have hM : eC.out.2 ∈ M := hMsub hblock
    have hUmem : eC.out.2 ∈ U := componentVertices_subset (C.toSimpleGraph) U K hout2
    have hnotM : eC.out.2 ∉ M := by simpa [hU] using hUmem
    exact hnotM hM

lemma F_inter_largeBlockCoordEdges_some_inl_ncard_eq_zero
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (K : ((C.toSimpleGraph).induce U).ConnectedComponent)
    (hMsub : blockBasicMarks F H C ⊆ M) :
    (((F : Set (Sym2 V)) ∩
      largeBlockCoordEdges (H : StampedSubgraph G S) C M U
        (some (Sum.inl K))).ncard) = 0 := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  rw [largeBlockCoordEdges_some_inl Ssub C M U K]
  have hdisjAB : Disjoint (blockChainEdgesV Ssub C U (Sum.inl K))
      (chainExteriorEdges Ssub C U (Sum.inl K)) := by
    have h1 : blockChainEdgesV Ssub C U (Sum.inl K) ⊆ blockEdgeSetV Ssub C :=
      blockChainEdgesV_subset Ssub C U (Sum.inl K)
    have h2 : chainExteriorEdges Ssub C U (Sum.inl K) ⊆ outsideEdgeSetV Ssub C :=
      chainExteriorEdges_subset_outside Ssub C U (Sum.inl K)
    exact Disjoint.mono h1 h2 (blockEdgeSetV_disjoint_outsideEdgeSetV Ssub C)
  have hdisjF : Disjoint ((F : Set (Sym2 V)) ∩ blockChainEdgesV Ssub C U (Sum.inl K))
      ((F : Set (Sym2 V)) ∩ chainExteriorEdges Ssub C U (Sum.inl K)) := by
    rw [Set.disjoint_left]
    intro e hev hew
    exact (Set.disjoint_left.mp hdisjAB) hev.2 hew.2
  have hblockEmpty : ((F : Set (Sym2 V)) ∩
      blockChainEdgesV Ssub C U (Sum.inl K)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    have hdisjBlock := F_inter_blockChainEdgesV_some_inl_disjoint F H C M U hU K hMsub
    exact (Set.disjoint_left.mp hdisjBlock) he.2 he.1
  have hblock0 : ((F : Set (Sym2 V)) ∩
      blockChainEdgesV Ssub C U (Sum.inl K)).ncard = 0 := by
    rw [hblockEmpty]
    simp
  have hext0 := F_inter_chainExteriorEdges_ncard_eq_zero F H C M U hU K hMsub
  rw [Set.inter_union_distrib_left, Set.ncard_union_eq hdisjF, hblock0, hext0]

lemma one_le_natCard_exteriorComponent
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (v : C) :
    1 ≤ Nat.card (exteriorComponent H C v) := by
  classical
  let K := exteriorComponent H C v
  obtain ⟨x, hx⟩ := K.nonempty_supp
  have hKnonempty : Nonempty K := ⟨⟨x, (K.mem_supp_iff x).mp hx⟩⟩
  haveI : Nonempty K := hKnonempty
  have hpos : 0 < Nat.card K := Nat.card_pos
  change 1 ≤ Nat.card K
  omega

lemma sum_minus_one_eq_sum_sub_card
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (U : Set C) (K : ((C.toSimpleGraph).induce U).ConnectedComponent) :
    Nat.card (componentVertices (C.toSimpleGraph) U K) +
      (∑ v : {v : C // v ∈ componentVertices (C.toSimpleGraph) U K},
        (Nat.card (exteriorComponent H C v.1) - 1)) =
      ∑ v : {v : C // v ∈ componentVertices (C.toSimpleGraph) U K},
        Nat.card (exteriorComponent H C v.1) := by
  classical
  have hcard : Nat.card (componentVertices (C.toSimpleGraph) U K) =
      ∑ v : {v : C // v ∈ componentVertices (C.toSimpleGraph) U K}, (1 : ℕ) := by
    rw [Nat.card_eq_fintype_card]
    simp
  rw [hcard, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  have hpos : 1 ≤ Nat.card (exteriorComponent H C v.1) :=
    one_le_natCard_exteriorComponent H C v.1
  omega

lemma largeBlockJ_some_inl_rank
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (K : ((C.toSimpleGraph).induce U).ConnectedComponent)
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (hMsub : blockBasicMarks F H C ⊆ M) :
    stampedRank F (largeBlockJ (H : StampedSubgraph G S) C M U
      (some (Sum.inl K))) + 1 = stampedRank F (H : StampedSubgraph G S) := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let SK := componentVertices (C.toSimpleGraph) U K
  let X : Set (Sym2 V) := largeBlockCoordEdges Ssub C M U (some (Sum.inl K))
  let J : StampedSubgraph G S := largeBlockJ Ssub C M U (some (Sum.inl K))
  let I := {v : C // v ∈ SK}
  have hJle : J ≤ Ssub := largeBlockJ_le Ssub C M U (some (Sum.inl K))
  have hJedge : J.sub.edgeSet = Ssub.sub.edgeSet \ X := by
    simpa [J, X] using largeBlockJ_edgeSet Ssub C M U (some (Sum.inl K))
  have hXsub : X ⊆ Ssub.sub.edgeSet := by
    intro e he
    have hcover := largeBlockCoordEdges_iUnion H C M U hU
    rw [← hcover]
    exact Set.mem_iUnion.mpr ⟨some (Sum.inl K), by simpa [X] using he⟩
  have hrem : (Ssub.sub.verts \ J.sub.verts).ncard =
      ∑ v : I, Nat.card (exteriorComponent H C v.1) := by
    simpa [SK, J, I] using
      largeBlockJ_some_inl_removed_verts_ncard H C M U hU K hMcard hGconn hnoBridge hdeg hEdge
  have hXcard : X.ncard =
      (Nat.card SK + 1) + ∑ v : I, (Nat.card (exteriorComponent H C v.1) - 1) := by
    simpa [SK, X, I] using
      largeBlockCoordEdges_some_inl_ncard F H C M U hU K hMcard hGconn hdeg hMsub
  have hFX : (((F : Set (Sym2 V)) ∩ X).ncard) = 0 := by
    simpa [X] using F_inter_largeBlockCoordEdges_some_inl_ncard_eq_zero F H C M U hU K hMsub
  have hsumRel : Nat.card SK + ∑ v : I, (Nat.card (exteriorComponent H C v.1) - 1)
      = ∑ v : I, Nat.card (exteriorComponent H C v.1) := by
    simpa [SK, I] using sum_minus_one_eq_sum_sub_card H C U K
  have hvH : vertexCount Ssub ≤ edgeCount Ssub + 1 + distinguishedCount F Ssub := by
    have h := vertexCount_le_edgeCount_add_one H
    change vertexCount Ssub ≤ edgeCount Ssub + 1 at h
    omega
  have hconnJ : J.sub.Connected := by
    simpa [J, Ssub] using
      largeBlockJ_some_inl_connected H C M U hU K hMcard hGconn hnoBridge hdeg
  let Jconn : ConnStampedSubgraph G S := ConnStampedSubgraph.mk J hconnJ
  have hvJ : vertexCount J ≤ edgeCount J + 1 + distinguishedCount F J := by
    have h := vertexCount_le_edgeCount_add_one Jconn
    change vertexCount J ≤ edgeCount J + 1 at h
    omega
  have hdrop := stampedRank_sub_complement F Ssub J X hJle hJedge hXsub hvH hvJ
  rw [hrem, hXcard, hFX] at hdrop
  have hsum1 : Nat.card SK + 1 +
      (∑ v : I, (Nat.card (exteriorComponent H C v.1) - 1)) =
      (∑ v : I, Nat.card (exteriorComponent H C v.1)) + 1 := by omega
  rw [hsum1] at hdrop
  change stampedRank F J + 1 = stampedRank F Ssub
  omega

lemma largeBlockJ_none_removed_verts
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (hBlockTwo : 2 ≤ Nat.card C) :
    ((H : StampedSubgraph G S).sub.verts \
      (largeBlockJ (H : StampedSubgraph G S) C M U none).sub.verts) =
      Set.iUnion (fun v : {v : C // v ∈ M} =>
        (exteriorSubgraph (H : StampedSubgraph G S) C v.1).verts \
          {(v.1.1 : V)}) := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hxH, hxNotJ⟩
    rw [H_verts_eq_iUnion_exteriorSubgraph H C] at hxH
    rw [Set.mem_iUnion] at hxH
    rcases hxH with ⟨v, hv⟩
    have hvM : v ∈ M := by
      by_contra hvnotM
      apply hxNotJ
      exact (exteriorSubgraph_le_largeBlockJ_none H C M U hU hBlockTwo hvnotM).1 hv
    have hxNotRoot : x ≠ v.1.1 := by
      intro hxroot
      apply hxNotJ
      have hroot : (v.1.1 : V) ∈ (fullBlockSubgraph Ssub C).verts := ⟨v, by simp, rfl⟩
      have hfull := (fullBlockSubgraph_le_largeBlockJ_none Ssub C M U hBlockTwo).1 hroot
      simpa [hxroot] using hfull
    rw [Set.mem_iUnion]
    exact ⟨⟨v, hvM⟩, hv, hxNotRoot⟩
  · intro hx
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨v, hv⟩
    rcases hv with ⟨hxv, hxne⟩
    constructor
    · rw [H_verts_eq_iUnion_exteriorSubgraph H C]
      rw [Set.mem_iUnion]
      exact ⟨v.1, hxv⟩
    · intro hxJ
      rcases largeBlockJ_none_cover H C M U hU hxJ with hxFull | ⟨w, hwNotM, hxw⟩
      · rcases hxFull with ⟨w, -, hxwroot⟩
        have hxw_self : x ∈ (exteriorSubgraph Ssub C w).verts := by
          rw [← hxwroot]
          exact exteriorSubgraph_self_mem_verts Ssub C w
        by_cases hwv : w = v
        · apply hxne
          rw [hwv] at hxwroot
          exact hxwroot.symm
        · have hdisj := exteriorSubgraph_verts_disjoint H C (fun h : v = w => hwv h.symm)
          exact (Set.disjoint_left.mp hdisj) hxv hxw_self
      · have hwv : w ≠ v := by
          intro h
          apply hwNotM
          rw [h]
          exact v.2
        have hdisj := exteriorSubgraph_verts_disjoint H C (fun h : v = w => hwv h.symm)
        exact (Set.disjoint_left.mp hdisj) hxv hxw

lemma largeBlockJ_none_removed_verts_ncard
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (hBlockTwo : 2 ≤ Nat.card C) :
    ((H : StampedSubgraph G S).sub.verts \
      (largeBlockJ (H : StampedSubgraph G S) C M U none).sub.verts).ncard =
      ∑ v : {v : C // v ∈ M},
        (Nat.card (exteriorComponent H C v.1) - 1) := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  rw [largeBlockJ_none_removed_verts H C M U hU hBlockTwo]
  rw [ncard_iUnion_of_pairwise_disjoint
    (fun v : {v : C // v ∈ M} =>
      (exteriorSubgraph Ssub C v.1).verts \ {(v.1.1 : V)})
    (by intro v; exact Set.toFinite _)
    (by
      intro v w hvw
      rw [Set.disjoint_left]
      intro x hxv hxw
      have hne : v.1 ≠ w.1 := by
        intro h
        apply hvw
        apply Subtype.ext
        exact h
      exact (Set.disjoint_left.mp (exteriorSubgraph_verts_disjoint H C hne)) hxv.1 hxw.1)]
  apply Finset.sum_congr rfl
  intro v hv
  have hsubset : ({(v.1.1 : V)} : Set V) ⊆ (exteriorSubgraph Ssub C v.1).verts := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact exteriorSubgraph_self_mem_verts Ssub C v.1
  rw [Set.ncard_sdiff hsubset, Set.ncard_singleton, exteriorSubgraph_verts_ncard]

lemma markExteriorEdges_ncard
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) :
    (markExteriorEdges (H : StampedSubgraph G S) C M).ncard =
      ∑ v : {v : C // v ∈ M},
        (exteriorComponent H C v.1).toSimpleGraph.edgeSet.ncard := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  rw [markExteriorEdges]
  rw [ncard_iUnion_of_pairwise_disjoint
    (fun v : {v : C // v ∈ M} => exteriorEdgeSet Ssub C v.1)
    (by intro v; exact Set.toFinite _)
    (by
      intro v w hvw
      apply exteriorEdgeSet_disjoint H C
      intro h
      apply hvw
      apply Subtype.ext
      exact h)]
  apply Finset.sum_congr rfl
  intro v hv
  exact exteriorEdgeSet_ncard H C v.1

lemma F_inter_markExteriorEdges_ncard
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) :
    (((F : Set (Sym2 V)) ∩
      markExteriorEdges (H : StampedSubgraph G S) C M).ncard) =
      ∑ v : {v : C // v ∈ M},
        exteriorDistinguished F (H : StampedSubgraph G S) C
          (exteriorComponent H C v.1) := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  have hset : ((F : Set (Sym2 V)) ∩ markExteriorEdges Ssub C M) =
      Set.iUnion (fun v : {v : C // v ∈ M} =>
        (F : Set (Sym2 V)) ∩ exteriorEdgeSet Ssub C v.1) := by
    ext e
    rw [Set.mem_inter_iff, markExteriorEdges, Set.mem_iUnion]
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨hF, v, hv⟩
      exact ⟨v, hF, hv⟩
    · rintro ⟨v, hF, hv⟩
      exact ⟨hF, v, hv⟩
  rw [hset]
  rw [ncard_iUnion_of_pairwise_disjoint
    (fun v : {v : C // v ∈ M} => (F : Set (Sym2 V)) ∩ exteriorEdgeSet Ssub C v.1)
    (by intro v; exact Set.toFinite _)
    (by
      intro v w hvw
      rw [Set.disjoint_left]
      intro e hev hew
      have hne : v.1 ≠ w.1 := by
        intro h
        apply hvw
        apply Subtype.ext
        exact h
      exact (Set.disjoint_left.mp (exteriorEdgeSet_disjoint H C hne)) hev.2 hew.2)]
  apply Finset.sum_congr rfl
  intro v hv
  exact F_inter_exteriorEdgeSet_ncard F H C v.1

lemma sum_exteriorRank_over_marks_eq
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (hMsub : blockBasicMarks F H C ⊆ M) :
    (∑ v : {v : C // v ∈ M},
        exteriorRank F (H : StampedSubgraph G S) C (exteriorComponent H C v.1)) =
      ∑ K : (outsideBlockGraph (H : StampedSubgraph G S) C).ConnectedComponent,
        exteriorRank F (H : StampedSubgraph G S) C K := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let B := outsideBlockGraph Ssub C
  let f : C → ℕ := fun v => exteriorRank F Ssub C (exteriorComponent H C v)
  have hsumM : (∑ v : {v : C // v ∈ M}, f v.1) = ∑ v ∈ M, f v := by
    simpa using Finset.sum_coe_sort M f
  have hsumAll : (∑ v ∈ M, f v) = Finset.univ.sum f := by
    apply Finset.sum_subset (Finset.subset_univ M)
    intro x hx hxM
    exact exteriorRank_eq_zero_of_not_mem_marks F H C M hMsub hxM
  have hsumComp : Finset.univ.sum f =
      ∑ K : B.ConnectedComponent, exteriorRank F Ssub C K := by
    let e : C ≃ B.ConnectedComponent :=
      Equiv.ofBijective (exteriorComponent H C) (exteriorComponent_bijective H C)
    simpa [f, e] using Equiv.sum_comp e (fun K => exteriorRank F Ssub C K)
  calc
    ∑ v : {v : C // v ∈ M}, f v.1 = ∑ v ∈ M, f v := hsumM
    _ = Finset.univ.sum f := hsumAll
    _ = ∑ K : B.ConnectedComponent, exteriorRank F Ssub C K := hsumComp

lemma largeBlockJ_none_rank
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (hBlockTwo : 2 ≤ Nat.card C)
    (hMsub : blockBasicMarks F H C ⊆ M) :
    stampedRank F (largeBlockJ (H : StampedSubgraph G S) C M U none) =
      blockRank F (H : StampedSubgraph G S) C := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let X0 : Set (Sym2 V) := largeBlockCoordEdges Ssub C M U none
  let J : StampedSubgraph G S := largeBlockJ Ssub C M U none
  let I := {v : C // v ∈ M}
  let E : I → ℕ := fun v => (exteriorComponent H C v.1).toSimpleGraph.edgeSet.ncard
  let D : I → ℕ := fun v => exteriorDistinguished F Ssub C (exteriorComponent H C v.1)
  let R : I → ℕ := fun v => exteriorRank F Ssub C (exteriorComponent H C v.1)
  let Vt : I → ℕ := fun v => Nat.card (exteriorComponent H C v.1)
  have hJle : J ≤ Ssub := largeBlockJ_le Ssub C M U none
  have hJedge : J.sub.edgeSet = Ssub.sub.edgeSet \ X0 := by
    simpa [J, X0] using largeBlockJ_edgeSet Ssub C M U none
  have hXsub : X0 ⊆ Ssub.sub.edgeSet := by
    intro e he
    have hcover := largeBlockCoordEdges_iUnion H C M U hU
    rw [← hcover]
    exact Set.mem_iUnion.mpr ⟨none, by simpa [X0] using he⟩
  have hrem : (Ssub.sub.verts \ J.sub.verts).ncard = ∑ v : I, (Vt v - 1) := by
    simpa [I, Vt] using largeBlockJ_none_removed_verts_ncard H C M U hU hBlockTwo
  have hXcard : X0.ncard = ∑ v : I, E v := by
    simpa [X0, largeBlockCoordEdges, I, E] using markExteriorEdges_ncard H C M
  have hFX : (((F : Set (Sym2 V)) ∩ X0).ncard) = ∑ v : I, D v := by
    simpa [X0, largeBlockCoordEdges, I, D] using F_inter_markExteriorEdges_ncard F H C M
  have hvH : vertexCount Ssub ≤ edgeCount Ssub + 1 + distinguishedCount F Ssub := by
    have h := vertexCount_le_edgeCount_add_one H
    change vertexCount Ssub ≤ edgeCount Ssub + 1 at h
    omega
  have hconnJ : J.sub.Connected := by
    simpa [J, Ssub] using largeBlockJ_none_connected H C M U hU hBlockTwo
  let Jconn : ConnStampedSubgraph G S := ConnStampedSubgraph.mk J hconnJ
  have hvJ : vertexCount J ≤ edgeCount J + 1 + distinguishedCount F J := by
    have h := vertexCount_le_edgeCount_add_one Jconn
    change vertexCount J ≤ edgeCount J + 1 at h
    omega
  have hdrop := stampedRank_sub_complement F Ssub J X0 hJle hJedge hXsub hvH hvJ
  rw [hrem, hXcard, hFX] at hdrop
  have hper (v : I) : E v + D v = R v + (Vt v - 1) := by
    have h1 : 1 ≤ Vt v := one_le_natCard_exteriorComponent H C v.1
    have h2 : Vt v ≤ E v + 1 := by
      dsimp [Vt, E]
      exact card_le_edgeSet_ncard_add_one_of_connected
        (exteriorComponent H C v.1).toSimpleGraph
        (SimpleGraph.ConnectedComponent.connected_toSimpleGraph (exteriorComponent H C v.1))
    rw [show R v = (E v + 1 + D v) - Vt v from rfl]
    exact (by omega : E v + D v = (E v + 1 + D v - Vt v) + (Vt v - 1))
  have hsum : (∑ v : I, E v) + (∑ v : I, D v) =
      (∑ v : I, R v) + (∑ v : I, (Vt v - 1)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    exact hper v
  rw [Nat.add_assoc] at hdrop
  rw [hsum] at hdrop
  rw [← Nat.add_assoc] at hdrop
  have hrankJ : stampedRank F J + (∑ v : I, R v) = stampedRank F Ssub := by omega
  have hsumR : (∑ v : I, R v) =
      ∑ K : (outsideBlockGraph Ssub C).ConnectedComponent,
        exteriorRank F Ssub C K := by
    simpa [I, R] using sum_exteriorRank_over_marks_eq F H C M hMsub
  have hrankDecomp : stampedRank F Ssub =
      blockRank F Ssub C +
        ∑ K : (outsideBlockGraph Ssub C).ConnectedComponent,
          exteriorRank F Ssub C K := by
    simpa [Ssub] using stampedRank_eq_blockRank_add_sum_exteriorRank F H C
  change stampedRank F J = blockRank F Ssub C
  omega

lemma blockDistinguishedEndpoints_mem_of_mem_blockDistinguishedFinset
    (F : Finset (Sym2 V)) (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) {eC : Sym2 C}
    (he : eC ∈ blockDistinguishedFinset F H C) :
    eC.out.1 ∈ blockDistinguishedEndpoints F H C ∧
      eC.out.2 ∈ blockDistinguishedEndpoints F H C := by
  constructor
  · simp [blockDistinguishedEndpoints]
    exact ⟨eC, he, Sym2.out_fst_mem eC⟩
  · simp [blockDistinguishedEndpoints]
    exact ⟨eC, he, Sym2.out_snd_mem eC⟩

lemma blockAmbientMap_eq (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (e : Sym2 C) :
    Sym2.map (fun y : H.sub.verts => (y : V))
      (Sym2.map (fun x : C => (x : H.sub.verts)) e) =
    Sym2.map (fun x : C => (x.1.1 : V)) e := by
  simp [Sym2.map_map]

noncomputable def distinguishedChainFinset
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (U : Set C) : Finset (ChainIndex (C.toSimpleGraph) U) := by
  classical
  let A := ((C.toSimpleGraph).induce Uᶜ).edgeSet
  let P : Finset A := Finset.univ.filter (fun eM =>
    Sym2.map (fun v : C => (v.1.1 : V)) (chainBaseEdge (C.toSimpleGraph) U eM) ∈ F)
  exact P.image (fun eM => Sum.inr eM)

lemma distinguishedChainFinset_card
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (hMsub : blockBasicMarks F H C ⊆ M) :
    (distinguishedChainFinset F H C U).card =
      blockDistinguished F (H : StampedSubgraph G S) C := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let Gc := C.toSimpleGraph
  let A := (Gc.induce Uᶜ).edgeSet
  let P : Finset A := Finset.univ.filter (fun eM =>
    Sym2.map (fun v : C => (v.1.1 : V)) (chainBaseEdge Gc U eM) ∈ F)
  let D : Finset (Sym2 C) := P.image (fun eM => chainBaseEdge Gc U eM)
  have hdist : distinguishedChainFinset F H C U = P.image (fun eM => Sum.inr eM) := by
    rfl
  have hInjBase : Function.Injective (fun eM : A => chainBaseEdge Gc U eM) := by
    intro a b h
    apply Subtype.ext
    have hInj : Function.Injective
        (Sym2.map (fun x : {x : C // x ∈ Uᶜ} => (x : C))) :=
      Sym2.map.injective Subtype.val_injective
    exact hInj (by simpa [chainBaseEdge] using h)
  have hP_D : P.card = D.card := by
    dsimp only [D]
    exact (Finset.card_image_of_injective P hInjBase).symm
  have hD : D = blockDistinguishedFinset F Ssub C := by
    ext eC
    constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨eM, heM, rfl⟩
      have heMprop := Finset.mem_filter.mp heM
      have heCedge : chainBaseEdge Gc U eM ∈ Gc.edgeSet :=
        chainBaseEdge_mem Gc U eM
      have hcond : Sym2.map (fun y : Ssub.sub.verts => (y : V))
          (Sym2.map (fun x : C => (x : Ssub.sub.verts)) (chainBaseEdge Gc U eM)) ∈ F := by
        rw [blockAmbientMap_eq Ssub C]
        exact heMprop.2
      simp [blockDistinguishedFinset, SimpleGraph.mem_edgeFinset]
      exact ⟨heCedge, hcond⟩
    · intro h
      have heCedge : eC ∈ Gc.edgeSet := by
        simp [blockDistinguishedFinset] at h
        exact h.1
      have hcond : Sym2.map (fun y : Ssub.sub.verts => (y : V))
          (Sym2.map (fun x : C => (x : Ssub.sub.verts)) eC) ∈ F := by
        simp [blockDistinguishedFinset] at h
        exact h.2
      have hcond' : Sym2.map (fun x : C => (x.1.1 : V)) eC ∈ F := by
        rwa [blockAmbientMap_eq Ssub C] at hcond
      induction eC using Sym2.ind with
      | _ a b =>
        have hAdj : Gc.Adj a b := (SimpleGraph.mem_edgeSet (G := Gc)).mp heCedge
        have haEnd : a ∈ blockDistinguishedEndpoints F Ssub C := by
          simp [blockDistinguishedEndpoints]
          exact ⟨s(a, b), by
            simp [blockDistinguishedFinset, SimpleGraph.mem_edgeFinset]
            exact ⟨(SimpleGraph.mem_edgeSet (G := Gc)).mpr hAdj, hcond'⟩,
            Sym2.mem_mk_left a b⟩
        have hbEnd : b ∈ blockDistinguishedEndpoints F Ssub C := by
          simp [blockDistinguishedEndpoints]
          exact ⟨s(a, b), by
            simp [blockDistinguishedFinset, SimpleGraph.mem_edgeFinset]
            exact ⟨(SimpleGraph.mem_edgeSet (G := Gc)).mpr hAdj, hcond'⟩,
            Sym2.mem_mk_right a b⟩
        have haM : a ∈ M := by
          apply hMsub
          exact blockDistinguishedEndpoints_subset_blockBasicMarks F H C haEnd
        have hbM : b ∈ M := by
          apply hMsub
          exact blockDistinguishedEndpoints_subset_blockBasicMarks F H C hbEnd
        have haU : a ∈ Uᶜ := by
          rw [hU]
          simpa using haM
        have hbU : b ∈ Uᶜ := by
          rw [hU]
          simpa using hbM
        let eM : A := ⟨s(⟨a, haU⟩, ⟨b, hbU⟩), by
          apply (SimpleGraph.mem_edgeSet (G := Gc.induce Uᶜ)).mpr
          exact (SimpleGraph.induce_adj).mpr hAdj⟩
        have heM_P : eM ∈ P := by
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
          have hbase : chainBaseEdge Gc U eM = s(a, b) := by
            simp [chainBaseEdge, eM]
          rw [hbase]
          exact hcond'
        have hbaseEq : chainBaseEdge Gc U eM = s(a, b) := by
          simp [chainBaseEdge, eM]
        refine Finset.mem_image.mpr ⟨eM, heM_P, ?_⟩
        exact hbaseEq
  have hcardD : D.card = blockDistinguished F Ssub C := by
    rw [hD]
    exact blockDistinguishedFinset_card F Ssub C
  have hcardSum : (distinguishedChainFinset F H C U).card = P.card := by
    rw [hdist]
    exact Finset.card_image_of_injective P (fun a b h => Sum.inr.inj h)
  rw [hcardSum, hP_D, hcardD]

lemma largeBlockCoordEdgesEq_self
    (H : StampedSubgraph G S) (C : (blockGraph H).ConnectedComponent)
    (M : Finset C) (U : Set C) (i0 : ChainIndex (C.toSimpleGraph) U) :
    largeBlockCoordEdgesEq H C M U i0 i0 =
      chainCoordEdges H C U i0 ∪ markExteriorEdges H C M := by
  simp [largeBlockCoordEdgesEq]

lemma largeBlockJEq_some_inr_endpoints_mem_verts
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C)
    (eM : ((C.toSimpleGraph).induce Uᶜ).edgeSet)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    ∀ x ∈ Sym2.map (fun v : C => (v.1.1 : V))
        (chainBaseEdge (C.toSimpleGraph) U eM),
      x ∈ (largeBlockJEq (H : StampedSubgraph G S) C M U
        (Sum.inr eM) (Sum.inr eM)).sub.verts := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let Gc := C.toSimpleGraph
  let f : C → V := fun v => (v.1.1 : V)
  intro x hx
  rcases eM with ⟨eMv, heM⟩
  induction eMv using Sym2.ind generalizing x with
  | _ a b =>
      let e0C : Sym2 C := s(a.1, b.1)
      let e0V : Sym2 V := Sym2.map f e0C
      have he0V : e0V = s((a.1.1 : V), (b.1.1 : V)) := by
        simp [e0V, e0C, f, Sym2.map_mk]
      have hx' : x ∈ e0V := by
        simpa [e0V, e0C, f, chainBaseEdge, Sym2.map_mk] using hx
      have he0C_mem : e0C ∈ Gc.edgeSet := by
        have h := chainBaseEdge_mem Gc U ⟨s(a, b), heM⟩
        simpa [e0C, chainBaseEdge, Sym2.map_mk] using h
      have hcoord : largeBlockCoordEdgesEq Ssub C M U
          (Sum.inr ⟨s(a, b), heM⟩) (Sum.inr ⟨s(a, b), heM⟩) =
          ({e0V} : Set (Sym2 V)) ∪ markExteriorEdges Ssub C M := by
        rw [largeBlockCoordEdgesEq_self]
        have hcoordSome := largeBlockCoordEdges_some_inr Ssub C M U ⟨s(a, b), heM⟩
        have hchain : chainCoordEdges Ssub C U (Sum.inr ⟨s(a, b), heM⟩) = {e0V} := by
          simpa [largeBlockCoordEdges, e0V, e0C, chainBaseEdge, f] using hcoordSome
        rw [hchain]
      have hJm_edgeSet : (largeBlockJEq Ssub C M U
          (Sum.inr ⟨s(a, b), heM⟩) (Sum.inr ⟨s(a, b), heM⟩)).sub.edgeSet =
          Ssub.sub.edgeSet \ ({e0V} ∪ markExteriorEdges Ssub C M) := by
        rw [largeBlockJEq_edgeSet, hcoord]
      have alt (v : C) (hv : v ∈ e0C) :
          (v.1.1 : V) ∈ (largeBlockJEq Ssub C M U
            (Sum.inr ⟨s(a, b), heM⟩) (Sum.inr ⟨s(a, b), heM⟩)).sub.verts := by
        have hdeg : 2 ≤ Gc.degree v := blockComponent_degree_ge_two Ssub C hEdge v
        obtain ⟨e', he'inc, hne⟩ := exists_incident_edge_ne Gc v e0C hdeg
        have he'inc' := (SimpleGraph.mem_incidenceFinset (G := Gc) (v := v)).mp he'inc
        have he'edge : e' ∈ Gc.edgeSet := he'inc'.1
        have hv_e' : v ∈ e' := he'inc'.2
        let e'V : Sym2 V := Sym2.map f e'
        have hneV : e'V ≠ e0V := by
          intro h
          apply hne
          have hInj : Function.Injective (Sym2.map f) := by
            apply Sym2.map.injective
            intro u w huw
            apply Subtype.ext
            apply Subtype.ext
            exact huw
          exact hInj h
        have he'block : e'V ∈ blockEdgeSetV Ssub C := ⟨e', he'edge, rfl⟩
        have he'Jm : e'V ∈ (largeBlockJEq Ssub C M U
            (Sum.inr ⟨s(a, b), heM⟩) (Sum.inr ⟨s(a, b), heM⟩)).sub.edgeSet := by
          rw [hJm_edgeSet]
          refine ⟨blockEdgeSetV_subset_H Ssub C he'block, ?_⟩
          intro hmem
          rw [Set.mem_union] at hmem
          rcases hmem with h | h
          · exact hneV h
          · exact (Set.disjoint_left.mp
              (blockEdgeSetV_disjoint_markExteriorEdges Ssub C M)) he'block h
        have hv_e'V : (v.1.1 : V) ∈ e'V := by
          rw [Sym2.mem_map]
          exact ⟨v, hv_e', rfl⟩
        have he'coord : e'V ∈ Ssub.sub.edgeSet \ largeBlockCoordEdgesEq Ssub C M U
            (Sum.inr ⟨s(a, b), heM⟩) (Sum.inr ⟨s(a, b), heM⟩) := by
          rw [← largeBlockJEq_edgeSet]
          exact he'Jm
        exact (mem_largeBlockJEq_verts_iff Ssub C M U (Sum.inr ⟨s(a, b), heM⟩)
          (Sum.inr ⟨s(a, b), heM⟩)).mpr ⟨e'V, he'coord, hv_e'V⟩
      have ha_e0C : a.1 ∈ e0C := Sym2.mem_mk_left a.1 b.1
      have hb_e0C : b.1 ∈ e0C := Sym2.mem_mk_right a.1 b.1
      have haJ := alt a.1 ha_e0C
      have hbJ := alt b.1 hb_e0C
      have hx'' : x ∈ s((a.1.1 : V), (b.1.1 : V)) := by
        rw [← he0V]
        exact hx'
      rcases Sym2.mem_iff.mp hx'' with hxa | hxb
      · rw [hxa]
        exact haJ
      · rw [hxb]
        exact hbJ

lemma largeBlockJEq_some_inr_verts_eq_none
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C)
    (eM : ((C.toSimpleGraph).induce Uᶜ).edgeSet)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    (largeBlockJEq (H : StampedSubgraph G S) C M U
      (Sum.inr eM) (Sum.inr eM)).sub.verts =
      (largeBlockJ (H : StampedSubgraph G S) C M U none).sub.verts := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let Gc := C.toSimpleGraph
  let f : C → V := fun v => (v.1.1 : V)
  let e0C : Sym2 C := chainBaseEdge Gc U eM
  let e0V : Sym2 V := Sym2.map f e0C
  let Jm := largeBlockJEq Ssub C M U (Sum.inr eM) (Sum.inr eM)
  let J0 := largeBlockJ Ssub C M U none
  have hJm_edgeSet : Jm.sub.edgeSet = J0.sub.edgeSet \ {e0V} := by
    have hJm0 : Jm.sub.edgeSet = Ssub.sub.edgeSet \
        largeBlockCoordEdgesEq Ssub C M U (Sum.inr eM) (Sum.inr eM) :=
      largeBlockJEq_edgeSet Ssub C M U (Sum.inr eM) (Sum.inr eM)
    have hJ0 : J0.sub.edgeSet = Ssub.sub.edgeSet \
        markExteriorEdges Ssub C M := by
      simpa [J0, largeBlockCoordEdges] using
        largeBlockJ_edgeSet Ssub C M U none
    have hchain : chainCoordEdges Ssub C U (Sum.inr eM) = {e0V} := by
      have h := largeBlockCoordEdges_some_inr Ssub C M U eM
      simpa [largeBlockCoordEdges, e0V, e0C, f, chainBaseEdge] using h
    rw [hJm0, hJ0, largeBlockCoordEdgesEq_self, hchain]
    ext e
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    tauto
  have hJ0_coord : J0.sub.edgeSet =
      Ssub.sub.edgeSet \ largeBlockCoordEdges Ssub C M U none :=
    largeBlockJ_edgeSet Ssub C M U none
  have hJm_coord : Ssub.sub.edgeSet \
      largeBlockCoordEdgesEq Ssub C M U (Sum.inr eM) (Sum.inr eM) =
      J0.sub.edgeSet \ {e0V} := by
    have hJm0 : Jm.sub.edgeSet = Ssub.sub.edgeSet \
        largeBlockCoordEdgesEq Ssub C M U (Sum.inr eM) (Sum.inr eM) :=
      largeBlockJEq_edgeSet Ssub C M U (Sum.inr eM) (Sum.inr eM)
    rw [← hJm0]
    exact hJm_edgeSet
  apply Set.Subset.antisymm
  · intro x hx
    rw [mem_largeBlockJEq_verts_iff] at hx
    rcases hx with ⟨e, he, hxe⟩
    rw [mem_largeBlockJ_verts_iff]
    have he' : e ∈ J0.sub.edgeSet \ {e0V} := by
      rw [← hJm_coord]
      exact he
    refine ⟨e, ?_, hxe⟩
    rw [← hJ0_coord]
    exact he'.1
  · intro x hx
    rw [mem_largeBlockJ_verts_iff] at hx
    rcases hx with ⟨e, he, hxe⟩
    have heJ0 : e ∈ J0.sub.edgeSet := by
      rw [hJ0_coord]
      exact he
    rw [mem_largeBlockJEq_verts_iff]
    by_cases he0 : e = e0V
    · subst he0
      exact largeBlockJEq_some_inr_endpoints_mem_verts H C M U eM hEdge x hxe
    · refine ⟨e, ?_, hxe⟩
      have he' : e ∈ J0.sub.edgeSet \ {e0V} := ⟨heJ0, he0⟩
      rw [hJm_coord]
      exact he' 

lemma largeBlockJEq_self_rank_inr
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (eM : ((C.toSimpleGraph).induce Uᶜ).edgeSet)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (hTop : stampedRank F (H : StampedSubgraph G S) =
      blockRank F (H : StampedSubgraph G S) C) :
    stampedRank F (largeBlockJEq (H : StampedSubgraph G S) C M U
      (Sum.inr eM) (Sum.inr eM)) =
      stampedRank F (largeBlockJ (H : StampedSubgraph G S) C M U
        (some (Sum.inr eM))) := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let Gc := C.toSimpleGraph
  let f : C → V := fun v => (v.1.1 : V)
  let e0C : Sym2 C := chainBaseEdge Gc U eM
  let e0V : Sym2 V := Sym2.map f e0C
  let Xm : Set (Sym2 V) := markExteriorEdges Ssub C M
  let Jc : StampedSubgraph G S := largeBlockJ Ssub C M U (some (Sum.inr eM))
  let Jm : StampedSubgraph G S := largeBlockJEq Ssub C M U (Sum.inr eM) (Sum.inr eM)
  let J0 : StampedSubgraph G S := largeBlockJ Ssub C M U none
  let I := {v : C // v ∈ M}
  have hBlockTwo : 2 ≤ Nat.card C := two_le_natCard_of_edgeSet_nonempty Gc hEdge
  have he0C_mem : e0C ∈ Gc.edgeSet := chainBaseEdge_mem Gc U eM
  have he0V_block : e0V ∈ blockEdgeSetV Ssub C := ⟨e0C, he0C_mem, rfl⟩
  have he0V_notXm : e0V ∉ Xm :=
    (Set.disjoint_left.mp (blockEdgeSetV_disjoint_markExteriorEdges Ssub C M)) he0V_block
  have hXm_sub_H : Xm ⊆ Ssub.sub.edgeSet := by
    intro e he
    rw [show Xm = markExteriorEdges Ssub C M from rfl] at he
    rw [markExteriorEdges, Set.mem_iUnion] at he
    rcases he with ⟨v, hv⟩
    exact exteriorEdgeSet_subset_H Ssub C v.1 hv
  have hchain : chainCoordEdges Ssub C U (Sum.inr eM) = {e0V} := by
    have h := largeBlockCoordEdges_some_inr Ssub C M U eM
    simpa [largeBlockCoordEdges, e0V, e0C, f, chainBaseEdge] using h
  have hJc_coord : largeBlockCoordEdges Ssub C M U (some (Sum.inr eM)) = {e0V} := by
    simpa [largeBlockCoordEdges] using hchain
  have hJm_coord : largeBlockCoordEdgesEq Ssub C M U (Sum.inr eM) (Sum.inr eM) =
      {e0V} ∪ Xm := by
    rw [largeBlockCoordEdgesEq_self, hchain]
  have hJc_edge : Jc.sub.edgeSet = Ssub.sub.edgeSet \ {e0V} := by
    rw [show Jc.sub.edgeSet = Ssub.sub.edgeSet \
        largeBlockCoordEdges Ssub C M U (some (Sum.inr eM)) from
        largeBlockJ_edgeSet Ssub C M U (some (Sum.inr eM))]
    rw [hJc_coord]
  have hJm_edge : Jm.sub.edgeSet = Ssub.sub.edgeSet \ ({e0V} ∪ Xm) := by
    rw [show Jm.sub.edgeSet = Ssub.sub.edgeSet \
        largeBlockCoordEdgesEq Ssub C M U (Sum.inr eM) (Sum.inr eM) from
        largeBlockJEq_edgeSet Ssub C M U (Sum.inr eM) (Sum.inr eM)]
    rw [hJm_coord]
  have hJm_sub : Jm.sub.edgeSet = Jc.sub.edgeSet \ Xm := by
    rw [hJm_edge, hJc_edge]
    ext e
    simp only [Set.mem_sdiff, Set.mem_union]
    tauto
  have hJm_le_Jc : Jm ≤ Jc := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro x hx
        rw [mem_largeBlockJEq_verts_iff] at hx
        rcases hx with ⟨e, he, hxe⟩
        rw [mem_largeBlockJ_verts_iff]
        have heJm : e ∈ Jm.sub.edgeSet := by
          rw [largeBlockJEq_edgeSet]
          exact he
        have he' : e ∈ Jc.sub.edgeSet := by
          rw [hJm_sub] at heJm
          exact heJm.1
        have he'' : e ∈ Ssub.sub.edgeSet \
            largeBlockCoordEdges Ssub C M U (some (Sum.inr eM)) := by
          rw [← largeBlockJ_edgeSet]
          exact he'
        exact ⟨e, he'', hxe⟩
      · intro x y hxy
        have he : s(x, y) ∈ Jm.sub.edgeSet := (SimpleGraph.Subgraph.mem_edgeSet).mpr hxy
        rw [hJm_sub] at he
        have he' : s(x, y) ∈ Jc.sub.edgeSet := he.1
        exact (SimpleGraph.Subgraph.mem_edgeSet).mp he' 
    · intro e he
      have heJm : e ∈ Jm.sub.edgeSet := (Jm.stamp_support e).mp he
      have heJc : e ∈ Jc.sub.edgeSet := by
        rw [hJm_sub] at heJm
        exact heJm.1
      have heJmK : e ∈ (complementEdgeSubgraph Ssub
          (largeBlockCoordEdgesEq Ssub C M U (Sum.inr eM) (Sum.inr eM))).edgeSet := by
        rw [complementEdgeSubgraph_edgeSet, ← largeBlockJEq_edgeSet]
        exact heJm
      have hJm_stamp : Jm.stamp e = Ssub.stamp e := by
        simp [Jm, largeBlockJEq, complementStamped, StampedSubgraph.ofSubgraph, heJmK]
      have heJcK : e ∈ (complementEdgeSubgraph Ssub
          (largeBlockCoordEdges Ssub C M U (some (Sum.inr eM)))).edgeSet := by
        rw [complementEdgeSubgraph_edgeSet, ← largeBlockJ_edgeSet]
        exact heJc
      have hJc_stamp : Jc.stamp e = Ssub.stamp e := by
        simp [Jc, largeBlockJ, complementStamped, StampedSubgraph.ofSubgraph, heJcK]
      rw [hJm_stamp, hJc_stamp]
  have hXsub : Xm ⊆ Jc.sub.edgeSet := by
    intro e he
    rw [hJc_edge]
    refine ⟨hXm_sub_H he, ?_⟩
    intro he0
    rw [Set.mem_singleton_iff] at he0
    apply he0V_notXm
    rwa [he0] at he
  let JcConn : ConnStampedSubgraph G S :=
    ConnStampedSubgraph.mk Jc
      (largeBlockJ_some_inr_connected H C M U eM hGconn hnoBridge hEdge)
  let JmConn : ConnStampedSubgraph G S :=
    ConnStampedSubgraph.mk Jm
      (largeBlockJEq_some_inr_connected_self H C M U eM hGconn hnoBridge hEdge)
  have hvJc : vertexCount Jc ≤ edgeCount Jc + 1 + distinguishedCount F Jc := by
    have h := vertexCount_le_edgeCount_add_one JcConn
    change vertexCount Jc ≤ edgeCount Jc + 1 at h
    omega
  have hvJm : vertexCount Jm ≤ edgeCount Jm + 1 + distinguishedCount F Jm := by
    have h := vertexCount_le_edgeCount_add_one JmConn
    change vertexCount Jm ≤ edgeCount Jm + 1 at h
    omega
  have hrem_eq : (Jc.sub.verts \ Jm.sub.verts).ncard = (Ssub.sub.verts \ J0.sub.verts).ncard := by
    rw [show Jc.sub.verts = Ssub.sub.verts from
        largeBlockJ_some_inr_verts_eq H C M U eM hEdge,
      show Jm.sub.verts = J0.sub.verts from
        largeBlockJEq_some_inr_verts_eq_none H C M U eM hEdge]
  have hrem : (Jc.sub.verts \ Jm.sub.verts).ncard =
      ∑ v : I, (Nat.card (exteriorComponent H C v.1) - 1) := by
    rw [hrem_eq]
    simpa [I, J0] using largeBlockJ_none_removed_verts_ncard H C M U hU hBlockTwo
  have hdecomp : stampedRank F Ssub = blockRank F Ssub C +
      ∑ K : (outsideBlockGraph Ssub C).ConnectedComponent, exteriorRank F Ssub C K := by
    simpa [Ssub] using stampedRank_eq_blockRank_add_sum_exteriorRank F H C
  have hsum0 : (∑ K : (outsideBlockGraph Ssub C).ConnectedComponent,
      exteriorRank F Ssub C K) = 0 := by
    have hTop' : stampedRank F Ssub = blockRank F Ssub C := by
      simpa [Ssub] using hTop
    omega
  have hterm0 : ∀ K : (outsideBlockGraph Ssub C).ConnectedComponent,
      exteriorRank F Ssub C K = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ)
      (f := fun K : (outsideBlockGraph Ssub C).ConnectedComponent =>
        exteriorRank F Ssub C K)
      (by intro K hK; exact Nat.zero_le _)).mp (by simpa using hsum0)
    intro K
    exact h K (Finset.mem_univ K)
  have hFX : (((F : Set (Sym2 V)) ∩ Xm).ncard) = 0 := by
    rw [show Xm = markExteriorEdges Ssub C M from rfl,
      F_inter_markExteriorEdges_ncard]
    apply Finset.sum_eq_zero
    intro v hv
    have hrank0 : exteriorRank F Ssub C (exteriorComponent H C v.1) = 0 :=
      hterm0 (exteriorComponent H C v.1)
    exact (exteriorDistinguished_eq_zero_and_edgeSet_ncard_of_rank_zero F H C
      (exteriorComponent H C v.1) hrank0).1
  have hXcard : Xm.ncard =
      ∑ v : I, (Nat.card (exteriorComponent H C v.1) - 1) := by
    rw [show Xm = markExteriorEdges Ssub C M from rfl, markExteriorEdges_ncard]
    apply Finset.sum_congr rfl
    intro v hv
    have hrank0 : exteriorRank F Ssub C (exteriorComponent H C v.1) = 0 :=
      hterm0 (exteriorComponent H C v.1)
    exact (exteriorDistinguished_eq_zero_and_edgeSet_ncard_of_rank_zero F H C
      (exteriorComponent H C v.1) hrank0).2
  have hdrop := stampedRank_sub_complement F Jc Jm Xm hJm_le_Jc hJm_sub hXsub hvJc hvJm
  rw [hrem, hXcard, hFX] at hdrop
  change stampedRank F Jm = stampedRank F Jc
  omega

lemma largeBlockJEq_some_inl_containments
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (K : ((C.toSimpleGraph).induce U).ConnectedComponent)
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2) :
    (inducedBlockSubgraph (H : StampedSubgraph G S) C
      (componentComplementSet (C.toSimpleGraph) U K)).verts ⊆
      (largeBlockJEq (H : StampedSubgraph G S) C M U
        (Sum.inl K) (Sum.inl K)).sub.verts ∧
      ∀ v : C, v ∈ componentComplementSet (C.toSimpleGraph) U K → v ∉ M →
        (exteriorSubgraph (H : StampedSubgraph G S) C v).verts ⊆
          (largeBlockJEq (H : StampedSubgraph G S) C M U
            (Sum.inl K) (Sum.inl K)).sub.verts := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let Sset : Set C := componentComplementSet (C.toSimpleGraph) U K
  let J := (largeBlockJEq Ssub C M U (Sum.inl K) (Sum.inl K)).sub
  let K0 := inducedBlockSubgraph Ssub C Sset
  have hMnonempty : M.Nonempty := Finset.card_pos.mp (by omega : 0 < M.card)
  have hMsub : (M : Set C) ⊆ Sset := by
    intro m hm
    show m ∉ componentVertices (C.toSimpleGraph) U K
    intro hmS
    have hmU : m ∈ U := componentVertices_subset (C.toSimpleGraph) U K hmS
    have hmnotU : m ∉ U := by
      rw [hU]
      simpa using hm
    exact hmnotU hmU
  have hTwoS : 2 ≤ Nat.card Sset :=
    two_le_natCard_of_finset_subset M Sset hMsub hMcard
  have hSconn : (C.toSimpleGraph.induce Sset).Connected := by
    change (C.toSimpleGraph.induce (componentVertices (C.toSimpleGraph) U K)ᶜ).Connected
    exact chain_component_complement_connected (C.toSimpleGraph) M U hU
      hMnonempty hGconn hnoBridge hdeg K
  have hcoord : largeBlockCoordEdgesEq Ssub C M U
      (Sum.inl K) (Sum.inl K) =
      (blockChainEdgesV Ssub C U (Sum.inl K) ∪
        chainExteriorEdges Ssub C U (Sum.inl K)) ∪ markExteriorEdges Ssub C M :=
    largeBlockCoordEdgesEq_self_inl Ssub C M U K
  have hK0edge : K0.edgeSet ⊆ J.edgeSet := by
    intro e he
    change e ∈ (largeBlockJEq Ssub C M U (Sum.inl K) (Sum.inl K)).sub.edgeSet
    rw [largeBlockJEq_edgeSet]
    rw [hcoord]
    have heBlock : e ∈ blockEdgeSetV Ssub C :=
      inducedBlockSubgraph_edgeSet_subset_blockEdgeSetV Ssub C Sset he
    refine ⟨blockEdgeSetV_subset_H Ssub C heBlock, ?_⟩
    intro hmem
    rw [Set.mem_union] at hmem
    rcases hmem with hAB | hMark
    · rw [Set.mem_union] at hAB
      rcases hAB with hBC | hExt
      · exact (Set.disjoint_left.mp
          (inducedBlockSubgraph_disjoint_blockChainEdgesV_inl Ssub C U K)) he hBC
      · exact (Set.disjoint_left.mp
          (inducedBlockSubgraph_disjoint_chainExteriorEdges Ssub C Sset U (Sum.inl K))) he hExt
    · exact (Set.disjoint_left.mp (blockEdgeSetV_disjoint_markExteriorEdges Ssub C M)) heBlock hMark
  have hK0vert : K0.verts ⊆ J.verts := by
    intro x hx
    rcases hx with ⟨u, -, rfl⟩
    obtain ⟨w, huw⟩ := vertex_incident_of_connected_two
      (C.toSimpleGraph.induce Sset) hSconn hTwoS u
    have heK0 : s((u.1.1 : V), (w.1.1 : V)) ∈ K0.edgeSet := by
      change s((u.1.1 : V), (w.1.1 : V)) ∈ (inducedBlockSubgraph Ssub C Sset).edgeSet
      rw [inducedBlockSubgraph, graphImageSubgraph_edgeSet]
      refine ⟨s(u, w), ?_, ?_⟩
      · exact (SimpleGraph.mem_edgeSet (G := C.toSimpleGraph.induce Sset)).mpr huw
      · simp
    have heK : s((u.1.1 : V), (w.1.1 : V)) ∈ J.edgeSet := hK0edge heK0
    exact SimpleGraph.Subgraph.mem_verts_of_mem_edge heK (Sym2.mem_mk_left _ _)
  have hE_le : ∀ v ∈ Sset, v ∉ M → (exteriorSubgraph Ssub C v).edgeSet ⊆ J.edgeSet := by
    intro v hvS hvnotM
    intro e he
    have heExt : e ∈ exteriorEdgeSet Ssub C v := by
      simpa [exteriorSubgraph_edgeSet] using he
    change e ∈ (largeBlockJEq Ssub C M U (Sum.inl K) (Sum.inl K)).sub.edgeSet
    rw [largeBlockJEq_edgeSet]
    rw [hcoord]
    refine ⟨exteriorEdgeSet_subset_H Ssub C v heExt, ?_⟩
    have hv_not : v ∉ componentVertices (C.toSimpleGraph) U K := by
      simpa [Sset, componentComplementSet] using hvS
    have hnotExt : e ∉ chainExteriorEdges Ssub C U (Sum.inl K) := by
      have hdisjExt := exteriorEdgeSet_disjoint_iUnion H C
        (componentVertices (C.toSimpleGraph) U K) hv_not
      have hnotUnion := (Set.disjoint_left.mp hdisjExt) heExt
      simpa [chainExteriorEdges, chainInteriorVertices] using hnotUnion
    have hnotMark : e ∉ markExteriorEdges Ssub C M :=
      (Set.disjoint_left.mp (exteriorEdgeSet_disjoint_markExteriorEdges H C M hvnotM)) heExt
    intro hmem
    rw [Set.mem_union] at hmem
    rcases hmem with hAB | hMark
    · rw [Set.mem_union] at hAB
      rcases hAB with hBC | hExt
      · exact (Set.disjoint_left.mp
          (exteriorEdgeSet_disjoint_blockChainEdgesV Ssub C U v (Sum.inl K))) heExt hBC
      · exact hnotExt hExt
    · exact hnotMark hMark
  constructor
  · exact hK0vert
  · intro v hvS hvnotM x hx
    rcases exteriorSubgraph_verts_root_or_incident Ssub C v hx with hroot | ⟨e, he, hxe⟩
    · subst x
      exact hK0vert ⟨⟨v, hvS⟩, by simp, rfl⟩
    · have heJ : e ∈ J.edgeSet := hE_le v hvS hvnotM he
      exact SimpleGraph.Subgraph.mem_verts_of_mem_edge heJ hxe

lemma largeBlockJEq_some_inl_verts_eq_inter
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (K : ((C.toSimpleGraph).induce U).ConnectedComponent)
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty) :
    (largeBlockJEq (H : StampedSubgraph G S) C M U
      (Sum.inl K) (Sum.inl K)).sub.verts =
      (largeBlockJ (H : StampedSubgraph G S) C M U
        (some (Sum.inl K))).sub.verts ∩
      (largeBlockJ (H : StampedSubgraph G S) C M U none).sub.verts := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let Sset : Set C := componentComplementSet (C.toSimpleGraph) U K
  let Jc := largeBlockJ Ssub C M U (some (Sum.inl K))
  let Jm := largeBlockJEq Ssub C M U (Sum.inl K) (Sum.inl K)
  let J0 := largeBlockJ Ssub C M U none
  let K0 := inducedBlockSubgraph Ssub C Sset
  have hBlockTwo : 2 ≤ Nat.card C :=
    two_le_natCard_of_edgeSet_nonempty C.toSimpleGraph hEdge
  have hJc_verts : Jc.sub.verts =
      Set.iUnion (fun v : Sset => (exteriorSubgraph Ssub C v.1).verts) := by
    simpa [Jc, Sset] using
      largeBlockJ_some_inl_verts_eq H C M U hU K hMcard hGconn hnoBridge hdeg hEdge
  have hJ0_verts : J0.sub.verts =
      (fullBlockSubgraph Ssub C).verts ∪
        Set.iUnion (fun v : {v : C // v ∉ M} => (exteriorSubgraph Ssub C v.1).verts) := by
    apply Set.Subset.antisymm
    · intro x hx
      rcases largeBlockJ_none_cover H C M U hU hx with hxFull | ⟨v, hvnotM, hxv⟩
      · exact Or.inl hxFull
      · refine Or.inr ?_
        rw [Set.mem_iUnion]
        exact ⟨⟨v, hvnotM⟩, hxv⟩
    · intro x hx
      rcases hx with hxFull | hxE
      · exact (fullBlockSubgraph_le_largeBlockJ_none Ssub C M U hBlockTwo).1 hxFull
      · rw [Set.mem_iUnion] at hxE
        rcases hxE with ⟨v, hxv⟩
        exact (exteriorSubgraph_le_largeBlockJ_none H C M U hU hBlockTwo v.2).1 hxv
  have hJm_verts : Jm.sub.verts =
      K0.verts ∪
        Set.iUnion (fun v : {v : C // v ∈ Sset ∧ v ∉ M} =>
          (exteriorSubgraph Ssub C v.1).verts) := by
    have hcont := largeBlockJEq_some_inl_containments H C M U hU K
      hMcard hGconn hnoBridge hdeg
    apply Set.Subset.antisymm
    · intro x hx
      rcases largeBlockJEq_some_inl_cover_self H C M U K hx with hx0 | ⟨v, hvS, hvnotM, hxv⟩
      · exact Or.inl hx0
      · refine Or.inr ?_
        rw [Set.mem_iUnion]
        exact ⟨⟨v, hvS, hvnotM⟩, hxv⟩
    · intro x hx
      rcases hx with hx0 | hxE
      · exact hcont.1 hx0
      · rw [Set.mem_iUnion] at hxE
        rcases hxE with ⟨v, hxv⟩
        exact hcont.2 v.1 v.2.1 v.2.2 hxv
  have hJm_to_Jc : Jm.sub.verts ⊆ Jc.sub.verts := by
    intro x hx
    rw [mem_largeBlockJEq_verts_iff] at hx
    rcases hx with ⟨e, he, hxe⟩
    rw [mem_largeBlockJ_verts_iff]
    have he' : e ∈ Ssub.sub.edgeSet \
        largeBlockCoordEdges Ssub C M U (some (Sum.inl K)) := by
      rw [largeBlockCoordEdgesEq_self] at he
      refine ⟨he.1, ?_⟩
      intro hXc
      exact he.2 (Or.inl hXc)
    exact ⟨e, he', hxe⟩
  have hJm_to_J0 : Jm.sub.verts ⊆ J0.sub.verts := by
    intro x hx
    rw [mem_largeBlockJEq_verts_iff] at hx
    rcases hx with ⟨e, he, hxe⟩
    rw [mem_largeBlockJ_verts_iff]
    have he' : e ∈ Ssub.sub.edgeSet \
        largeBlockCoordEdges Ssub C M U none := by
      rw [largeBlockCoordEdgesEq_self] at he
      refine ⟨he.1, ?_⟩
      intro hXm
      exact he.2 (Or.inr hXm)
    exact ⟨e, he', hxe⟩
  apply Set.Subset.antisymm
  · intro x hx
    exact ⟨hJm_to_Jc hx, hJm_to_J0 hx⟩
  · intro x hx
    rw [Set.mem_inter_iff] at hx
    rcases hx with ⟨hxJc, hxJ0⟩
    rw [hJc_verts] at hxJc
    rw [Set.mem_iUnion] at hxJc
    rcases hxJc with ⟨vS, hxv⟩
    rw [hJ0_verts] at hxJ0
    rcases hxJ0 with hxFull | hxJ0E
    · rcases hxFull with ⟨w, -, rfl⟩
      have hwE : (w.1.1 : V) ∈ (exteriorSubgraph Ssub C w).verts :=
        exteriorSubgraph_self_mem_verts Ssub C w
      have hvw : w = vS.1 := by
        by_contra hne
        exact (Set.disjoint_left.mp (exteriorSubgraph_verts_disjoint H C hne)) hwE hxv
      have hwSset : w ∈ Sset := by
        rw [hvw]
        exact vS.2
      rw [hJm_verts]
      left
      exact ⟨⟨w, hwSset⟩, by simp, rfl⟩
    · rw [Set.mem_iUnion] at hxJ0E
      rcases hxJ0E with ⟨wS, hxw⟩
      have hw_eq : wS.1 = vS.1 := by
        by_contra hne
        exact (Set.disjoint_left.mp (exteriorSubgraph_verts_disjoint H C hne)) hxw hxv
      have hwSset : wS.1 ∈ Sset := by
        rw [hw_eq]
        exact vS.2
      rw [hJm_verts]
      right
      rw [Set.mem_iUnion]
      exact ⟨⟨wS.1, hwSset, wS.2⟩, hxw⟩

lemma largeBlockJEq_self_rank_inl
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (K : ((C.toSimpleGraph).induce U).ConnectedComponent)
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (hTop : stampedRank F (H : StampedSubgraph G S) =
      blockRank F (H : StampedSubgraph G S) C) :
    stampedRank F (largeBlockJEq (H : StampedSubgraph G S) C M U
      (Sum.inl K) (Sum.inl K)) =
      stampedRank F (largeBlockJ (H : StampedSubgraph G S) C M U
        (some (Sum.inl K))) := by
  classical
  let Ssub := (H : StampedSubgraph G S)
  let Gc := C.toSimpleGraph
  let Sset : Set C := componentComplementSet (C.toSimpleGraph) U K
  let Xm : Set (Sym2 V) := markExteriorEdges Ssub C M
  let Xc : Set (Sym2 V) := chainCoordEdges Ssub C U (Sum.inl K)
  let Jc : StampedSubgraph G S := largeBlockJ Ssub C M U (some (Sum.inl K))
  let Jm : StampedSubgraph G S := largeBlockJEq Ssub C M U (Sum.inl K) (Sum.inl K)
  let J0 : StampedSubgraph G S := largeBlockJ Ssub C M U none
  let I := {v : C // v ∈ M}
  have hBlockTwo : 2 ≤ Nat.card C := two_le_natCard_of_edgeSet_nonempty Gc hEdge
  have hXm_sub_H : Xm ⊆ Ssub.sub.edgeSet := by
    intro e he
    rw [show Xm = markExteriorEdges Ssub C M from rfl] at he
    rw [markExteriorEdges, Set.mem_iUnion] at he
    rcases he with ⟨v, hv⟩
    exact exteriorEdgeSet_subset_H Ssub C v.1 hv
  have hXc_disj_Xm : Disjoint Xc Xm := by
    have h := largeBlockCoordEdges_disjoint H C M U hU
    have h' : Disjoint (largeBlockCoordEdges Ssub C M U (some (Sum.inl K)))
        (largeBlockCoordEdges Ssub C M U none) :=
      h (show some (Sum.inl K) ≠ none by simp)
    simpa [largeBlockCoordEdges, Xc, Xm] using h'
  have hJc_edge : Jc.sub.edgeSet = Ssub.sub.edgeSet \ Xc := by
    rw [show Jc.sub.edgeSet = Ssub.sub.edgeSet \
        largeBlockCoordEdges Ssub C M U (some (Sum.inl K)) from
        largeBlockJ_edgeSet Ssub C M U (some (Sum.inl K))]
    rfl
  have hJm_edge : Jm.sub.edgeSet = Ssub.sub.edgeSet \ (Xc ∪ Xm) := by
    rw [show Jm.sub.edgeSet = Ssub.sub.edgeSet \
        largeBlockCoordEdgesEq Ssub C M U (Sum.inl K) (Sum.inl K) from
        largeBlockJEq_edgeSet Ssub C M U (Sum.inl K) (Sum.inl K)]
    rw [largeBlockCoordEdgesEq_self]
  have hJm_sub : Jm.sub.edgeSet = Jc.sub.edgeSet \ Xm := by
    rw [hJm_edge, hJc_edge, Set.sdiff_sdiff]
  have hJm_le_Jc : Jm ≤ Jc := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro x hx
        rw [mem_largeBlockJEq_verts_iff] at hx
        rcases hx with ⟨e, he, hxe⟩
        rw [mem_largeBlockJ_verts_iff]
        have heJm : e ∈ Jm.sub.edgeSet := by
          rw [largeBlockJEq_edgeSet]
          exact he
        have heJc : e ∈ Jc.sub.edgeSet := by
          rw [hJm_sub] at heJm
          exact heJm.1
        have he' : e ∈ Ssub.sub.edgeSet \
            largeBlockCoordEdges Ssub C M U (some (Sum.inl K)) := by
          change e ∈ Ssub.sub.edgeSet \ Xc
          rw [← hJc_edge]
          exact heJc
        exact ⟨e, he', hxe⟩
      · intro x y hxy
        have he : s(x, y) ∈ Jm.sub.edgeSet := (SimpleGraph.Subgraph.mem_edgeSet).mpr hxy
        rw [hJm_sub] at he
        exact (SimpleGraph.Subgraph.mem_edgeSet).mp he.1
    · intro e he
      have heJm : e ∈ Jm.sub.edgeSet := (Jm.stamp_support e).mp he
      have heJc : e ∈ Jc.sub.edgeSet := by
        rw [hJm_sub] at heJm
        exact heJm.1
      have heJmK : e ∈ (complementEdgeSubgraph Ssub
          (largeBlockCoordEdgesEq Ssub C M U (Sum.inl K) (Sum.inl K))).edgeSet := by
        rw [complementEdgeSubgraph_edgeSet, ← largeBlockJEq_edgeSet]
        exact heJm
      have hJm_stamp : Jm.stamp e = Ssub.stamp e := by
        simp [Jm, largeBlockJEq, complementStamped, StampedSubgraph.ofSubgraph, heJmK]
      have heJcK : e ∈ (complementEdgeSubgraph Ssub
          (largeBlockCoordEdges Ssub C M U (some (Sum.inl K)))).edgeSet := by
        rw [complementEdgeSubgraph_edgeSet, ← largeBlockJ_edgeSet]
        exact heJc
      have hJc_stamp : Jc.stamp e = Ssub.stamp e := by
        simp [Jc, largeBlockJ, complementStamped, StampedSubgraph.ofSubgraph, heJcK]
      rw [hJm_stamp, hJc_stamp]
  have hXsub : Xm ⊆ Jc.sub.edgeSet := by
    intro e he
    rw [hJc_edge]
    refine ⟨hXm_sub_H he, ?_⟩
    intro hXc
    exact (Set.disjoint_left.mp hXc_disj_Xm) hXc he
  let JcConn : ConnStampedSubgraph G S :=
    ConnStampedSubgraph.mk Jc
      (largeBlockJ_some_inl_connected H C M U hU K hMcard hGconn hnoBridge hdeg)
  let JmConn : ConnStampedSubgraph G S :=
    ConnStampedSubgraph.mk Jm
      (largeBlockJEq_some_inl_connected_self H C M U hU K hMcard hGconn hnoBridge hdeg)
  have hvJc : vertexCount Jc ≤ edgeCount Jc + 1 + distinguishedCount F Jc := by
    have h := vertexCount_le_edgeCount_add_one JcConn
    change vertexCount Jc ≤ edgeCount Jc + 1 at h
    omega
  have hvJm : vertexCount Jm ≤ edgeCount Jm + 1 + distinguishedCount F Jm := by
    have h := vertexCount_le_edgeCount_add_one JmConn
    change vertexCount Jm ≤ edgeCount Jm + 1 at h
    omega
  have hJm_verts_inter := largeBlockJEq_some_inl_verts_eq_inter H C M U hU K
    hMcard hGconn hnoBridge hdeg hEdge
  have hrem_set : Jc.sub.verts \ Jm.sub.verts = Ssub.sub.verts \ J0.sub.verts := by
    rw [show Jm.sub.verts = Jc.sub.verts ∩ J0.sub.verts from hJm_verts_inter]
    rw [Set.sdiff_inter]
    simp only [Set.sdiff_self, Set.empty_union]
    apply Set.Subset.antisymm
    · intro x hx
      exact ⟨(largeBlockJ_le Ssub C M U (some (Sum.inl K))).1.1 hx.1, hx.2⟩
    · intro x hx
      rcases hx with ⟨hxH, hxNotJ0⟩
      have hH0 : x ∈ Ssub.sub.verts \ J0.sub.verts := ⟨hxH, hxNotJ0⟩
      constructor
      · rw [largeBlockJ_none_removed_verts H C M U hU hBlockTwo] at hH0
        rw [Set.mem_iUnion] at hH0
        rcases hH0 with ⟨vM, hvM⟩
        have hvSset : vM.1 ∈ Sset := by
          show vM.1 ∉ componentVertices (C.toSimpleGraph) U K
          intro hvSK
          have hvU : vM.1 ∈ U := componentVertices_subset (C.toSimpleGraph) U K hvSK
          have hvnotU : vM.1 ∉ U := by
            rw [hU]
            simpa using vM.2
          exact hvnotU hvU
        exact (exteriorSubgraph_verts_subset_largeBlockJ_some_inl H C M U hU K
          hMcard hGconn hnoBridge hdeg hEdge vM.1 hvSset) hvM.1
      · exact hxNotJ0
  have hrem : (Jc.sub.verts \ Jm.sub.verts).ncard =
      ∑ v : I, (Nat.card (exteriorComponent H C v.1) - 1) := by
    rw [hrem_set]
    simpa [I, J0] using largeBlockJ_none_removed_verts_ncard H C M U hU hBlockTwo
  have hdecomp : stampedRank F Ssub = blockRank F Ssub C +
      ∑ K : (outsideBlockGraph Ssub C).ConnectedComponent, exteriorRank F Ssub C K := by
    simpa [Ssub] using stampedRank_eq_blockRank_add_sum_exteriorRank F H C
  have hsum0 : (∑ K : (outsideBlockGraph Ssub C).ConnectedComponent,
      exteriorRank F Ssub C K) = 0 := by
    have hTop' : stampedRank F Ssub = blockRank F Ssub C := by
      simpa [Ssub] using hTop
    omega
  have hterm0 : ∀ K : (outsideBlockGraph Ssub C).ConnectedComponent,
      exteriorRank F Ssub C K = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ)
      (f := fun K : (outsideBlockGraph Ssub C).ConnectedComponent =>
        exteriorRank F Ssub C K)
      (by intro K hK; exact Nat.zero_le _)).mp (by simpa using hsum0)
    intro K
    exact h K (Finset.mem_univ K)
  have hFX : (((F : Set (Sym2 V)) ∩ Xm).ncard) = 0 := by
    rw [show Xm = markExteriorEdges Ssub C M from rfl,
      F_inter_markExteriorEdges_ncard]
    apply Finset.sum_eq_zero
    intro v hv
    have hrank0 : exteriorRank F Ssub C (exteriorComponent H C v.1) = 0 :=
      hterm0 (exteriorComponent H C v.1)
    exact (exteriorDistinguished_eq_zero_and_edgeSet_ncard_of_rank_zero F H C
      (exteriorComponent H C v.1) hrank0).1
  have hXcard : Xm.ncard =
      ∑ v : I, (Nat.card (exteriorComponent H C v.1) - 1) := by
    rw [show Xm = markExteriorEdges Ssub C M from rfl, markExteriorEdges_ncard]
    apply Finset.sum_congr rfl
    intro v hv
    have hrank0 : exteriorRank F Ssub C (exteriorComponent H C v.1) = 0 :=
      hterm0 (exteriorComponent H C v.1)
    exact (exteriorDistinguished_eq_zero_and_edgeSet_ncard_of_rank_zero F H C
      (exteriorComponent H C v.1) hrank0).2
  have hdrop := stampedRank_sub_complement F Jc Jm Xm hJm_le_Jc hJm_sub hXsub hvJc hvJm
  rw [hrem, hXcard, hFX] at hdrop
  change stampedRank F Jm = stampedRank F Jc
  omega

lemma largeBlockJEq_self_rank
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (i0 : ChainIndex (C.toSimpleGraph) U)
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (hTop : stampedRank F (H : StampedSubgraph G S) =
      blockRank F (H : StampedSubgraph G S) C) :
    stampedRank F (largeBlockJEq (H : StampedSubgraph G S) C M U i0 i0) =
      stampedRank F (largeBlockJ (H : StampedSubgraph G S) C M U (some i0)) := by
  cases i0 with
  | inl K =>
      exact largeBlockJEq_self_rank_inl F H C M U hU K hMcard hGconn hnoBridge hdeg hEdge hTop
  | inr eM =>
      exact largeBlockJEq_self_rank_inr F H C M U hU eM hGconn hnoBridge hEdge hTop

lemma satisfiesExactCover_apply
    {ι : Type*} [Fintype ι]
    (Q : ConnStampedSubgraph G S → ℝ) (hQ : SatisfiesExactCover Q)
    (H : ConnStampedSubgraph G S) (p : ℕ) (J : ι → ConnStampedSubgraph G S)
    (hp : 1 ≤ p) (hJ : IsExactCover H p J) :
    Q H ^ p ≤ ∏ i, Q (J i) := by
  classical
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let J' : Fin n → ConnStampedSubgraph G S := fun k => J (e.symm k)
  have hJ' : IsExactCover H p J' := by
    refine ⟨?_, ?_, ?_⟩
    · intro k
      exact hJ.1 (e.symm k)
    · intro k
      exact hJ.2.1 (e.symm k)
    · intro e0 he0
      have hcard : Nat.card {k : Fin n // e0 ∈ (J' k).1.sub.edgeSet} =
          Nat.card {i : ι // e0 ∈ (J i).1.sub.edgeSet} := by
        apply Nat.card_congr
        let f : {k : Fin n // e0 ∈ (J' k).1.sub.edgeSet} ≃
            {i : ι // e0 ∈ (J i).1.sub.edgeSet} :=
          { toFun := fun k => ⟨e.symm k.1, by simpa [J'] using k.2⟩
            invFun := fun i => ⟨e i.1, by simpa [J'] using i.2⟩
            left_inv := by
              intro k
              apply Subtype.ext
              simp
            right_inv := by
              intro i
              apply Subtype.ext
              simp }
        exact f
      rw [hcard]
      exact hJ.2.2 e0 he0
  have hQbound : Q H ^ p ≤ ∏ k : Fin n, Q (J' k) :=
    hQ H p J' hp hJ'
  have hprod : (∏ k : Fin n, Q (J' k)) = ∏ i : ι, Q (J i) := by
    simpa [J'] using Equiv.prod_comp e.symm (fun i => Q (J i))
  simpa [hprod] using hQbound

lemma inl_not_mem_distinguishedChainFinset
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (U : Set C) (K : ((C.toSimpleGraph).induce U).ConnectedComponent) :
    Sum.inl K ∉ distinguishedChainFinset F H C U := by
  classical
  simp [distinguishedChainFinset]

lemma inr_mem_distinguishedChainFinset_iff
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (U : Set C) (eM : ((C.toSimpleGraph).induce Uᶜ).edgeSet) :
    Sum.inr eM ∈ distinguishedChainFinset F H C U ↔
      Sym2.map (fun v : C => (v.1.1 : V))
        (chainBaseEdge (C.toSimpleGraph) U eM) ∈ F := by
  classical
  simp [distinguishedChainFinset]

lemma prod_eq_const_pow_of_mem_subset
    {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℝ) (S : Finset α)
    (c₁ c₂ : ℝ) (h1 : ∀ a, a ∉ S → f a = c₁) (h2 : ∀ a ∈ S, f a = c₂) :
    ∏ a, f a = c₁ ^ (Fintype.card α - S.card) * c₂ ^ S.card := by
  classical
  have hsub : S ⊆ (Finset.univ : Finset α) := Finset.subset_univ S
  rw [← Finset.prod_sdiff hsub (f := f)]
  have hcomp : (∏ x ∈ (Finset.univ : Finset α) \ S, f x) =
      c₁ ^ (Fintype.card α - S.card) := by
    rw [Finset.prod_eq_pow_card (f := f) (b := c₁) (fun a ha => h1 a (by simpa using ha))]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hS : (∏ x ∈ S, f x) = c₂ ^ S.card := by
    rw [Finset.prod_eq_pow_card (f := f) (b := c₂) h2]
  rw [hcomp, hS]

lemma largeBlockJ_chain_rank_group
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (i : ChainIndex (C.toSimpleGraph) U)
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (hMsub : blockBasicMarks F H C ⊆ M)
    (g : ℕ) (hg : stampedRank F (H : StampedSubgraph G S) = g) :
    stampedRank F (largeBlockJ (H : StampedSubgraph G S) C M U (some i)) =
      if i ∈ distinguishedChainFinset F H C U then g - 2 else g - 1 := by
  classical
  cases i with
  | inl K =>
      have hrank := largeBlockJ_some_inl_rank F H C M U hU K
        hMcard hGconn hnoBridge hdeg hEdge hMsub
      have hnot : Sum.inl K ∉ distinguishedChainFinset F H C U :=
        inl_not_mem_distinguishedChainFinset F H C U K
      rw [if_neg hnot]
      omega
  | inr eM =>
      have hrank := largeBlockJ_some_inr_rank F H C M U eM hGconn hnoBridge hEdge
      by_cases hmem : Sum.inr eM ∈ distinguishedChainFinset F H C U
      · rw [if_pos hmem]
        have himg : Sym2.map (fun v : C => (v.1.1 : V))
            (chainBaseEdge (C.toSimpleGraph) U eM) ∈ F :=
          (inr_mem_distinguishedChainFinset_iff F H C U eM).mp hmem
        rw [if_pos himg] at hrank
        omega
      · rw [if_neg hmem]
        have himg : Sym2.map (fun v : C => (v.1.1 : V))
            (chainBaseEdge (C.toSimpleGraph) U eM) ∉ F := by
          intro hF
          exact hmem ((inr_mem_distinguishedChainFinset_iff F H C U eM).mpr hF)
        rw [if_neg himg] at hrank
        omega

lemma largeBlock_chain_prod_rankSum
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (hMsub : blockBasicMarks F H C ⊆ M)
    (W : ConnStampedSubgraph G S → ℝ)
    (g : ℕ) (hg : stampedRank F (H : StampedSubgraph G S) = g) :
    (∏ i : ChainIndex (C.toSimpleGraph) U,
      rankSum F W (stampedRank F (largeBlockJ (H : StampedSubgraph G S) C M U (some i)))) =
      (rankSum F W (g - 1)) ^
          (Nat.card (ChainIndex (C.toSimpleGraph) U) -
            (distinguishedChainFinset F H C U).card) *
        (rankSum F W (g - 2)) ^
          (distinguishedChainFinset F H C U).card := by
  classical
  let D := distinguishedChainFinset F H C U
  have hfun : (fun i : ChainIndex (C.toSimpleGraph) U =>
      rankSum F W (stampedRank F
        (largeBlockJ (H : StampedSubgraph G S) C M U (some i)))) =
      fun i : ChainIndex (C.toSimpleGraph) U =>
        rankSum F W (if i ∈ D then g - 2 else g - 1) := by
    funext i
    rw [largeBlockJ_chain_rank_group F H C M U hU i hMcard hGconn hnoBridge hdeg hEdge hMsub g hg]
  rw [hfun]
  rw [prod_eq_const_pow_of_mem_subset
    (fun i : ChainIndex (C.toSimpleGraph) U =>
      rankSum F W (if i ∈ D then g - 2 else g - 1))
    D (rankSum F W (g - 1)) (rankSum F W (g - 2))
    (by intro i hi; simp [hi])
    (by intro i hi; simp [hi])]
  rw [distinguishedChainFinset_card F H C M U hU hMsub]
  rw [Nat.card_eq_fintype_card]

lemma largeBlock_option_prod_rankSum
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (hMsub : blockBasicMarks F H C ⊆ M)
    (W : ConnStampedSubgraph G S → ℝ)
    (g : ℕ) (hg : stampedRank F (H : StampedSubgraph G S) = g) :
    (∏ i : Option (ChainIndex (C.toSimpleGraph) U),
      rankSum F W (stampedRank F
        (largeBlockJ (H : StampedSubgraph G S) C M U i))) =
      rankSum F W (blockRank F (H : StampedSubgraph G S) C) *
        (rankSum F W (g - 1)) ^
          (Nat.card (ChainIndex (C.toSimpleGraph) U) -
            blockDistinguished F (H : StampedSubgraph G S) C) *
        (rankSum F W (g - 2)) ^
          blockDistinguished F (H : StampedSubgraph G S) C := by
  classical
  have hBlockTwo : 2 ≤ Nat.card C :=
    two_le_natCard_of_edgeSet_nonempty C.toSimpleGraph hEdge
  rw [Fintype.prod_option]
  rw [largeBlockJ_none_rank F H C M U hU hBlockTwo hMsub]
  rw [largeBlock_chain_prod_rankSum F H C M U hU hMcard hGconn hnoBridge hdeg hEdge hMsub W g hg]
  rw [distinguishedChainFinset_card F H C M U hU hMsub]
  rw [mul_assoc]

lemma largeBlockEq_prod_rankSum
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (i0 : ChainIndex (C.toSimpleGraph) U)
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (hMsub : blockBasicMarks F H C ⊆ M)
    (W : ConnStampedSubgraph G S → ℝ)
    (g : ℕ) (hg : stampedRank F (H : StampedSubgraph G S) = g)
    (hTop : blockRank F (H : StampedSubgraph G S) C =
      stampedRank F (H : StampedSubgraph G S)) :
    (∏ i : ChainIndex (C.toSimpleGraph) U,
      rankSum F W (stampedRank F
        (largeBlockJEq (H : StampedSubgraph G S) C M U i0 i))) =
      (rankSum F W (g - 1)) ^
          (Nat.card (ChainIndex (C.toSimpleGraph) U) -
            blockDistinguished F (H : StampedSubgraph G S) C) *
        (rankSum F W (g - 2)) ^
          blockDistinguished F (H : StampedSubgraph G S) C := by
  classical
  have hrank_eq : ∀ i : ChainIndex (C.toSimpleGraph) U,
      stampedRank F (largeBlockJEq (H : StampedSubgraph G S) C M U i0 i) =
        stampedRank F (largeBlockJ (H : StampedSubgraph G S) C M U (some i)) := by
    intro i
    by_cases hi : i = i0
    · subst i
      exact largeBlockJEq_self_rank F H C M U hU i0 hMcard hGconn hnoBridge hdeg hEdge hTop.symm
    · rw [largeBlockJEq_eq_largeBlockJ_of_ne (H : StampedSubgraph G S) C M U i0 i hi]
  have hprod_eq : (∏ i : ChainIndex (C.toSimpleGraph) U,
      rankSum F W (stampedRank F
        (largeBlockJEq (H : StampedSubgraph G S) C M U i0 i))) =
      (∏ i : ChainIndex (C.toSimpleGraph) U,
        rankSum F W (stampedRank F
          (largeBlockJ (H : StampedSubgraph G S) C M U (some i)))) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [hrank_eq i]
  rw [hprod_eq]
  rw [largeBlock_chain_prod_rankSum F H C M U hU hMcard hGconn hnoBridge hdeg hEdge hMsub W g hg]
  rw [distinguishedChainFinset_card F H C M U hU hMsub]

lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  have aux : ∀ s : Finset ι, (∀ i ∈ s, 0 ≤ f i) →
      (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro hf
        simp
    | insert a s ha ih =>
        intro hf
        have hfa : 0 ≤ f a := hf a (by simp)
        have hfs : ∀ i ∈ s, 0 ≤ f i := by
          intro i hi
          exact hf i (by simp [hi])
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow hfa (Finset.prod_nonneg hfs)]
        rw [ih hfs]
  exact aux s hf

lemma holder_finset {α J : Type*} [Fintype α] [DecidableEq J] :
    ∀ (n : ℕ), 1 ≤ n → ∀ (s : Finset J), s.card = n →
      ∀ (f : J → α → ℝ), (∀ j x, 0 ≤ f j x) →
        ∑ x : α, ∏ j ∈ s, f j x ≤
          ∏ j ∈ s, (∑ x : α, (f j x) ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro hn s hs f hf
      by_cases hn1 : n = 1
      · rw [hn1] at hs ⊢
        have hcard : s.card = 1 := hs
        obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp hcard
        rw [hj0]
        simp
      · have hn2 : 2 ≤ n := by omega
        have hne : s.Nonempty := Finset.card_pos.mp (by omega : 0 < s.card)
        obtain ⟨j0, hj0⟩ := hne
        let s' : Finset J := s.erase j0
        have hs' : s'.card = n - 1 := by
          rw [Finset.card_erase_of_mem hj0, hs]
        let q : ℝ := (n : ℝ) / (n - 1 : ℝ)
        have hnR : (1 : ℝ) < (n : ℝ) := by
          exact_mod_cast (by omega : 1 < n)
        have hnm1R : (0 : ℝ) < (n - 1 : ℝ) := by
          exact_mod_cast (by omega : 0 < n - 1)
        have hpq : Real.HolderConjugate (n : ℝ) q := by
          rw [Real.holderConjugate_iff]
          refine ⟨hnR, ?_⟩
          dsimp [q]
          field_simp [hnm1R.ne', hnR.ne']
          ring
        let hfun : J → α → ℝ := fun j x => (f j x) ^ q
        have hhfun : ∀ j x, 0 ≤ hfun j x := by
          intro j x
          exact Real.rpow_nonneg (hf j x) q
        have hHolder := Real.inner_le_Lp_mul_Lq_of_nonneg
          (s := Finset.univ)
          (f := fun x => f j0 x)
          (g := fun x => ∏ j ∈ s', f j x)
          (p := (n : ℝ)) (q := q) hpq
          (by intro x hx; exact hf j0 x)
          (by intro x hx; exact Finset.prod_nonneg (by intro j hj; exact hf j x))
        have hLHS : (∑ x : α, ∏ j ∈ s, f j x) =
            ∑ x : α, f j0 x * ∏ j ∈ s', f j x := by
          apply Finset.sum_congr rfl
          intro x hx
          exact (Finset.mul_prod_erase s (fun j => f j x) hj0).symm
        have hsumq : (∑ x : α, (∏ j ∈ s', f j x) ^ q) =
            ∑ x : α, ∏ j ∈ s', hfun j x := by
          apply Finset.sum_congr rfl
          intro x hx
          dsimp [hfun]
          rw [finset_prod_rpow_nonneg s' (fun j => f j x)
            (by intro j hj; exact hf j x) q]
        have hpow (j : J) : (∑ x : α, hfun j x ^ ((n - 1 : ℕ) : ℝ)) =
            ∑ x : α, (f j x) ^ (n : ℝ) := by
          apply Finset.sum_congr rfl
          intro x hx
          dsimp [hfun]
          rw [← Real.rpow_mul (hf j x)]
          congr 1
          dsimp [q]
          field_simp [hnm1R.ne']
          rw [Nat.cast_sub (by omega : 1 ≤ n)]
          ring
        have hind := ih (n - 1) (by omega) (by omega) s' hs' hfun hhfun
        have hind' : (∑ x : α, (∏ j ∈ s', f j x) ^ q) ≤
            ∏ j ∈ s', (∑ x : α, (f j x) ^ (n : ℝ)) ^
              (1 / ((n - 1 : ℕ) : ℝ)) := by
          rw [hsumq]
          have hR : (∏ j ∈ s',
              (∑ x : α, hfun j x ^ ((n - 1 : ℕ) : ℝ)) ^
                (1 / ((n - 1 : ℕ) : ℝ))) =
              ∏ j ∈ s', (∑ x : α, (f j x) ^ (n : ℝ)) ^
                (1 / ((n - 1 : ℕ) : ℝ)) := by
            apply Finset.prod_congr rfl
            intro j hj
            rw [hpow j]
          rw [hR] at hind
          exact hind
        have hqpos : 0 < q := by
          dsimp [q]
          positivity
        have hgs_nonneg : 0 ≤ ∑ x : α, (∏ j ∈ s', f j x) ^ q := by
          apply Finset.sum_nonneg
          intro x hx
          exact Real.rpow_nonneg
            (Finset.prod_nonneg (by intro j hj; exact hf j x)) q
        have hbound_q : (∑ x : α, (∏ j ∈ s', f j x) ^ q) ^ (1 / q) ≤
            (∏ j ∈ s', (∑ x : α, (f j x) ^ (n : ℝ)) ^
              (1 / ((n - 1 : ℕ) : ℝ))) ^ (1 / q) := by
          exact Real.rpow_le_rpow hgs_nonneg hind' (by positivity)
        have hRHS : (∏ j ∈ s', (∑ x : α, (f j x) ^ (n : ℝ)) ^
              (1 / ((n - 1 : ℕ) : ℝ))) ^ (1 / q) =
            ∏ j ∈ s', (∑ x : α, (f j x) ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
          rw [finset_prod_rpow_nonneg s'
            (fun j => (∑ x : α, (f j x) ^ (n : ℝ)) ^
              (1 / ((n - 1 : ℕ) : ℝ)))
            (by
              intro j hj
              exact Real.rpow_nonneg
                (Finset.sum_nonneg (by intro x hx; exact Real.rpow_nonneg (hf j x) (n : ℝ)))
                _)
            (1 / q)]
          apply Finset.prod_congr rfl
          intro j hj
          rw [← Real.rpow_mul
            (Finset.sum_nonneg (by intro x hx; exact Real.rpow_nonneg (hf j x) (n : ℝ)))]
          congr 1
          dsimp [q]
          field_simp [hnm1R.ne']
          rw [Nat.cast_sub (by omega : 1 ≤ n)]
          ring
        have hRHS' : (∏ j ∈ s', (∑ x : α, (f j x) ^ (n : ℝ)) ^
              (((n - 1 : ℕ) : ℝ)⁻¹)) ^ (q⁻¹) =
            ∏ j ∈ s', (∑ x : α, (f j x) ^ (n : ℝ)) ^ ((n : ℝ)⁻¹) := by
          simpa [one_div] using hRHS
        have hfirst_nonneg : 0 ≤ (∑ x : α, (f j0 x) ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
          exact Real.rpow_nonneg
            (Finset.sum_nonneg (by intro x hx; exact Real.rpow_nonneg (hf j0 x) (n : ℝ)))
            _
        have hHolder' : (∑ x : α, f j0 x * ∏ j ∈ s', f j x) ≤
            (∑ x : α, (f j0 x) ^ (n : ℝ)) ^ (1 / (n : ℝ)) *
              ∏ j ∈ s', (∑ x : α, (f j x) ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
          calc
            (∑ x : α, f j0 x * ∏ j ∈ s', f j x)
                ≤ (∑ x : α, (f j0 x) ^ (n : ℝ)) ^ (1 / (n : ℝ)) *
                    (∑ x : α, (∏ j ∈ s', f j x) ^ q) ^ (1 / q) := hHolder
            _ ≤ (∑ x : α, (f j0 x) ^ (n : ℝ)) ^ (1 / (n : ℝ)) *
                  ∏ j ∈ s', (∑ x : α, (f j x) ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
              have hb := hbound_q
              rw [hRHS] at hb
              exact mul_le_mul_of_nonneg_left hb hfirst_nonneg
        rw [hLHS, ← Finset.mul_prod_erase s
          (fun j => (∑ x : α, (f j x) ^ (n : ℝ)) ^ (1 / (n : ℝ))) hj0]
        exact hHolder' 

noncomputable def avg {I : Type*} [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)]
    (f : (∀ i, X i) → ℝ) : ℝ :=
  (Fintype.card (∀ i, X i) : ℝ)⁻¹ * ∑ x : (∀ i, X i), f x

lemma avg_prod {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : A × B → ℝ) :
    ((Fintype.card (A × B) : ℝ)⁻¹ * ∑ p : A × B, f p) =
    (Fintype.card A : ℝ)⁻¹ * ∑ a : A,
      ((Fintype.card B : ℝ)⁻¹ * ∑ b : B, f (a, b)) := by
  classical
  rw [Fintype.card_prod, Fintype.sum_prod_type]
  have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hB : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  field_simp [hA, hB]
  apply Finset.sum_congr rfl
  intro b hb
  field_simp [hA, hB]
  push_cast
  ring

noncomputable def piSplitEquiv {I : Type*} [Fintype I] [DecidableEq I]
    (X : I → Type*) (i0 : I) :
    (X i0 × ((i : {i : I // i ≠ i0}) → X i.1)) ≃ ((i : I) → X i) where
  toFun := fun p =>
    fun i =>
      if h : i = i0 then
        (h ▸ p.1 : X i)
      else
        p.2 ⟨i, h⟩
  invFun := fun f => (f i0, fun i' => f i'.1)
  left_inv := by
    intro p
    apply Prod.ext
    · simp
    · funext i'
      simp [i'.2]
  right_inv := by
    intro f
    funext i
    by_cases h : i = i0
    · subst h
      simp
    · simp [h]

lemma avg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    (Fintype.card β : ℝ)⁻¹ * ∑ y : β, f y =
      (Fintype.card α : ℝ)⁻¹ * ∑ x : α, f (e x) := by
  rw [← Fintype.card_congr e, Equiv.sum_comp e f]

lemma avg_split {I : Type*} [Fintype I] [DecidableEq I]
    (X : I → Type*) [∀ i, Fintype (X i)] (i0 : I)
    [Nonempty (X i0)] [Nonempty ((i : {i : I // i ≠ i0}) → X i.1)]
    (f : (∀ i, X i) → ℝ) :
    ((Fintype.card (∀ i, X i) : ℝ)⁻¹ * ∑ x : (∀ i, X i), f x) =
      (Fintype.card (X i0) : ℝ)⁻¹ * ∑ x : X i0,
        (Fintype.card ((i : {i : I // i ≠ i0}) → X i.1) : ℝ)⁻¹ *
          ∑ z : ((i : {i : I // i ≠ i0}) → X i.1),
            f (piSplitEquiv X i0 (x, z)) := by
  classical
  let e : X i0 × ((i : {i : I // i ≠ i0}) → X i.1) ≃ ((i : I) → X i) :=
    piSplitEquiv X i0
  have h1 := avg_equiv e f
  rw [h1]
  exact avg_prod (fun p : X i0 × ((i : {i : I // i ≠ i0}) → X i.1) => f (e p))

lemma holder_finset_avg {α J : Type*} [Fintype α] [Nonempty α] [DecidableEq J]
    (s : Finset J) (hs : 1 ≤ s.card) (f : J → α → ℝ) (hf : ∀ j x, 0 ≤ f j x) :
    (Fintype.card α : ℝ)⁻¹ * ∑ x : α, ∏ j ∈ s, f j x ≤
      ∏ j ∈ s,
        ((Fintype.card α : ℝ)⁻¹ * ∑ x : α, f j x ^ ((s.card : ℕ) : ℝ)) ^
          (1 / ((s.card : ℕ) : ℝ)) := by
  classical
  let n : ℕ := s.card
  have hn : 1 ≤ n := by simpa [n] using hs
  let C : ℝ := (Fintype.card α : ℝ)
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast Fintype.card_pos
  have hsum := holder_finset n hn s (by simp [n]) f hf
  have hdiv : (C)⁻¹ * (∑ x : α, ∏ j ∈ s, f j x) ≤
      (C)⁻¹ * (∏ j ∈ s, (∑ x : α, f j x ^ (n : ℝ)) ^ (1 / (n : ℝ))) := by
    exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hC.le)
  have hA_nonneg (j : J) : 0 ≤ (∑ x : α, f j x ^ (n : ℝ)) := by
    exact Finset.sum_nonneg (by intro x hx; exact Real.rpow_nonneg (hf j x) (n : ℝ))
  have hRHS : (C)⁻¹ * (∏ j ∈ s, (∑ x : α, f j x ^ (n : ℝ)) ^ (1 / (n : ℝ))) =
      ∏ j ∈ s, ((C)⁻¹ * (∑ x : α, f j x ^ (n : ℝ))) ^ (1 / (n : ℝ)) := by
    symm
    calc
      (∏ j ∈ s, ((C)⁻¹ * (∑ x : α, f j x ^ (n : ℝ))) ^ (1 / (n : ℝ)))
          = ∏ j ∈ s, ((C)⁻¹) ^ (1 / (n : ℝ)) *
              (∑ x : α, f j x ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
              apply Finset.prod_congr rfl
              intro j hj
              exact Real.mul_rpow (inv_nonneg.mpr hC.le) (hA_nonneg j)
      _ = (∏ j ∈ s, ((C)⁻¹) ^ (1 / (n : ℝ))) *
            (∏ j ∈ s, (∑ x : α, f j x ^ (n : ℝ)) ^ (1 / (n : ℝ))) := by
              rw [Finset.prod_mul_distrib]
      _ = (C)⁻¹ * (∏ j ∈ s, (∑ x : α, f j x ^ (n : ℝ)) ^ (1 / (n : ℝ))) := by
              rw [show (∏ j ∈ s, ((C)⁻¹) ^ (1 / (n : ℝ))) = (C)⁻¹ by
                rw [Finset.prod_const]
                change (((C)⁻¹) ^ (1 / (n : ℝ))) ^ n = (C)⁻¹
                rw [← Real.rpow_natCast]
                rw [← Real.rpow_mul (inv_nonneg.mpr hC.le)]
                have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
                rw [show (1 / (n : ℝ)) * (n : ℝ) = 1 by field_simp [hnR]]
                rw [Real.rpow_one]]
  rw [← hRHS]
  exact hdiv

def DependsOnly {I : Type*} {X : I → Type*} (f : (∀ i, X i) → ℝ) (S : Finset I) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

lemma avg_congr {I : Type*} [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)]
    {f g : (∀ i, X i) → ℝ} (h : ∀ x, f x = g x) : avg f = avg g := by
  dsimp [avg]
  rw [Finset.sum_congr rfl (by intro x hx; exact h x)]

lemma dependsOnly_indep {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    {f : (∀ i, X i) → ℝ} {S : Finset I} (hf : DependsOnly f S) {i0 : I} (hi0 : i0 ∉ S)
    {z : (i : {i : I // i ≠ i0}) → X i.1} {x y : X i0} :
    f (piSplitEquiv X i0 (x, z)) = f (piSplitEquiv X i0 (y, z)) := by
  apply hf
  intro i hiS
  have hne : i ≠ i0 := by
    intro h
    apply hi0
    have : i0 ∈ S := by simpa [h] using hiS
    exact this
  simp [piSplitEquiv, hne]

lemma avg_split_z {I : Type*} [Fintype I] [DecidableEq I]
    (X : I → Type*) [∀ i, Fintype (X i)] (i0 : I)
    [Nonempty (X i0)] [Nonempty ((i : {i : I // i ≠ i0}) → X i.1)]
    (f : (∀ i, X i) → ℝ) :
    ((Fintype.card (∀ i, X i) : ℝ)⁻¹ * ∑ x : (∀ i, X i), f x) =
      ((Fintype.card ((i : {i : I // i ≠ i0}) → X i.1) : ℝ)⁻¹ *
        ∑ z : ((i : {i : I // i ≠ i0}) → X i.1),
          (Fintype.card (X i0) : ℝ)⁻¹ * ∑ x : X i0,
            f (piSplitEquiv X i0 (x, z))) := by
  classical
  rw [avg_split X i0 f]
  have hX : (Fintype.card (X i0) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hZ : (Fintype.card ((i : {i : I // i ≠ i0}) → X i.1) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro x hx
  field_simp [hX, hZ]

noncomputable def avg1 {α : Type*} [Fintype α] (g : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x : α, g x

lemma avg1_congr {α : Type*} [Fintype α] {g h : α → ℝ} (H : ∀ x, g x = h x) :
    avg1 g = avg1 h := by
  dsimp [avg1]
  rw [Finset.sum_congr rfl (by intro x hx; exact H x)]

lemma avg1_nonneg {α : Type*} [Fintype α] {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) :
    0 ≤ avg1 g := by
  dsimp [avg1]
  apply mul_nonneg
  · positivity
  · exact Finset.sum_nonneg (by intro x hx; exact hg x)

lemma avg1_pow_rpow {α : Type*} [Fintype α] [Nonempty α] {g : α → ℝ}
    (hg : ∀ x, 0 ≤ g x) (p : ℕ) (hp : 1 ≤ p) :
    ((avg1 g) ^ (1 / (p : ℝ))) ^ (p : ℝ) = avg1 g := by
  have hnonneg : 0 ≤ avg1 g := avg1_nonneg hg
  have hpR : (p : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : p ≠ 0)
  simpa [one_div] using Real.rpow_inv_rpow hnonneg hpR

lemma piSplitEquiv_apply_i0 {I : Type*} [Fintype I] [DecidableEq I]
    (X : I → Type*) (i0 : I) (x : X i0)
    (z : (i : {i : I // i ≠ i0}) → X i.1) :
    (piSplitEquiv X i0 (x, z)) i0 = x := by
  simp [piSplitEquiv]

lemma piSplitEquiv_apply_ne {I : Type*} [Fintype I] [DecidableEq I]
    (X : I → Type*) (i0 : I) {i : I} (h : i ≠ i0)
    (x : X i0) (z : (i' : {i' : I // i' ≠ i0}) → X i'.1) :
    (piSplitEquiv X i0 (x, z)) i = z ⟨i, h⟩ := by
  simp [piSplitEquiv, h]

lemma piSplitEquiv_apply_subtype {I : Type*} [Fintype I] [DecidableEq I]
    (X : I → Type*) (i0 : I) (i' : {i : I // i ≠ i0})
    (x : X i0) (z : (i : {i : I // i ≠ i0}) → X i.1) :
    (piSplitEquiv X i0 (x, z)) i'.1 = z i' := by
  simp [piSplitEquiv, i'.2]

lemma avg1_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    avg1 (fun _ : α => c) = c := by
  dsimp [avg1]
  rw [Finset.sum_const, Finset.card_univ]
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [hcard]

lemma avg_mono {I : Type*} [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)]
    {f g : (∀ i, X i) → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  dsimp [avg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum (by intro x hx; exact h x)

lemma avg1_mul_const {α : Type*} [Fintype α] (g : α → ℝ) (c : ℝ) :
    avg1 (fun x => g x * c) = avg1 g * c := by
  dsimp [avg1]
  rw [← Finset.sum_mul]
  ring

lemma avg1_mono {α : Type*} [Fintype α] {g h : α → ℝ} (H : ∀ x, g x ≤ h x) :
    avg1 g ≤ avg1 h := by
  dsimp [avg1]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum (by intro x hx; exact H x)

universe u v w

theorem finner_avg_aux (J : Type*) [Fintype J] [DecidableEq J] :
    ∀ (n : ℕ) (I : Type u) [Fintype I] [DecidableEq I], Fintype.card I = n →
      ∀ (X : I → Type v) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)],
      ∀ (p : ℕ) (hp : 1 ≤ p) (S : J → Finset I),
        (∀ i : I, (Finset.univ.filter (fun j => i ∈ S j)).card = p) →
        ∀ (f : J → ((i : I) → X i) → ℝ),
          (∀ j, DependsOnly (f j) (S j)) →
          (∀ j x, 0 ≤ f j x) →
          (Fintype.card (∀ i, X i) : ℝ)⁻¹ * ∑ x : (∀ i, X i), ∏ j : J, f j x ≤
            ∏ j : J,
              ((Fintype.card (∀ i, X i) : ℝ)⁻¹ *
                ∑ x : (∀ i, X i), (f j x) ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro I _ _ hcard X _ _ p hp S hcover f hsupp hnonneg
      by_cases hn0 : n = 0
      · have hcard0 : Fintype.card I = 0 := by
          rw [hcard, hn0]
        haveI : IsEmpty I := Fintype.card_eq_zero_iff.mp hcard0
        let P := (∀ i, X i)
        haveI : Subsingleton P := by
          refine ⟨fun x y => ?_⟩
          funext i
          exact isEmptyElim i
        haveI : Nonempty P := by infer_instance
        let x0 : P := Classical.arbitrary P
        have hPcard : Fintype.card P = 1 := by
          rw [Fintype.card_eq_one_iff]
          exact ⟨x0, fun y => Subsingleton.elim y x0⟩
        have hsum (g : P → ℝ) : ∑ x : P, g x = g x0 := by
          calc
            ∑ x : P, g x = ∑ x : P, g x0 := by
              apply Finset.sum_congr rfl
              intro x hx
              rw [Subsingleton.elim x x0]
            _ = g x0 := by
              rw [Finset.sum_const, Finset.card_univ, hPcard]
              simp
        have hpR : (p : ℝ) ≠ 0 := by
          exact_mod_cast (by omega : p ≠ 0)
        change (Fintype.card P : ℝ)⁻¹ * ∑ x : P, ∏ j : J, f j x ≤
          ∏ j : J,
            ((Fintype.card P : ℝ)⁻¹ * ∑ x : P, (f j x) ^ (p : ℝ)) ^
              (1 / (p : ℝ))
        rw [hPcard]
        simp only [Nat.cast_one, inv_one, one_mul]
        rw [hsum (fun x => ∏ j : J, f j x)]
        have hRHS : (∏ j : J,
            (∑ x : P, (f j x) ^ (p : ℝ)) ^ (1 / (p : ℝ))) =
            ∏ j : J, f j x0 := by
          apply Finset.prod_congr rfl
          intro j hj
          rw [hsum (fun x => (f j x) ^ (p : ℝ))]
          simpa [one_div] using Real.rpow_rpow_inv (hnonneg j x0) hpR
        rw [hRHS]
      · have hnpos : 0 < n := by omega
        have hpos : 0 < Fintype.card I := by omega
        haveI : Nonempty I := Fintype.card_pos_iff.mp hpos
        let i0 : I := Classical.arbitrary I
        let I' := {i : I // i ≠ i0}
        let X' : I' → Type v := fun i' => X i'.1
        let S' : J → Finset I' := fun j => Finset.univ.filter (fun i' : I' => i'.1 ∈ S j)
        have hcover' : ∀ i' : I', (Finset.univ.filter (fun j => i' ∈ S' j)).card = p := by
          intro i'
          have hset : (Finset.univ.filter (fun j => i' ∈ S' j)) =
              (Finset.univ.filter (fun j => i'.1 ∈ S j)) := by
            ext j
            simp [S']
          rw [hset]
          exact hcover i'.1
        let x0 : X i0 := Classical.arbitrary (X i0)
        let h : J → ((i' : I') → X' i') → ℝ := fun j z =>
          if hj : i0 ∈ S j then
            (avg1 (fun x : X i0 => (f j (piSplitEquiv X i0 (x, z))) ^ (p : ℝ))) ^
              (1 / (p : ℝ))
          else
            f j (piSplitEquiv X i0 (x0, z))
        have hnonneg' : ∀ j z, 0 ≤ h j z := by
          intro j z
          by_cases hj : i0 ∈ S j
          · simp only [h, dif_pos hj]
            exact Real.rpow_nonneg
              (avg1_nonneg (by intro x; exact Real.rpow_nonneg (hnonneg j _) (p : ℝ))) _
          · simp only [h, dif_neg hj]
            exact hnonneg j _
        have hsupp' : ∀ j, DependsOnly (h j) (S' j) := by
          intro j z z' hzz'
          by_cases hj : i0 ∈ S j
          · simp only [h, dif_pos hj]
            apply congrArg (fun t : ℝ => t ^ (1 / (p : ℝ)))
            apply avg1_congr
            intro x
            congr 1
            apply hsupp j
            intro i hiS
            by_cases hin : i = i0
            · subst hin
              rw [piSplitEquiv_apply_i0, piSplitEquiv_apply_i0]
            · have hi' : (⟨i, hin⟩ : I') ∈ S' j := by
                simp [S', hiS]
              have hz := hzz' ⟨i, hin⟩ hi'
              rw [piSplitEquiv_apply_ne X i0 hin, piSplitEquiv_apply_ne X i0 hin]
              exact hz
          · simp only [h, dif_neg hj]
            apply hsupp j
            intro i hiS
            have hin : i ≠ i0 := by
              intro h
              apply hj
              have : i0 ∈ S j := by simpa [h] using hiS
              exact this
            have hi' : (⟨i, hin⟩ : I') ∈ S' j := by
              simp [S', hiS]
            have hz := hzz' ⟨i, hin⟩ hi'
            rw [piSplitEquiv_apply_ne X i0 hin, piSplitEquiv_apply_ne X i0 hin]
            exact hz
        have hcard' : Fintype.card I' = n - 1 := by
          have h := Fintype.card_subtype_compl (fun i : I => i = i0)
          rw [Fintype.card_subtype_eq i0, hcard] at h
          exact h
        have hlt : Fintype.card I' < n := by
          rw [hcard']
          omega
        have hfinner' := ih (n - 1) (by omega) I' hcard' X' p hp S' hcover' h hsupp' hnonneg'
        have hB : ∀ j : J,
            (Fintype.card ((i' : I') → X' i') : ℝ)⁻¹ *
              ∑ z : ((i' : I') → X' i'), (h j z) ^ (p : ℝ) =
            (Fintype.card (∀ i, X i) : ℝ)⁻¹ *
              ∑ x : (∀ i, X i), (f j x) ^ (p : ℝ) := by
          intro j
          by_cases hj : i0 ∈ S j
          · have hsplit := avg_split_z X i0
              (fun x : (∀ i, X i) => (f j x) ^ (p : ℝ))
            have hh : ∀ z : ((i' : I') → X' i'),
                (h j z) ^ (p : ℝ) =
                  avg1 (fun x : X i0 =>
                    (f j (piSplitEquiv X i0 (x, z))) ^ (p : ℝ)) := by
              intro z
              simp only [h, dif_pos hj]
              exact avg1_pow_rpow
                (by intro x; exact Real.rpow_nonneg (hnonneg j _) (p : ℝ)) p hp
            rw [Finset.sum_congr rfl (by intro z hz; rw [hh z])]
            exact hsplit.symm
          · have hsplit := avg_split_z X i0
              (fun x : (∀ i, X i) => (f j x) ^ (p : ℝ))
            have hh : ∀ z : ((i' : I') → X' i'),
                (h j z) ^ (p : ℝ) =
                  avg1 (fun x : X i0 =>
                    (f j (piSplitEquiv X i0 (x, z))) ^ (p : ℝ)) := by
              intro z
              simp only [h, dif_neg hj]
              have hconst : ∀ x : X i0,
                  (f j (piSplitEquiv X i0 (x, z))) ^ (p : ℝ) =
                    (f j (piSplitEquiv X i0 (x0, z))) ^ (p : ℝ) := by
                intro x
                congr 1
                exact dependsOnly_indep (hsupp j) hj (z := z) (x := x) (y := x0)
              rw [avg1_congr hconst, avg1_const]
            rw [Finset.sum_congr rfl (by intro z hz; rw [hh z])]
            exact hsplit.symm
        have hA : (Fintype.card (∀ i, X i) : ℝ)⁻¹ *
            ∑ x : (∀ i, X i), ∏ j : J, f j x ≤
          (Fintype.card ((i' : I') → X' i') : ℝ)⁻¹ *
            ∑ z : ((i' : I') → X' i'), ∏ j : J, h j z := by
          let J0 : Finset J := Finset.univ.filter (fun j => i0 ∈ S j)
          have hJ0card : J0.card = p := hcover i0
          have hJ0pos : 1 ≤ J0.card := by rw [hJ0card]; exact hp
          have hpoint : ∀ z : ((i' : I') → X' i'),
              avg1 (fun x : X i0 => ∏ j : J, f j (piSplitEquiv X i0 (x, z))) ≤
                ∏ j : J, h j z := by
            intro z
            have hprod : ∀ x : X i0,
                (∏ j : J, f j (piSplitEquiv X i0 (x, z))) =
                  (∏ j ∈ J0, f j (piSplitEquiv X i0 (x, z))) *
                    (∏ j ∈ Finset.univ \ J0, h j z) := by
              intro x
              rw [← Finset.prod_sdiff (Finset.subset_univ J0)
                (f := fun j => f j (piSplitEquiv X i0 (x, z)))]
              rw [mul_comm]
              congr 1
              apply Finset.prod_congr rfl
              intro j hj
              have hjnotM : i0 ∉ S j := by
                have hj2 : j ∉ J0 := (Finset.mem_sdiff.mp hj).2
                simpa [J0] using hj2
              have hind := dependsOnly_indep (hsupp j) hjnotM
                (z := z) (x := x) (y := x0)
              simp [h, hjnotM]
              exact hind
            have hfun : (fun x : X i0 => ∏ j : J, f j (piSplitEquiv X i0 (x, z))) =
                fun x : X i0 =>
                  (∏ j ∈ J0, f j (piSplitEquiv X i0 (x, z))) *
                    (∏ j ∈ Finset.univ \ J0, h j z) := by
              funext x
              exact hprod x
            rw [hfun, avg1_mul_const]
            have hC_nonneg : 0 ≤ ∏ j ∈ Finset.univ \ J0, h j z :=
              Finset.prod_nonneg (by intro j hj; exact hnonneg' j z)
            have hHolder0 := holder_finset_avg J0 hJ0pos
              (fun j x => f j (piSplitEquiv X i0 (x, z)))
              (by intro j x; exact hnonneg j _)
            have hJ0RHS : (∏ j ∈ J0,
                (avg1 (fun x : X i0 =>
                  (f j (piSplitEquiv X i0 (x, z))) ^ ((J0.card : ℕ) : ℝ))) ^
                  (1 / ((J0.card : ℕ) : ℝ))) =
                ∏ j ∈ J0, h j z := by
              apply Finset.prod_congr rfl
              intro j hjJ0
              have hjM : i0 ∈ S j := by
                simpa [J0] using hjJ0
              have hh : h j z = (avg1 (fun x : X i0 =>
                  (f j (piSplitEquiv X i0 (x, z))) ^ (p : ℝ))) ^
                  (1 / (p : ℝ)) := by
                simp [h, hjM]
              rw [hh, hJ0card]
            have hA0 : avg1 (fun x : X i0 => ∏ j ∈ J0,
                f j (piSplitEquiv X i0 (x, z))) ≤ ∏ j ∈ J0, h j z := by
              rw [← hJ0RHS]
              exact hHolder0
            have hhsplit : (∏ j : J, h j z) =
                (∏ j ∈ J0, h j z) *
                  (∏ j ∈ Finset.univ \ J0, h j z) := by
              rw [← Finset.prod_sdiff (Finset.subset_univ J0) (f := fun j => h j z)]
              rw [mul_comm]
            rw [hhsplit]
            exact mul_le_mul_of_nonneg_right hA0 hC_nonneg
          simp only [I', X'] at hpoint
          rw [avg_split_z X i0 (fun x : (∀ i, X i) => ∏ j : J, f j x)]
          simp only [I', X']
          apply mul_le_mul_of_nonneg_left
          · apply Finset.sum_le_sum
            intro z hz
            simpa [avg1] using hpoint z
          · positivity
        calc
          (Fintype.card (∀ i, X i) : ℝ)⁻¹ *
                ∑ x : (∀ i, X i), ∏ j : J, f j x
              ≤ (Fintype.card ((i' : I') → X' i') : ℝ)⁻¹ *
                  ∑ z : ((i' : I') → X' i'), ∏ j : J, h j z := hA
          _ ≤ ∏ j : J,
                ((Fintype.card ((i' : I') → X' i') : ℝ)⁻¹ *
                  ∑ z : ((i' : I') → X' i'), (h j z) ^ (p : ℝ)) ^
                    (1 / (p : ℝ)) := hfinner'
          _ = ∏ j : J,
                ((Fintype.card (∀ i, X i) : ℝ)⁻¹ *
                  ∑ x : (∀ i, X i), (f j x) ^ (p : ℝ)) ^
                    (1 / (p : ℝ)) := by
                apply Finset.prod_congr rfl
                intro j hj
                rw [hB j]

lemma cycle_inequality_of_partition
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ConnStampedSubgraph G S) (J : ι → ConnStampedSubgraph G S)
    (X : ι → Set (Sym2 V)) (p : ℕ) (hp : 1 ≤ p)
    (hcard : Fintype.card ι = p + 1)
    (hJedge : ∀ i, (J i : StampedSubgraph G S).sub.edgeSet =
        (H : StampedSubgraph G S).sub.edgeSet \ X i)
    (hXsub : ∀ i, X i ⊆ (H : StampedSubgraph G S).sub.edgeSet)
    (hXdisj : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hXcover : Set.iUnion X = (H : StampedSubgraph G S).sub.edgeSet)
    (hpos : ∀ i, 1 ≤ edgeCount (J i : StampedSubgraph G S)) :
    p * (edgeCount (H : StampedSubgraph G S))^2 -
        ∑ i, (edgeCount (J i : StampedSubgraph G S))^2 ≥
      edgeCount (H : StampedSubgraph G S) := by
  classical
  let k : ℕ := edgeCount (H : StampedSubgraph G S)
  let ki : ι → ℕ := fun i => edgeCount (J i : StampedSubgraph G S)
  let x : ι → ℕ := fun i => (X i).ncard
  have hki : ∀ i, ki i = k - x i := by
    intro i
    dsimp [ki, k, x]
    rw [edgeCount, show (J i : StampedSubgraph G S).sub.edgeSet =
        (H : StampedSubgraph G S).sub.edgeSet \ X i from hJedge i]
    rw [Set.ncard_sdiff (hXsub i)]
    rfl
  have hxsum : (∑ i, x i) = k := by
    dsimp [x, k]
    rw [← ncard_iUnion_of_pairwise_disjoint X
      (by intro i; exact Set.toFinite _) hXdisj, hXcover]
    rfl
  have hxle : ∀ i, x i ≤ k := by
    intro i
    have hposi : 1 ≤ ki i := hpos i
    have hki' : ki i = k - x i := hki i
    omega
  have hcardZ : (Fintype.card ι : ℤ) = (p : ℤ) + 1 := by
    exact_mod_cast hcard
  have hsumXZ : (∑ i, (x i : ℤ)) = (k : ℤ) := by
    exact_mod_cast hxsum
  have hkiZ : ∀ i, (ki i : ℤ) = (k : ℤ) - (x i : ℤ) := by
    intro i
    rw [hki i, Nat.cast_sub (hxle i)]
  have hsum_sq : (∑ i, (ki i : ℤ)^2) =
      ∑ i, ((k : ℤ) - (x i : ℤ))^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hkiZ i]
  have h_expand : (∑ i, ((k : ℤ) - (x i : ℤ))^2) =
      ((p : ℤ) - 1) * (k : ℤ)^2 + ∑ i, (x i : ℤ)^2 := by
    calc
      (∑ i, ((k : ℤ) - (x i : ℤ))^2)
          = ∑ i, ((k : ℤ)^2 - 2 * (k : ℤ) * (x i : ℤ) + (x i : ℤ)^2) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = (∑ i, ((k : ℤ)^2 - 2 * (k : ℤ) * (x i : ℤ))) +
            ∑ i, (x i : ℤ)^2 := by
              rw [Finset.sum_add_distrib]
      _ = ((∑ i, (k : ℤ)^2) - ∑ i, (2 * (k : ℤ) * (x i : ℤ))) +
            ∑ i, (x i : ℤ)^2 := by
              rw [Finset.sum_sub_distrib]
      _ = ((Fintype.card ι : ℤ) * (k : ℤ)^2 -
            2 * (k : ℤ) * (∑ i, (x i : ℤ))) + ∑ i, (x i : ℤ)^2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              rw [← Finset.mul_sum (s := Finset.univ) (f := fun i => (x i : ℤ))
                (a := 2 * (k : ℤ))]
      _ = ((p : ℤ) - 1) * (k : ℤ)^2 + ∑ i, (x i : ℤ)^2 := by
              rw [hcardZ, hsumXZ]
              ring
  have h_eq_Z : (p : ℤ) * (k : ℤ)^2 - (∑ i, (ki i : ℤ)^2) =
      ∑ i, (x i : ℤ) * ((k : ℤ) - (x i : ℤ)) := by
    rw [hsum_sq, h_expand]
    have hsu : (∑ i, (x i : ℤ) * ((k : ℤ) - (x i : ℤ))) =
        (k : ℤ) * (∑ i, (x i : ℤ)) - ∑ i, (x i : ℤ)^2 := by
      calc
        (∑ i, (x i : ℤ) * ((k : ℤ) - (x i : ℤ)))
            = ∑ i, ((k : ℤ) * (x i : ℤ) - (x i : ℤ)^2) := by
                apply Finset.sum_congr rfl
                intro i hi
                ring
        _ = (∑ i, (k : ℤ) * (x i : ℤ)) - ∑ i, (x i : ℤ)^2 := by
                rw [Finset.sum_sub_distrib]
        _ = (k : ℤ) * (∑ i, (x i : ℤ)) - ∑ i, (x i : ℤ)^2 := by
                rw [Finset.mul_sum]
    rw [hsu, hsumXZ]
    ring
  have hterm : ∀ i, (x i : ℤ) ≤ (x i : ℤ) * ((k : ℤ) - (x i : ℤ)) := by
    intro i
    have hki_ge1 : (1 : ℤ) ≤ (ki i : ℤ) := by exact_mod_cast hpos i
    have hki_eq : (ki i : ℤ) = (k : ℤ) - (x i : ℤ) := hkiZ i
    have hx_nonneg : (0 : ℤ) ≤ (x i : ℤ) := by positivity
    nlinarith
  have h_ineq_Z : (k : ℤ) ≤
      (p : ℤ) * (k : ℤ)^2 - (∑ i, (ki i : ℤ)^2) := by
    rw [h_eq_Z]
    have hsum_le : (∑ i, (x i : ℤ)) ≤
        ∑ i, (x i : ℤ) * ((k : ℤ) - (x i : ℤ)) :=
      Finset.sum_le_sum (by intro i hi; exact hterm i)
    calc
      (k : ℤ) = (∑ i, (x i : ℤ)) := hsumXZ.symm
      _ ≤ ∑ i, (x i : ℤ) * ((k : ℤ) - (x i : ℤ)) := hsum_le
  have h_add_Z : (k : ℤ) + (∑ i, (ki i : ℤ)^2) ≤ (p : ℤ) * (k : ℤ)^2 := by
    linarith
  have h_add : k + (∑ i, (ki i)^2) ≤ p * k^2 := by
    exact_mod_cast h_add_Z
  have hsub : (∑ i, (ki i)^2) ≤ p * k^2 := by
    omega
  change k ≤ p * k^2 - ∑ i, (ki i)^2
  rw [Nat.le_sub_iff_add_le hsub]
  exact h_add

lemma sum_edgeCount_eq_of_partition
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ConnStampedSubgraph G S) (J : ι → ConnStampedSubgraph G S)
    (X : ι → Set (Sym2 V)) (p : ℕ)
    (hcard : Fintype.card ι = p + 1)
    (hJedge : ∀ i, (J i : StampedSubgraph G S).sub.edgeSet =
        (H : StampedSubgraph G S).sub.edgeSet \ X i)
    (hXsub : ∀ i, X i ⊆ (H : StampedSubgraph G S).sub.edgeSet)
    (hXdisj : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hXcover : Set.iUnion X = (H : StampedSubgraph G S).sub.edgeSet)
    (hpos : ∀ i, 1 ≤ edgeCount (J i : StampedSubgraph G S)) :
    (∑ i, (edgeCount (J i : StampedSubgraph G S) : ℝ)) =
      (p : ℝ) * (edgeCount (H : StampedSubgraph G S) : ℝ) := by
  classical
  let k : ℕ := edgeCount (H : StampedSubgraph G S)
  let x : ι → ℕ := fun i => (X i).ncard
  have hki : ∀ i, edgeCount (J i : StampedSubgraph G S) = k - x i := by
    intro i
    dsimp [k, x]
    rw [edgeCount, show (J i : StampedSubgraph G S).sub.edgeSet =
        (H : StampedSubgraph G S).sub.edgeSet \ X i from hJedge i]
    rw [Set.ncard_sdiff (hXsub i)]
    rfl
  have hxsum : (∑ i, x i) = k := by
    dsimp [x, k]
    rw [← ncard_iUnion_of_pairwise_disjoint X
      (by intro i; exact Set.toFinite _) hXdisj, hXcover]
    rfl
  have hxle : ∀ i, x i ≤ k := by
    intro i
    have hposi : 1 ≤ edgeCount (J i : StampedSubgraph G S) := hpos i
    have hki' : edgeCount (J i : StampedSubgraph G S) = k - x i := hki i
    omega
  have hkiR : ∀ i, (edgeCount (J i : StampedSubgraph G S) : ℝ) =
      (k : ℝ) - (x i : ℝ) := by
    intro i
    rw [hki i, Nat.cast_sub (hxle i)]
  calc
    (∑ i, (edgeCount (J i : StampedSubgraph G S) : ℝ))
        = ∑ i, ((k : ℝ) - (x i : ℝ)) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hkiR i
    _ = (∑ i, (k : ℝ)) - ∑ i, (x i : ℝ) := by
            rw [Finset.sum_sub_distrib]
    _ = (Fintype.card ι : ℝ) * (k : ℝ) - (k : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hxsumR : (∑ i, (x i : ℝ)) = (k : ℝ) := by exact_mod_cast hxsum
            rw [hxsumR]
    _ = (p : ℝ) * (k : ℝ) := by
            have hcardR : (Fintype.card ι : ℝ) = (p : ℝ) + 1 := by exact_mod_cast hcard
            rw [hcardR]
            ring

lemma exactCover_weighted_pow_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ConnStampedSubgraph G S) (J : ι → ConnStampedSubgraph G S)
    (X : ι → Set (Sym2 V)) (p : ℕ) (hp : 1 ≤ p)
    (hcard : Fintype.card ι = p + 1)
    (hJ : IsExactCover H p J)
    (hJedge : ∀ i, (J i : StampedSubgraph G S).sub.edgeSet =
        (H : StampedSubgraph G S).sub.edgeSet \ X i)
    (hXsub : ∀ i, X i ⊆ (H : StampedSubgraph G S).sub.edgeSet)
    (hXdisj : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hXcover : Set.iUnion X = (H : StampedSubgraph G S).sub.edgeSet)
    (lam0 : ℝ) (hlam0 : 0 ≤ lam0)
    (W : ConnStampedSubgraph G S → ℝ) (hW : ∀ H, 0 ≤ W H)
    (hQ : SatisfiesExactCover (penalizedWeight lam0 W)) :
    (W H) ^ p ≤
      ∏ i, Real.exp (-(lam0 * (edgeCount (J i : StampedSubgraph G S) : ℝ) / (p : ℝ))) *
        W (J i) := by
  classical
  let k : ℕ := edgeCount (H : StampedSubgraph G S)
  let ki : ι → ℕ := fun i => edgeCount (J i : StampedSubgraph G S)
  have hposJ : ∀ i, 1 ≤ ki i := by
    intro i
    exact hJ.2.1 i
  have hposI : 0 < Fintype.card ι := by omega
  obtain ⟨i0⟩ := Fintype.card_pos_iff.mp hposI
  have hle0 : ki i0 ≤ k := by
    dsimp [ki, k]
    exact edgeCount_le_of_le (hJ.1 i0)
  have hkpos : 1 ≤ k := by
    have h1 := hposJ i0
    omega
  have hcycle_nat := cycle_inequality_of_partition H J X p hp hcard hJedge hXsub hXdisj hXcover hposJ
  have hcycle_nat' : p * k^2 - (∑ i, (ki i)^2) ≥ k := by
    simpa [k, ki] using hcycle_nat
  have hsub : (∑ i, (ki i)^2) ≤ p * k^2 := by
    by_contra hnot
    have hlt : p * k^2 < ∑ i, (ki i)^2 := Nat.lt_of_not_le hnot
    have hzero : p * k^2 - ∑ i, (ki i)^2 = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
    omega
  have h_add_nat : k + (∑ i, (ki i)^2) ≤ p * k^2 :=
    (Nat.le_sub_iff_add_le hsub).mp hcycle_nat' 
  have hcycle_real : (p : ℝ) * (k : ℝ)^2 - (∑ i, (ki i : ℝ)^2) ≥ (k : ℝ) := by
    have h_add_real : (k : ℝ) + (∑ i, (ki i : ℝ)^2) ≤ (p : ℝ) * (k : ℝ)^2 := by
      exact_mod_cast h_add_nat
    linarith
  have hsum_real : (∑ i, (ki i : ℝ)) = (p : ℝ) * (k : ℝ) := by
    simpa [ki, k] using
      sum_edgeCount_eq_of_partition H J X p hcard hJedge hXsub hXdisj hXcover hposJ
  have hQbound := satisfiesExactCover_apply (penalizedWeight lam0 W) hQ H p J hp hJ
  have hLHSp : (penalizedWeight lam0 W H) ^ p =
      Real.exp (lam0 * ((p : ℝ) * (k : ℝ)^2)) * (W H) ^ p := by
    dsimp [penalizedWeight]
    change (Real.exp (lam0 * (k : ℝ)^2) * W H) ^ p = _
    rw [mul_pow]
    rw [← Real.exp_natCast_mul p (lam0 * (k : ℝ)^2)]
    congr 1
    ring_nf
  have hRHSp : (∏ i, penalizedWeight lam0 W (J i)) =
      Real.exp (lam0 * (∑ i, (ki i : ℝ)^2)) * (∏ i, W (J i)) := by
    dsimp [penalizedWeight]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Real.exp_sum]
    congr 1
    simp only [ki]
    rw [← Finset.mul_sum]
  have h1 : Real.exp (lam0 * ((p : ℝ) * (k : ℝ)^2)) * (W H)^p ≤
      Real.exp (lam0 * (∑ i, (ki i : ℝ)^2)) * (∏ i, W (J i)) := by
    rw [← hLHSp, ← hRHSp]
    exact hQbound
  have hCA : Real.exp (-(lam0 * ((p : ℝ) * (k : ℝ)^2))) *
      Real.exp (lam0 * ((p : ℝ) * (k : ℝ)^2)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    simp
  have hCB : Real.exp (-(lam0 * ((p : ℝ) * (k : ℝ)^2))) *
      Real.exp (lam0 * (∑ i, (ki i : ℝ)^2)) =
      Real.exp (lam0 * ((∑ i, (ki i : ℝ)^2) - (p : ℝ) * (k : ℝ)^2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : (W H)^p ≤
      Real.exp (lam0 * ((∑ i, (ki i : ℝ)^2) - (p : ℝ) * (k : ℝ)^2)) *
        (∏ i, W (J i)) := by
    have hCpos : 0 < Real.exp (-(lam0 * ((p : ℝ) * (k : ℝ)^2))) := Real.exp_pos _
    have h := mul_le_mul_of_nonneg_left h1 hCpos.le
    calc
      (W H)^p = Real.exp (-(lam0 * ((p : ℝ) * (k : ℝ)^2))) *
          (Real.exp (lam0 * ((p : ℝ) * (k : ℝ)^2)) * (W H)^p) := by
            rw [← mul_assoc, hCA, one_mul]
      _ ≤ Real.exp (-(lam0 * ((p : ℝ) * (k : ℝ)^2))) *
          (Real.exp (lam0 * (∑ i, (ki i : ℝ)^2)) * (∏ i, W (J i))) := h
      _ = Real.exp (lam0 * ((∑ i, (ki i : ℝ)^2) - (p : ℝ) * (k : ℝ)^2)) *
          (∏ i, W (J i)) := by
            rw [← mul_assoc, hCB]
  have hexp_le : lam0 * ((∑ i, (ki i : ℝ)^2) - (p : ℝ) * (k : ℝ)^2) ≤
      -(lam0 / (p : ℝ)) * (∑ i, (ki i : ℝ)) := by
    have h1' : (∑ i, (ki i : ℝ)^2) - (p : ℝ) * (k : ℝ)^2 ≤ -(k : ℝ) := by
      linarith
    have h2' : lam0 * ((∑ i, (ki i : ℝ)^2) - (p : ℝ) * (k : ℝ)^2) ≤
        lam0 * (-(k : ℝ)) := by
      exact mul_le_mul_of_nonneg_left h1' hlam0
    have hk_eq : (k : ℝ) = (1 / (p : ℝ)) * (∑ i, (ki i : ℝ)) := by
      rw [hsum_real]
      field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast (by omega : p ≠ 0)]
    calc
      lam0 * ((∑ i, (ki i : ℝ)^2) - (p : ℝ) * (k : ℝ)^2) ≤ lam0 * (-(k : ℝ)) := h2'
      _ = -(lam0 / (p : ℝ)) * (∑ i, (ki i : ℝ)) := by
            rw [hk_eq]
            ring
  have h3 : Real.exp (lam0 * ((∑ i, (ki i : ℝ)^2) - (p : ℝ) * (k : ℝ)^2)) *
        (∏ i, W (J i)) ≤
      Real.exp (-(lam0 / (p : ℝ)) * (∑ i, (ki i : ℝ))) * (∏ i, W (J i)) := by
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le)
      (Finset.prod_nonneg (by intro i hi; exact hW (J i)))
  have h4 : Real.exp (-(lam0 / (p : ℝ)) * (∑ i, (ki i : ℝ))) * (∏ i, W (J i)) =
      ∏ i, Real.exp (-(lam0 * (ki i : ℝ) / (p : ℝ))) * W (J i) := by
    rw [Finset.prod_mul_distrib]
    apply congrArg (fun t : ℝ => t * (∏ i, W (J i)))
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum (s := Finset.univ)
      (f := fun i => (ki i : ℝ)) (a := -(lam0 / (p : ℝ)))]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  calc
    (W H)^p ≤ Real.exp (lam0 * ((∑ i, (ki i : ℝ)^2) - (p : ℝ) * (k : ℝ)^2)) *
        (∏ i, W (J i)) := h2
    _ ≤ Real.exp (-(lam0 / (p : ℝ)) * (∑ i, (ki i : ℝ))) * (∏ i, W (J i)) := h3
    _ = ∏ i, Real.exp (-(lam0 * (ki i : ℝ) / (p : ℝ))) * W (J i) := h4

lemma one_sub_cuberoot_lt_one (g : ℕ) (hg : 5 ≤ g) :
    1 - (1 - 1 / (g : ℝ)) ^ (1 / 3 : ℝ) < 1 / (3 * (g : ℝ) - 3) := by
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hg5R : (5 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hden : (0 : ℝ) < 3 * (g : ℝ) - 3 := by nlinarith [hg5R]
  let A : ℝ := 1 - 1 / (g : ℝ)
  let B : ℝ := 1 - 1 / (3 * (g : ℝ) - 3)
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : 1 ≤ g)
    have hdiv : 1 / (g : ℝ) ≤ 1 := by
      rw [div_le_one hgR]
      exact hg1
    linarith
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    have hden1 : (1 : ℝ) ≤ 3 * (g : ℝ) - 3 := by nlinarith [hg5R]
    have hdiv : 1 / (3 * (g : ℝ) - 3) ≤ 1 := by
      rw [div_le_one hden]
      exact hden1
    linarith
  have hB_eq : B = (3 * (g : ℝ) - 4) / (3 * (g : ℝ) - 3) := by
    dsimp [B]
    have hg1 : (g : ℝ) - 1 ≠ 0 := by nlinarith [hg5R]
    field_simp [hg1]
    ring
  have hA_eq : A = ((g : ℝ) - 1) / (g : ℝ) := by
    dsimp [A]
    field_simp [hgR.ne']
  have hB3 : B ^ (3 : ℕ) < A := by
    rw [hB_eq, hA_eq, div_pow, div_lt_div_iff₀ (by positivity) hgR]
    have hdiff : ((g : ℝ) - 1) * (3 * (g : ℝ) - 3) ^ 3 -
        (g : ℝ) * (3 * (g : ℝ) - 4) ^ 3 =
        18 * (g : ℝ) ^ 2 - 44 * (g : ℝ) + 27 := by ring
    have hq : 0 < 18 * (g : ℝ) ^ 2 - 44 * (g : ℝ) + 27 := by nlinarith [hg5R]
    nlinarith [hdiff, hq]
  have hB3R : B ^ (3 : ℝ) < A := by
    simpa [Real.rpow_natCast] using hB3
  have hAcube : (A ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = A := by
    rw [← Real.rpow_mul hA_nonneg]
    norm_num
  have hB_lt : B < A ^ (1 / 3 : ℝ) := by
    have hiff := Real.rpow_lt_rpow_iff (x := B) (y := A ^ (1 / 3 : ℝ))
      (z := (3 : ℝ)) hB_nonneg (Real.rpow_nonneg hA_nonneg _) (by norm_num)
    have hLHS : B ^ (3 : ℝ) < (A ^ (1 / 3 : ℝ)) ^ (3 : ℝ) := by
      rw [hAcube]
      exact hB3R
    exact hiff.mp hLHS
  have hB_eq2 : 1 - B = 1 / (3 * (g : ℝ) - 3) := by
    dsimp [B]
    field_simp [hden.ne']
    ring
  have hfinal : 1 - A ^ (1 / 3 : ℝ) < 1 / (3 * (g : ℝ) - 3) := by
    linarith
  simpa [A] using hfinal


lemma one_sub_cuberoot_lt_two (g : ℕ) (hg : 5 ≤ g) :
    1 - (1 - 2 / (g : ℝ)) ^ (1 / 3 : ℝ) < 2 / (3 * (g : ℝ) - 3) := by
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hg5R : (5 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hden : (0 : ℝ) < 3 * (g : ℝ) - 3 := by nlinarith [hg5R]
  let A : ℝ := 1 - 2 / (g : ℝ)
  let B : ℝ := 1 - 2 / (3 * (g : ℝ) - 3)
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    have hg2 : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : 2 ≤ g)
    have hdiv : 2 / (g : ℝ) ≤ 1 := by
      rw [div_le_one hgR]
      exact hg2
    linarith
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    have hden2 : (2 : ℝ) ≤ 3 * (g : ℝ) - 3 := by nlinarith [hg5R]
    have hdiv : 2 / (3 * (g : ℝ) - 3) ≤ 1 := by
      rw [div_le_one hden]
      exact hden2
    linarith
  have hB_eq : B = (3 * (g : ℝ) - 5) / (3 * (g : ℝ) - 3) := by
    dsimp [B]
    have hg1 : (g : ℝ) - 1 ≠ 0 := by nlinarith [hg5R]
    field_simp [hg1]
    ring
  have hA_eq : A = ((g : ℝ) - 2) / (g : ℝ) := by
    dsimp [A]
    have hg2 : (g : ℝ) - 2 ≠ 0 := by nlinarith [hg5R]
    field_simp [hg2]
  have hB3 : B ^ (3 : ℕ) < A := by
    rw [hB_eq, hA_eq, div_pow, div_lt_div_iff₀ (by positivity) hgR]
    have hdiff : ((g : ℝ) - 2) * (3 * (g : ℝ) - 3) ^ 3 -
        (g : ℝ) * (3 * (g : ℝ) - 5) ^ 3 =
        18 * (g : ℝ) ^ 2 - 64 * (g : ℝ) + 54 := by ring
    have hq : 0 < 18 * (g : ℝ) ^ 2 - 64 * (g : ℝ) + 54 := by nlinarith [hg5R]
    nlinarith [hdiff, hq]
  have hB3R : B ^ (3 : ℝ) < A := by
    simpa [Real.rpow_natCast] using hB3
  have hAcube : (A ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = A := by
    rw [← Real.rpow_mul hA_nonneg]
    norm_num
  have hB_lt : B < A ^ (1 / 3 : ℝ) := by
    have hiff := Real.rpow_lt_rpow_iff (x := B) (y := A ^ (1 / 3 : ℝ))
      (z := (3 : ℝ)) hB_nonneg (Real.rpow_nonneg hA_nonneg _) (by norm_num)
    have hLHS : B ^ (3 : ℝ) < (A ^ (1 / 3 : ℝ)) ^ (3 : ℝ) := by
      rw [hAcube]
      exact hB3R
    exact hiff.mp hLHS
  have hB_eq2 : 1 - B = 2 / (3 * (g : ℝ) - 3) := by
    dsimp [B]
    field_simp [hden.ne']
    ring
  have hfinal : 1 - A ^ (1 / 3 : ℝ) < 2 / (3 * (g : ℝ) - 3) := by
    linarith
  simpa [A] using hfinal

lemma rpow_div_of_scale
    (φ : ℕ → ℝ) {K R j k : ℕ}
    (hK : 1 ≤ K) (hjK : K ≤ j) (hjk : j ≤ k) (_hkR : k ≤ R)
    (hφj : 0 < φ j) (hφk : 0 < φ k)
    (hscale : φ k / (k : ℝ) ^ (1 / 3 : ℝ) ≤ φ j / (j : ℝ) ^ (1 / 3 : ℝ)) :
    (j : ℝ) ^ (1 / 3 : ℝ) / (k : ℝ) ^ (1 / 3 : ℝ) ≤ φ j / φ k := by
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hjrp : (0 : ℝ) < (j : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hjpos _
  have hkrp : (0 : ℝ) < (k : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hkpos _
  have h' : φ k * (j : ℝ) ^ (1 / 3 : ℝ) ≤ φ j * (k : ℝ) ^ (1 / 3 : ℝ) := by
    rw [div_le_div_iff₀ hkrp hjrp] at hscale
    exact hscale
  rw [div_le_div_iff₀ hkrp hφk]
  simpa [mul_comm] using h'

lemma propagation_exponent_loss
    (φ : ℕ → ℝ) (K R g h d f : ℕ)
    (hK : 1 ≤ K)
    (hg5 : 5 ≤ g)
    (hgR : g ≤ R)
    (hhK : K ≤ h)
    (hhg : h ≤ g)
    (hg5K : 5 * K ≤ g)
    (hgh : g ≤ 5 * h)
    (hφpos : ∀ j, K ≤ j → j ≤ R → 0 < φ j)
    (hscale : ∀ j k, K ≤ j → j ≤ k → k ≤ R →
      φ k / (k : ℝ) ^ (1 / 3 : ℝ) ≤ φ j / (j : ℝ) ^ (1 / 3 : ℝ))
    (hdf : d + f ≤ g + 2 * h - 3)
    (hfd : f ≤ d)
    (hd : 0 < d) :
    ((d - f : ℕ) : ℝ) * (1 - φ (g - 1) / φ g) +
        (f : ℝ) * (1 - φ (g - 2) / φ g) <
      φ h / φ g := by
  have hKg : K ≤ g := by omega
  have hKg1 : K ≤ g - 1 := by omega
  have hKg2 : K ≤ g - 2 := by omega
  have hφg : 0 < φ g := hφpos g hKg hgR
  have hφg1 : 0 < φ (g - 1) := hφpos (g - 1) hKg1 (by omega)
  have hφg2 : 0 < φ (g - 2) := hφpos (g - 2) hKg2 (by omega)
  have hφh : 0 < φ h := hφpos h hhK (by omega)
  have hgRpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hhRpos : (0 : ℝ) < (h : ℝ) := by
    have : 0 < h := by omega
    exact_mod_cast this
  -- Ratio for g-1 and g-2
  have hratio1 : (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (1 / 3 : ℝ) ≤
      φ (g - 1) / φ g := by
    have hsc := hscale (g - 1) g hKg1 (by omega) hgR
    have h1 := rpow_div_of_scale φ hK hKg1 (by omega) hgR hφg1 hφg hsc
    rw [Real.div_rpow (by positivity) (by positivity)]
    exact h1
  have hratio2 : (((g - 2 : ℕ) : ℝ) / (g : ℝ)) ^ (1 / 3 : ℝ) ≤
      φ (g - 2) / φ g := by
    have hsc := hscale (g - 2) g hKg2 (by omega) hgR
    have h1 := rpow_div_of_scale φ hK hKg2 (by omega) hgR hφg2 hφg hsc
    rw [Real.div_rpow (by positivity) (by positivity)]
    exact h1
  have hg1_eq : (((g - 1 : ℕ) : ℝ) / (g : ℝ)) = 1 - 1 / (g : ℝ) := by
    have hcast : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ g)]
      norm_num
    rw [hcast]
    field_simp [hgRpos.ne']
  have hg2_eq : (((g - 2 : ℕ) : ℝ) / (g : ℝ)) = 1 - 2 / (g : ℝ) := by
    have hcast : ((g - 2 : ℕ) : ℝ) = (g : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ g)]
      norm_num
    rw [hcast]
    field_simp [hgRpos.ne']
  have hbound1 : 1 - φ (g - 1) / φ g < 1 / (3 * (g : ℝ) - 3) := by
    have h1 : 1 - φ (g - 1) / φ g ≤ 1 - (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (1 / 3 : ℝ) := by
      linarith
    have h2 := one_sub_cuberoot_lt_one g hg5
    rw [← hg1_eq] at h2
    linarith
  have hbound2 : 1 - φ (g - 2) / φ g < 2 / (3 * (g : ℝ) - 3) := by
    have h1 : 1 - φ (g - 2) / φ g ≤ 1 - (((g - 2 : ℕ) : ℝ) / (g : ℝ)) ^ (1 / 3 : ℝ) := by
      linarith
    have h2 := one_sub_cuberoot_lt_two g hg5
    rw [← hg2_eq] at h2
    linarith
  let x : ℝ := (h : ℝ) / (g : ℝ)
  let c1 : ℝ := ((d - f : ℕ) : ℝ)
  let c2 : ℝ := (f : ℝ)
  have hgR5 : (5 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg5
  have hh_le_g : (h : ℝ) ≤ (g : ℝ) := by exact_mod_cast hhg
  have hden : (0 : ℝ) < 3 * (g : ℝ) - 3 := by nlinarith [hgR5]
  have hg1ne : (g : ℝ) - 1 ≠ 0 := by nlinarith [hgR5]
  have hg1pos : (0 : ℝ) < (g : ℝ) - 1 := by nlinarith [hgR5]
  have hc1_nonneg : 0 ≤ c1 := by dsimp [c1]; positivity
  have hc2_nonneg : 0 ≤ c2 := by dsimp [c2]; positivity
  have hcsum : c1 + c2 = (d : ℝ) := by
    dsimp [c1, c2]
    rw [← Nat.cast_add, Nat.sub_add_cancel hfd]
  have hcsum_pos : 0 < c1 + c2 := by
    rw [hcsum]
    exact_mod_cast hd
  have hweighted : c1 * (1 - φ (g - 1) / φ g) + c2 * (1 - φ (g - 2) / φ g) <
      c1 * (1 / (3 * (g : ℝ) - 3)) + c2 * (2 / (3 * (g : ℝ) - 3)) := by
    by_cases hc1zero : c1 = 0
    · have hc2pos : 0 < c2 := by
        have h := hcsum_pos
        rw [hc1zero, zero_add] at h
        exact h
      have h2 := mul_lt_mul_of_pos_left hbound2 hc2pos
      rw [hc1zero, zero_mul, zero_mul, zero_add, zero_add]
      exact h2
    · have hc1pos : 0 < c1 := lt_of_le_of_ne hc1_nonneg (Ne.symm hc1zero)
      have h1 := mul_lt_mul_of_pos_left hbound1 hc1pos
      have h2 := mul_le_mul_of_nonneg_left (le_of_lt hbound2) hc2_nonneg
      linarith
  have hweighted_eq : c1 * (1 / (3 * (g : ℝ) - 3)) +
      c2 * (2 / (3 * (g : ℝ) - 3)) = ((d + f : ℕ) : ℝ) / (3 * (g : ℝ) - 3) := by
    have hc12 : c1 + 2 * c2 = (d : ℝ) + (f : ℝ) := by
      calc
        c1 + 2 * c2 = (c1 + c2) + c2 := by ring
        _ = (d : ℝ) + (f : ℝ) := by rw [hcsum]
    have hdfcast : ((d + f : ℕ) : ℝ) = (d : ℝ) + (f : ℝ) := by push_cast; ring
    rw [hdfcast]
    rw [show (3 : ℝ) * (g : ℝ) - 3 = 3 * ((g : ℝ) - 1) by ring]
    field_simp [hgRpos.ne', hg1ne]
    linarith [hc12]
  have hweighted_df : c1 * (1 - φ (g - 1) / φ g) +
      c2 * (1 - φ (g - 2) / φ g) < ((d + f : ℕ) : ℝ) / (3 * (g : ℝ) - 3) := by
    linarith [hweighted, hweighted_eq]
  have hdf_add : d + f + 3 ≤ g + 2 * h := by omega
  have hdfR : (d : ℝ) + (f : ℝ) ≤ (g : ℝ) + 2 * (h : ℝ) - 3 := by
    have hle := hdf_add
    have hR : ((d : ℝ) + (f : ℝ) + 3) ≤ (g : ℝ) + 2 * (h : ℝ) := by exact_mod_cast hle
    linarith
  have hdfcast : ((d + f : ℕ) : ℝ) = (d : ℝ) + (f : ℝ) := by push_cast; ring
  have hlinear : ((d + f : ℕ) : ℝ) / (3 * (g : ℝ) - 3) ≤ (1 + 2 * x) / 3 := by
    have hbase : ((g : ℝ) + 2 * (h : ℝ) - 3) / (3 * (g : ℝ) - 3) ≤ (1 + 2 * x) / 3 := by
      dsimp [x]
      rw [show (3 : ℝ) * (g : ℝ) - 3 = 3 * ((g : ℝ) - 1) by ring]
      field_simp [hgRpos.ne', hg1ne]
      nlinarith [hh_le_g]
    have hnum : ((d : ℝ) + (f : ℝ)) ≤ (g : ℝ) + 2 * (h : ℝ) - 3 := hdfR
    have h1 : ((d : ℝ) + (f : ℝ)) / (3 * (g : ℝ) - 3) ≤
        ((g : ℝ) + 2 * (h : ℝ) - 3) / (3 * (g : ℝ) - 3) := by
      exact div_le_div_of_nonneg_right hnum (by linarith)
    rw [hdfcast]
    linarith
  have hx_nonneg : 0 ≤ x := by
    dsimp [x]
    positivity
  have hx_le : x ≤ 1 := by
    dsimp [x]
    rw [div_le_one hgRpos]
    exact hh_le_g
  have hx_ge : (1 : ℝ) / 5 ≤ x := by
    dsimp [x]
    have hghR : (g : ℝ) ≤ 5 * (h : ℝ) := by exact_mod_cast hgh
    rw [le_div_iff₀ hgRpos]
    linarith
  have hpoly : 8 * x ^ 3 + 12 * x ^ 2 - 21 * x + 1 ≤ 0 := by
    have hfact : 8 * x ^ 3 + 12 * x ^ 2 - 21 * x + 1 =
        (x - 1) * (8 * x ^ 2 + 20 * x - 1) := by ring
    rw [hfact]
    have hx1 : x - 1 ≤ 0 := by linarith
    have hquad : 0 ≤ 8 * x ^ 2 + 20 * x - 1 := by nlinarith [hx_ge]
    exact mul_nonpos_of_nonpos_of_nonneg hx1 hquad
  have hcube_le : (1 + 2 * x) ^ 3 ≤ 27 * x := by
    nlinarith [hpoly]
  have hb_cube : (3 * x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 27 * x := by
    rw [mul_pow]
    have hxpow : (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul hx_nonneg]
      norm_num
    rw [hxpow]
    norm_num
  have hcube_le_b : (1 + 2 * x) ^ 3 ≤ (3 * x ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [hb_cube]
    exact hcube_le
  have hle_3 : 1 + 2 * x ≤ 3 * x ^ (1 / 3 : ℝ) := by
    by_contra hnot
    have hlt : 3 * x ^ (1 / 3 : ℝ) < 1 + 2 * x := lt_of_not_ge hnot
    have hb : 0 ≤ 3 * x ^ (1 / 3 : ℝ) := by
      apply mul_nonneg (by norm_num)
      exact Real.rpow_nonneg hx_nonneg _
    have hpow : (3 * x ^ (1 / 3 : ℝ)) ^ 3 < (1 + 2 * x) ^ 3 :=
      pow_lt_pow_left₀ hlt hb (by norm_num : (3 : ℕ) ≠ 0)
    linarith [hcube_le_b, hpow]
  have h_cubic : (1 + 2 * x) / 3 ≤ x ^ (1 / 3 : ℝ) := by
    linarith
  have hratio_h : ((h : ℝ) / (g : ℝ)) ^ (1 / 3 : ℝ) ≤ φ h / φ g := by
    have hsc := hscale h g hhK hhg hgR
    have h1 := rpow_div_of_scale φ hK hhK hhg hgR hφh hφg hsc
    rw [Real.div_rpow (by positivity) (by positivity)]
    exact h1
  have h_final : x ^ (1 / 3 : ℝ) ≤ φ h / φ g := by
    dsimp [x]
    exact hratio_h
  have hweighted_x : c1 * (1 - φ (g - 1) / φ g) +
      c2 * (1 - φ (g - 2) / φ g) < (1 + 2 * x) / 3 :=
    lt_of_lt_of_le hweighted_df hlinear
  have hgoal : c1 * (1 - φ (g - 1) / φ g) +
      c2 * (1 - φ (g - 2) / φ g) < φ h / φ g :=
    lt_of_lt_of_le hweighted_x (le_trans h_cubic h_final)
  simpa [c1, c2] using hgoal

lemma sum_projection_eq
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (X : ι → Type w) [∀ i, Fintype (X i)]
    (S : Finset ι) (F : ((i : S) → X i.1) → ℝ) :
    (∑ x : (∀ i, X i), F (fun i : S => x i.1)) =
      (Fintype.card ((i : {i // i ∉ S}) → X i.1) : ℝ) *
        (∑ y : ((i : S) → X i.1), F y) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) X
  have h : (∑ x : (∀ i, X i), F (fun i : S => x i.1)) =
      ∑ p : ((i : S) → X i.1) × ((i : {i // i ∉ S}) → X i.1), F p.1 := by
    apply Fintype.sum_equiv e
    intro x
    simp [e, Equiv.piEquivPiSubtypeProd]
  rw [h]
  rw [Fintype.sum_prod_type]
  -- goal: ∑ x, ∑ y, F x = card * ∑ x, F x
  have hinner : ∀ y : ((i : S) → X i.1),
      (∑ z : ((i : {i // i ∉ S}) → X i.1), F y) =
        (Fintype.card ((i : {i // i ∉ S}) → X i.1) : ℝ) * F y := by
    intro y
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hinner]
  rw [← Finset.mul_sum]


lemma avg_projection_eq
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (X : ι → Type w) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (S : Finset ι) (F : ((i : S) → X i.1) → ℝ) :
    (Fintype.card (∀ i, X i) : ℝ)⁻¹ *
        (∑ x : (∀ i, X i), F (fun i : S => x i.1)) =
      (Fintype.card ((i : S) → X i.1) : ℝ)⁻¹ *
        (∑ y : ((i : S) → X i.1), F y) := by
  classical
  have hsum := sum_projection_eq X S F
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) X
  have hN : Fintype.card (∀ i, X i) =
      Fintype.card ((i : S) → X i.1) *
        Fintype.card ((i : {i // i ∉ S}) → X i.1) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hN_R : (Fintype.card (∀ i, X i) : ℝ) =
      (Fintype.card ((i : S) → X i.1) : ℝ) *
        (Fintype.card ((i : {i // i ∉ S}) → X i.1) : ℝ) := by
    exact_mod_cast hN
  have hZne : (Fintype.card ((i : {i // i ∉ S}) → X i.1) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [hsum, hN_R]
  field_simp [hZne]


lemma prod_card_projection_eq_pow
    {ι : Type u} {J : Type v} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (X : ι → Type w) [∀ i, Fintype (X i)]
    (S : J → Finset ι) (p : ℕ)
    (hcover : ∀ i : ι, (Finset.univ.filter (fun j : J => i ∈ S j)).card = p) :
    (∏ j : J, Fintype.card ((i : S j) → X i.1)) =
      (Fintype.card ((i : ι) → X i)) ^ p := by
  classical
  let c : ι → ℕ := fun i => Fintype.card (X i)
  have hL : (∏ j : J, Fintype.card ((i : S j) → X i.1)) =
      ∏ j : J, ∏ i : S j, c i.1 := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Fintype.card_pi]
  have hR : Fintype.card ((i : ι) → X i) = ∏ i : ι, c i := by
    rw [Fintype.card_pi]
  rw [hL, hR]
  rw [← Finset.prod_pow]
  let e : (Sigma (fun j : J => S j)) ≃ (Sigma (fun i : ι => {j : J // i ∈ S j})) :=
  { toFun := fun x => ⟨x.2.1, ⟨x.1, x.2.2⟩⟩
    invFun := fun y => ⟨y.2.1, ⟨y.1, y.2.2⟩⟩
    left_inv := by rintro ⟨j, ⟨i, hi⟩⟩; simp
    right_inv := by rintro ⟨i, ⟨j, hi⟩⟩; simp }
  have hsigma : (∏ j : J, ∏ i : S j, c i.1) =
      ∏ y : (Sigma (fun i : ι => {j : J // i ∈ S j})), c y.1 := by
    rw [← Fintype.prod_sigma (f := fun x : Sigma (fun j : J => S j) => c x.2.1)]
    exact Fintype.prod_equiv e
      (fun x : Sigma (fun j : J => S j) => c x.2.1)
      (fun y : Sigma (fun i : ι => {j : J // i ∈ S j}) => c y.1)
      (by intro x; rfl)
  rw [hsigma]
  rw [Fintype.prod_sigma (f := fun y : Sigma (fun i : ι => {j : J // i ∈ S j}) => c y.1)]
  apply Finset.prod_congr rfl
  intro i hi
  change (∏ _ : {j : J // i ∈ S j}, c i) = c i ^ p
  rw [Finset.prod_const, Finset.card_univ]
  have hcard : Fintype.card {j : J // i ∈ S j} = p := by
    rw [Fintype.card_subtype]
    exact hcover i
  rw [hcard]


lemma loomis_whitney_projection
    {ι : Type u} {J : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (X : ι → Type w) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (S : J → Finset ι) (p : ℕ) (hp : 1 ≤ p)
    (hcover : ∀ i : ι, (Finset.univ.filter (fun j : J => i ∈ S j)).card = p)
    (F : ∀ j : J, ((i : S j) → X i.1) → ℝ)
    (hF : ∀ j y, 0 ≤ F j y) :
    (∑ x : (∀ i, X i), ∏ j : J,
        (F j (fun i : S j => x i.1)) ^ (1 / (p : ℝ))) ≤
      ∏ j : J, (∑ y : ((i : S j) → X i.1), F j y) ^ (1 / (p : ℝ)) := by
  classical
  let Y : J → Type _ := fun j => ((i : S j) → X i.1)
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  let g : J → ((i : ι) → X i) → ℝ := fun j x =>
    (F j (fun i : S j => x i.1)) ^ (1 / (p : ℝ))
  have hsupp : ∀ j, DependsOnly (g j) (S j) := by
    intro j x y hxy
    dsimp [g]
    congr 1
    have hfun : (fun i : S j => x i.1) = fun i : S j => y i.1 := by
      funext i
      exact hxy i.1 i.2
    rw [hfun]
  have hnonneg : ∀ j x, 0 ≤ g j x := by
    intro j x
    dsimp [g]
    exact Real.rpow_nonneg (hF j _) _
  have hfin := finner_avg_aux J (Fintype.card ι) ι rfl X p hp S hcover g hsupp hnonneg
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hpow : ∀ (j : J) (x : (∀ i, X i)),
      (g j x) ^ (p : ℝ) = F j (fun i : S j => x i.1) := by
    intro j x
    dsimp [g]
    simpa [one_div] using Real.rpow_inv_rpow (hF j _) hpR
  have hRHS_eq : (∏ j : J, ((Fintype.card (∀ i, X i) : ℝ)⁻¹ *
      ∑ x : (∀ i, X i), (g j x) ^ (p : ℝ)) ^ (1 / (p : ℝ))) =
      ∏ j : J, ((Fintype.card (Y j) : ℝ)⁻¹ *
        ∑ y : Y j, F j y) ^ (1 / (p : ℝ)) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hbase : (Fintype.card (∀ i, X i) : ℝ)⁻¹ *
        ∑ x : (∀ i, X i), (g j x) ^ (p : ℝ) =
        (Fintype.card (Y j) : ℝ)⁻¹ * ∑ y : Y j, F j y := by
      rw [Finset.sum_congr rfl (by intro x hx; exact hpow j x)]
      have havg := avg_projection_eq X (S j) (F j)
      simpa [Y] using havg
    rw [hbase]
  have hfin' := hfin
  rw [hRHS_eq] at hfin'
  have hsum_le : (∑ x : (∀ i, X i), ∏ j : J, g j x) ≤
      (Fintype.card (∀ i, X i) : ℝ) *
        ∏ j : J, ((Fintype.card (Y j) : ℝ)⁻¹ *
          ∑ y : Y j, F j y) ^ (1 / (p : ℝ)) := by
    have hNpos : (0 : ℝ) < (Fintype.card (∀ i, X i) : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := (∀ i, X i)))
    have hmul := mul_le_mul_of_nonneg_left hfin' hNpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul] at hmul
  have hcard_prod_R : (∏ j : J, (Fintype.card (Y j) : ℝ)) =
      (Fintype.card (∀ i, X i) : ℝ) ^ p := by
    have hnat := prod_card_projection_eq_pow X S p hcover
    dsimp [Y]
    exact_mod_cast hnat
  have hprod_N : (∏ j : J, ((Fintype.card (Y j) : ℝ)⁻¹)) =
      ((Fintype.card (∀ i, X i) : ℝ) ^ p)⁻¹ := by
    rw [Finset.prod_inv_distrib (s := Finset.univ)
      (f := fun j : J => (Fintype.card (Y j) : ℝ))]
    rw [hcard_prod_R]
  have hN_inv_rpow : (((Fintype.card (∀ i, X i) : ℝ) ^ p)⁻¹) ^ (1 / (p : ℝ)) =
      (Fintype.card (∀ i, X i) : ℝ)⁻¹ := by
    have hN_nonneg : (0 : ℝ) ≤ (Fintype.card (∀ i, X i) : ℝ) := by positivity
    rw [Real.inv_rpow (by positivity : (0 : ℝ) ≤ (Fintype.card (∀ i, X i) : ℝ) ^ p)]
    rw [inv_inj]
    rw [← Real.rpow_natCast (Fintype.card (∀ i, X i) : ℝ) p]
    rw [← Real.rpow_mul hN_nonneg]
    have hpmul : ((p : ℝ) * (1 / (p : ℝ))) = 1 := by field_simp [hpR]
    rw [hpmul, Real.rpow_one]
  have hprod_rpow : (∏ j : J, ((Fintype.card (Y j) : ℝ)⁻¹) ^ (1 / (p : ℝ))) =
      (Fintype.card (∀ i, X i) : ℝ)⁻¹ := by
    rw [← finset_prod_rpow_nonneg (s := Finset.univ)
      (f := fun j : J => (Fintype.card (Y j) : ℝ)⁻¹)
      (by intro j hj; positivity) (1 / (p : ℝ))]
    rw [hprod_N, hN_inv_rpow]
  have hprod_S : (∏ j : J, ((Fintype.card (Y j) : ℝ)⁻¹ *
        ∑ y : Y j, F j y) ^ (1 / (p : ℝ))) =
      (Fintype.card (∀ i, X i) : ℝ)⁻¹ *
        ∏ j : J, (∑ y : Y j, F j y) ^ (1 / (p : ℝ)) := by
    have hsplit : ∀ j ∈ (Finset.univ : Finset J),
        ((Fintype.card (Y j) : ℝ)⁻¹ * ∑ y : Y j, F j y) ^ (1 / (p : ℝ)) =
          ((Fintype.card (Y j) : ℝ)⁻¹) ^ (1 / (p : ℝ)) *
            (∑ y : Y j, F j y) ^ (1 / (p : ℝ)) := by
      intro j hj
      apply Real.mul_rpow
      · positivity
      · exact Finset.sum_nonneg (by intro y hy; exact hF j y)
    rw [Finset.prod_congr rfl hsplit]
    rw [Finset.prod_mul_distrib]
    rw [hprod_rpow]
  have hnorm : (Fintype.card (∀ i, X i) : ℝ) *
      (∏ j : J, ((Fintype.card (Y j) : ℝ)⁻¹ *
          ∑ y : Y j, F j y) ^ (1 / (p : ℝ))) =
      ∏ j : J, (∑ y : Y j, F j y) ^ (1 / (p : ℝ)) := by
    have hNpos : (0 : ℝ) < (Fintype.card (∀ i, X i) : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := (∀ i, X i)))
    rw [hprod_S]
    rw [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
  calc
    (∑ x : (∀ i, X i), ∏ j : J, g j x) ≤
        (Fintype.card (∀ i, X i) : ℝ) *
          ∏ j : J, ((Fintype.card (Y j) : ℝ)⁻¹ *
            ∑ y : Y j, F j y) ^ (1 / (p : ℝ)) := hsum_le
    _ = ∏ j : J, (∑ y : Y j, F j y) ^ (1 / (p : ℝ)) := hnorm

lemma exists_absorb_const
    (A B E : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 < E) :
    ∃ C : ℝ, 0 < C ∧
      ∀ D φ : ℝ, 1 ≤ D → C * Real.log (2 + D) ≤ φ →
        A * (2 + D) ^ B ≤ Real.exp (E * φ) := by
  by_cases hA0 : A = 0
  · refine ⟨1, by norm_num, ?_⟩
    intro D φ hD hφ
    simp [hA0]
    exact (Real.exp_pos _).le
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    let B0 : ℝ := max 0 (Real.log A / Real.log 3)
    have hB0_nonneg : 0 ≤ B0 := le_max_left _ _
    let C : ℝ := (B + B0 + 1) / E
    have hCpos : 0 < C := by
      apply div_pos
      · linarith
      · exact hE
    refine ⟨C, hCpos, ?_⟩
    intro D φ hD hφ
    have hDpos : (0 : ℝ) < 2 + D := by linarith
    have h3le : (3 : ℝ) ≤ 2 + D := by linarith
    have hlog3pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
    have hB0_ge : Real.log A / Real.log 3 ≤ B0 := le_max_right _ _
    have hA_le_3B0 : A ≤ (3 : ℝ) ^ B0 := by
      by_cases hA1 : 1 ≤ A
      · have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA1
        have hB0_eq : B0 = Real.log A / Real.log 3 := by
          dsimp [B0]
          apply max_eq_right
          exact div_nonneg hlogA (le_of_lt hlog3pos)
        rw [hB0_eq]
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
        have harg : Real.log 3 * (Real.log A / Real.log 3) = Real.log A := by
          field_simp [ne_of_gt hlog3pos]
        rw [harg, Real.exp_log hApos]
      · have hA_lt_one : A < 1 := by linarith
        have hB0_eq : B0 = 0 := by
          dsimp [B0]
          rw [max_eq_left]
          have hlogA : Real.log A ≤ 0 := Real.log_nonpos hA hA_lt_one.le
          exact div_nonpos_of_nonpos_of_nonneg hlogA (le_of_lt hlog3pos)
        rw [hB0_eq]
        simp only [Real.rpow_zero]
        exact hA_lt_one.le
    have hA_le_base : A ≤ (2 + D) ^ B0 := by
      have hpow_le : (3 : ℝ) ^ B0 ≤ (2 + D) ^ B0 :=
        Real.rpow_le_rpow (by norm_num) h3le hB0_nonneg
      exact le_trans hA_le_3B0 hpow_le
    have hBC : B0 + B ≤ E * C := by
      dsimp [C]
      have hEne : E ≠ 0 := ne_of_gt hE
      field_simp [hEne]
      linarith
    have hprod : A * (2 + D) ^ B ≤ (2 + D) ^ (B0 + B) := by
      calc
        A * (2 + D) ^ B ≤ (2 + D) ^ B0 * (2 + D) ^ B := by
          exact mul_le_mul_of_nonneg_right hA_le_base (Real.rpow_nonneg (le_of_lt hDpos) B)
        _ = (2 + D) ^ (B0 + B) := by
          rw [← Real.rpow_add hDpos]
    have hpow_le : (2 + D) ^ (B0 + B) ≤ (2 + D) ^ (E * C) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 2 + D) hBC
    have hC_log : E * C * Real.log (2 + D) ≤ E * φ := by
      have hlog_nonneg : 0 ≤ Real.log (2 + D) := by
        apply Real.log_nonneg
        linarith
      have hC_log_le : C * Real.log (2 + D) ≤ φ := hφ
      have h := mul_le_mul_of_nonneg_left hC_log_le (le_of_lt hE)
      simpa [mul_assoc, mul_comm, mul_left_comm] using h
    have hexp_le : (2 + D) ^ (E * C) ≤ Real.exp (E * φ) := by
      rw [Real.rpow_def_of_pos hDpos]
      apply Real.exp_le_exp.mpr
      simpa [mul_comm, mul_left_comm, mul_assoc] using hC_log
    exact le_trans (le_trans hprod hpow_le) hexp_le

lemma card_subsets_card_le {α : Type*} [DecidableEq α] (V : Finset α) (R : ℕ)
    (hV : 1 ≤ V.card) :
    (V.powerset.filter (fun M : Finset α => M.card ≤ R)).card ≤ (R + 1) * V.card ^ R := by
  induction R with
  | zero =>
      have h : V.powerset.filter (fun M : Finset α => M.card ≤ 0) = {∅} := by
        ext M
        constructor
        · intro hM
          rw [Finset.mem_filter] at hM
          have hcard : M.card = 0 := by omega
          rw [Finset.card_eq_zero] at hcard
          rw [Finset.mem_singleton]
          exact hcard
        · intro hM
          rw [Finset.mem_singleton] at hM
          subst hM
          rw [Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · rw [Finset.mem_powerset]
            exact Finset.empty_subset V
          · simp
      rw [h]
      simp
  | succ R ih =>
      let A := V.powerset.filter (fun M : Finset α => M.card ≤ R)
      let B := Finset.powersetCard (R + 1) V
      have hsub : V.powerset.filter (fun M : Finset α => M.card ≤ R + 1) = A ∪ B := by
        ext M
        simp only [A, B, Finset.mem_filter, Finset.mem_union, Finset.mem_powerset,
          Finset.mem_powersetCard]
        constructor
        · rintro ⟨hMV, hcard⟩
          by_cases hle : M.card ≤ R
          · exact Or.inl ⟨hMV, hle⟩
          · right
            exact ⟨hMV, by omega⟩
        · rintro (⟨hMV, hle⟩ | ⟨hMV, hcard⟩)
          · exact ⟨hMV, by omega⟩
          · exact ⟨hMV, by omega⟩
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro M hA hB
        simp only [A, B, Finset.mem_filter, Finset.mem_powersetCard] at hA hB
        omega
      have hcard : (V.powerset.filter (fun M : Finset α => M.card ≤ R + 1)).card =
          A.card + B.card := by
        rw [hsub, Finset.card_union_of_disjoint hdisj]
      rw [hcard]
      have hih : A.card ≤ (R + 1) * V.card ^ R := ih
      have hB : B.card = V.card.choose (R + 1) := Finset.card_powersetCard _ _
      have hB_le : B.card ≤ V.card ^ (R + 1) := by
        rw [hB]
        exact Nat.choose_le_pow _ _
      have hpow : V.card ^ R ≤ V.card ^ (R + 1) := by
        exact Nat.pow_le_pow_right (by omega : 0 < V.card) (Nat.le_succ R)
      calc
        A.card + B.card ≤ (R + 1) * V.card ^ R + V.card ^ (R + 1) :=
          Nat.add_le_add hih hB_le
        _ ≤ (R + 2) * V.card ^ (R + 1) := by
          have h1 : (R + 1) * V.card ^ R ≤ (R + 1) * V.card ^ (R + 1) :=
            Nat.mul_le_mul_left _ hpow
          have h2 : (R + 1) * V.card ^ (R + 1) + V.card ^ (R + 1) =
              (R + 2) * V.card ^ (R + 1) := by ring
          rw [← h2]
          exact Nat.add_le_add h1 (le_refl _)

lemma card_markOrientationData_le
    (H : ConnStampedSubgraph G S) (R L : ℕ) (hR : 1 ≤ R) :
    ((H : StampedSubgraph G S).sub.verts.toFinset.powerset.filter
        (fun M : Finset V => M.card ≤ R)).card *
      (2 * edgeCount (H : StampedSubgraph G S)) ^ L ≤
    (R + 1) * 2 ^ L *
      (edgeCount (H : StampedSubgraph G S) + 1) ^ (R + L) := by
  classical
  let VH : Finset V := (H : StampedSubgraph G S).sub.verts.toFinset
  have hVH_nonempty : VH.Nonempty := by
    have hne : (H : StampedSubgraph G S).sub.verts.Nonempty := H.2.nonempty
    rcases hne with ⟨v, hv⟩
    exact ⟨v, by simpa [VH] using hv⟩
  have hVH_pos : 1 ≤ VH.card := Finset.one_le_card.mpr hVH_nonempty
  have hVH_card : VH.card = vertexCount (H : StampedSubgraph G S) := by
    dsimp [VH]
    rw [vertexCount_eq_natCard]
    rw [Nat.card_eq_fintype_card]
    rw [Set.toFinset_card]
  have hVH_le : VH.card ≤ edgeCount (H : StampedSubgraph G S) + 1 := by
    rw [hVH_card]
    exact vertexCount_le_edgeCount_add_one H
  have hmark : (VH.powerset.filter (fun M : Finset V => M.card ≤ R)).card ≤
      (R + 1) * VH.card ^ R :=
    card_subsets_card_le VH R hVH_pos
  have hmark' : (VH.powerset.filter (fun M : Finset V => M.card ≤ R)).card ≤
      (R + 1) * (edgeCount (H : StampedSubgraph G S) + 1) ^ R := by
    refine le_trans hmark ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hVH_le R)
  have hpow : VH.card ≤ edgeCount (H : StampedSubgraph G S) + 1 := hVH_le
  have horient : (2 * edgeCount (H : StampedSubgraph G S)) ^ L ≤
      2 ^ L * (edgeCount (H : StampedSubgraph G S) + 1) ^ L := by
    have h1 : 2 * edgeCount (H : StampedSubgraph G S) ≤
        2 * (edgeCount (H : StampedSubgraph G S) + 1) := by omega
    calc
      (2 * edgeCount (H : StampedSubgraph G S)) ^ L
          ≤ (2 * (edgeCount (H : StampedSubgraph G S) + 1)) ^ L :=
            Nat.pow_le_pow_left h1 L
      _ = 2 ^ L * (edgeCount (H : StampedSubgraph G S) + 1) ^ L := by
            rw [mul_pow]
  calc
    (VH.powerset.filter (fun M : Finset V => M.card ≤ R)).card *
        (2 * edgeCount (H : StampedSubgraph G S)) ^ L
        ≤ ((R + 1) * (edgeCount (H : StampedSubgraph G S) + 1) ^ R) *
            (2 ^ L * (edgeCount (H : StampedSubgraph G S) + 1) ^ L) := by
          exact Nat.mul_le_mul hmark' horient
    _ = (R + 1) * 2 ^ L *
          (edgeCount (H : StampedSubgraph G S) + 1) ^ (R + L) := by
          rw [pow_add]
          ring

lemma smallBlock_prefactor_absorb (R : ℕ) :
    ∃ C η : ℝ, 0 < η ∧ ∀ φ : ℝ, C ≤ φ →
      (R : ℝ) ^ 2 * Real.exp (-(2 / (5 : ℝ) ^ (1 / 3 : ℝ)) * φ) ≤
        Real.exp (-(1 + η) * φ) := by
  have hcpos : (0 : ℝ) < (5 : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have h5lt8 : (5 : ℝ) < 8 := by norm_num
  have hpow_lt : (5 : ℝ) ^ (1 / 3 : ℝ) < (8 : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_lt_rpow (by norm_num) h5lt8 (by norm_num)
  have h8 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num]
    rw [← Real.rpow_natCast (2 : ℝ) 3]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hc_lt_two : (5 : ℝ) ^ (1 / 3 : ℝ) < 2 := by
    calc
      (5 : ℝ) ^ (1 / 3 : ℝ) < (8 : ℝ) ^ (1 / 3 : ℝ) := hpow_lt
      _ = 2 := h8
  have hgt : (1 : ℝ) < 2 / (5 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [lt_div_iff₀ hcpos]
    linarith
  let η : ℝ := (2 / (5 : ℝ) ^ (1 / 3 : ℝ) - 1) / 2
  have hηpos : 0 < η := by
    dsimp [η]
    linarith
  by_cases hR0 : R = 0
  · refine ⟨1, η, hηpos, ?_⟩
    intro φ hφ
    subst R
    norm_num
    exact (Real.exp_pos _).le
  · have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hR0
    have hlogR : 0 ≤ Real.log (R : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hR0)
    let C : ℝ := (2 * Real.log (R : ℝ)) / η
    refine ⟨C, η, hηpos, ?_⟩
    intro φ hφ
    have hηne : η ≠ 0 := ne_of_gt hηpos
    have hmul : 2 * Real.log (R : ℝ) ≤ η * φ := by
      have h := mul_le_mul_of_nonneg_left hφ hηpos.le
      have hC : η * C = 2 * Real.log (R : ℝ) := by
        dsimp [C]
        field_simp [hηne]
      rw [hC] at h
      exact h
    have hR2 : (R : ℝ) ^ 2 ≤ Real.exp (η * φ) := by
      have hexp : Real.exp (2 * Real.log (R : ℝ)) = (R : ℝ) ^ 2 := by
        rw [show (2 : ℝ) * Real.log (R : ℝ) =
            ((2 : ℕ) : ℝ) * Real.log (R : ℝ) by norm_num]
        rw [Real.exp_natCast_mul]
        rw [Real.exp_log hRpos]
      rw [← hexp]
      exact Real.exp_le_exp.mpr hmul
    have hc_eq : (2 : ℝ) / (5 : ℝ) ^ (1 / 3 : ℝ) = 1 + 2 * η := by
      dsimp [η]
      ring
    have hLHS_eq : (R : ℝ) ^ 2 * Real.exp (-(2 / (5 : ℝ) ^ (1 / 3 : ℝ)) * φ) =
        (R : ℝ) ^ 2 * Real.exp (-(1 + 2 * η) * φ) := by
      rw [hc_eq]
    calc
      (R : ℝ) ^ 2 * Real.exp (-(2 / (5 : ℝ) ^ (1 / 3 : ℝ)) * φ)
          = (R : ℝ) ^ 2 * Real.exp (-(1 + 2 * η) * φ) := hLHS_eq
      _ ≤ Real.exp (η * φ) * Real.exp (-(1 + 2 * η) * φ) :=
            mul_le_mul_of_nonneg_right hR2 (Real.exp_pos _).le
      _ = Real.exp (-(1 + η) * φ) := by
            rw [← Real.exp_add]
            congr 1
            ring

lemma largeBlock_chainCount_le
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (hMsub : blockBasicMarks F H C ⊆ M)
    (hLargePos : 0 < blockRank F (H : StampedSubgraph G S) C)
    (hg5 : 5 ≤ stampedRank F (H : StampedSubgraph G S))
    (hMmax : M.card ≤ max 2 (blockBasicMarks F H C).card)
    (R : ℕ) (hR : stampedRank F (H : StampedSubgraph G S) ≤ R) :
    Nat.card (ChainIndex (C.toSimpleGraph) U) ≤ 3 * R := by
  classical
  have hMnonempty : M.Nonempty := Finset.card_pos.mp (by omega)
  have hr : 1 ≤ C.toSimpleGraph.edgeSet.ncard + 1 - Nat.card C :=
    one_le_blockCycleRank (H : StampedSubgraph G S) C hEdge
  have hchain := natCard_chainIndex_eq_marks_add_cycleRank_sub_one
    (C.toSimpleGraph) M U hU hMnonempty hGconn hdeg hr
  have hMark : M.card ≤ stampedRank F (H : StampedSubgraph G S) +
      blockRank F (H : StampedSubgraph G S) C - 2 :=
    blockMarks_card_le F H C hLargePos hg5 M hMsub hMcard hMmax
  have hcycle_le : C.toSimpleGraph.edgeSet.ncard + 1 - Nat.card C ≤
      blockRank F (H : StampedSubgraph G S) C := by
    dsimp [blockRank]
    omega
  have hhR : blockRank F (H : StampedSubgraph G S) C ≤ R := by
    have := blockRank_le_stampedRank F H C
    omega
  rw [hchain]
  omega

/-- The image in the ambient vertex set of a set of marked block vertices. -/
noncomputable def markSetV (H : StampedSubgraph G S)
    (C : (blockGraph H).ConnectedComponent) (M : Finset C) : Finset V :=
  M.image (fun v : C => (v.1.1 : V))

lemma mem_markSetV {H : StampedSubgraph G S}
    {C : (blockGraph H).ConnectedComponent} {M : Finset C} {v : V} :
    v ∈ markSetV H C M ↔ ∃ x ∈ M, (x.1.1 : V) = v := by
  simp [markSetV]

/-- Two edges are directly joined if they share an unmarked vertex. -/
def edgeJoin (M : Finset V) (e f : Sym2 V) : Prop :=
  ∃ v : V, v ∉ M ∧ v ∈ e ∧ v ∈ f

/-- The equivalence relation generated by joining at unmarked vertices,
where every intermediate edge is required to lie in `E`. -/
def edgeEquivOn (E : Set (Sym2 V)) (M : Finset V) : Sym2 V → Sym2 V → Prop :=
  Relation.EqvGen (fun e f => e ∈ E ∧ f ∈ E ∧ edgeJoin M e f)

lemma edgeEquivOn_invariant
    {E X : Set (Sym2 V)} {M : Finset V} {e f : Sym2 V}
    (hc : ∀ ⦃x y⦄, x ∈ X → y ∈ E → edgeJoin M x y → y ∈ X)
    (h : edgeEquivOn E M e f) : e ∈ X ↔ f ∈ X := by
  induction h with
  | rel x y hxy =>
      obtain ⟨hx, hy, v, hv, hvx, hvy⟩ := hxy
      exact ⟨fun a => hc a hy ⟨v, hv, hvx, hvy⟩,
        fun b => hc b hx ⟨v, hv, hvy, hvx⟩⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma edgeEquivOn_class_eq
    {E X : Set (Sym2 V)} {M : Finset V} {e : Sym2 V}
    (he : e ∈ X) (hs : X ⊆ E)
    (hc : ∀ ⦃x y⦄, x ∈ X → y ∈ E → edgeJoin M x y → y ∈ X)
    (hr : ∀ y ∈ X, edgeEquivOn E M e y) :
    {y ∈ E | edgeEquivOn E M e y} = X := by
  ext y
  exact ⟨fun h => (edgeEquivOn_invariant hc h.2).mp he,
    fun h => ⟨hs h, hr y h⟩⟩

lemma edgeEquivOn_map_walk
    {α : Type*} {f : α → V} (G : SimpleGraph α)
    {M : Finset V} (hM : ∀ x : α, f x ∉ M)
    {E : Set (Sym2 V)} (hE : ∀ e ∈ G.edgeSet, Sym2.map f e ∈ E)
    {u v : α} (p : G.Walk u v)
    {eG fG : Sym2 α} (heG : eG ∈ G.edgeSet) (hu : u ∈ eG)
    (hfG : fG ∈ G.edgeSet) (hv : v ∈ fG) :
    edgeEquivOn E M (Sym2.map f eG) (Sym2.map f fG) := by
  classical
  let motive : ∀ u v : α, G.Walk u v → Prop := fun u v p =>
    ∀ eG fG : Sym2 α, eG ∈ G.edgeSet → u ∈ eG →
      fG ∈ G.edgeSet → v ∈ fG →
      edgeEquivOn E M (Sym2.map f eG) (Sym2.map f fG)
  refine (p.rec (motive := motive) ?nil ?cons) eG fG heG hu hfG hv
  · intro u' eG fG heG hu hfG hv
    apply Relation.EqvGen.rel
    refine ⟨hE eG heG, hE fG hfG, f u', hM u', ?_, ?_⟩
    · exact Sym2.mem_map.mpr ⟨u', hu, rfl⟩
    · exact Sym2.mem_map.mpr ⟨u', hv, rfl⟩
  · intro u' w v' a p' ih eG fG heG hu hfG hv
    let aE : Sym2 α := s(u', w)
    have hat : aE ∈ G.edgeSet := (SimpleGraph.mem_edgeSet (G := G)).mpr a
    have hu_a : u' ∈ aE := Sym2.mem_mk_left u' w
    have hw_a : w ∈ aE := Sym2.mem_mk_right u' w
    have h1 : edgeEquivOn E M (Sym2.map f eG) (Sym2.map f aE) := by
      apply Relation.EqvGen.rel
      refine ⟨hE eG heG, hE aE hat, f u', hM u', ?_, ?_⟩
      · exact Sym2.mem_map.mpr ⟨u', hu, rfl⟩
      · exact Sym2.mem_map.mpr ⟨u', hu_a, rfl⟩
    have h2 : edgeEquivOn E M (Sym2.map f aE) (Sym2.map f fG) :=
      ih aE fG hat hw_a hfG hv
    exact Relation.EqvGen.trans _ _ _ h1 h2

lemma edgeEquivOn_map_of_connected
    {α : Type*} {f : α → V} (G : SimpleGraph α) (hG : G.Connected)
    {M : Finset V} (hM : ∀ x : α, f x ∉ M)
    {E : Set (Sym2 V)} (hE : ∀ e ∈ G.edgeSet, Sym2.map f e ∈ E)
    {e f' : Sym2 V}
    (he : e ∈ Sym2.map f '' G.edgeSet) (hf' : f' ∈ Sym2.map f '' G.edgeSet) :
    edgeEquivOn E M e f' := by
  classical
  rcases he with ⟨eG, heG, rfl⟩
  rcases hf' with ⟨fG, hfG, rfl⟩
  have hu : eG.out.1 ∈ eG := Sym2.out_fst_mem eG
  have hv : fG.out.1 ∈ fG := Sym2.out_fst_mem fG
  obtain ⟨p⟩ := hG.preconnected eG.out.1 fG.out.1
  exact edgeEquivOn_map_walk G hM hE p heG hu hfG hv



lemma exists_preimage_edge (Hs : StampedSubgraph G S) {e : Sym2 V} (he : e ∈ Hs.sub.edgeSet) :
    ∃ eH : Sym2 Hs.sub.verts, eH ∈ Hs.sub.coe.edgeSet ∧
      Sym2.map (fun x : Hs.sub.verts => (x : V)) eH = e := by
  rw [← SimpleGraph.Subgraph.image_coe_edgeSet_coe Hs.sub] at he
  exact he


lemma exists_preimage_edge_vertex (Hs : StampedSubgraph G S) {e : Sym2 V}
    (he : e ∈ Hs.sub.edgeSet) {v : V} (hv : v ∈ e) :
    ∃ (eH : Sym2 Hs.sub.verts) (vH : Hs.sub.verts),
      eH ∈ Hs.sub.coe.edgeSet ∧
      Sym2.map (fun x : Hs.sub.verts => (x : V)) eH = e ∧
      vH ∈ eH ∧ (vH : V) = v := by
  obtain ⟨eH, heH, hmap⟩ := exists_preimage_edge Hs he
  have hv' : v ∈ Sym2.map (fun x : Hs.sub.verts => (x : V)) eH := by
    rw [hmap]; exact hv
  rw [Sym2.mem_map] at hv'
  rcases hv' with ⟨vH, hvH, hvHv⟩
  exact ⟨eH, vH, heH, hmap, hvH, hvHv⟩


lemma exists_block_vertex_of_mem_blockChainEdgesV
    (Hs : StampedSubgraph G S) (C : (blockGraph Hs).ConnectedComponent)
    (U : Set C) (i : ChainIndex (C.toSimpleGraph) U)
    {e : Sym2 V} (he : e ∈ blockChainEdgesV Hs C U i) {v : V} (hv : v ∈ e) :
    ∃ vC : C, (vC.1.1 : V) = v := by
  classical
  rcases he with ⟨eC, heC, hmap⟩
  have hv' : v ∈ Sym2.map (fun x : C => (x.1.1 : V)) eC := by
    rw [hmap]
    exact hv
  rw [Sym2.mem_map] at hv'
  rcases hv' with ⟨vC, hvC, hvCv⟩
  exact ⟨vC, hvCv⟩


lemma mem_exteriorEdgeSet_of_mem_outsideEdgeSetV_of_block_vertex
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    {v : C} {e : Sym2 V}
    (he : e ∈ outsideEdgeSetV (H : StampedSubgraph G S) C)
    (hv : (v.1.1 : V) ∈ e) :
    e ∈ exteriorEdgeSet (H : StampedSubgraph G S) C v := by
  classical
  let Hs : StampedSubgraph G S := (H : StampedSubgraph G S)
  let B := outsideBlockGraph Hs C
  have heunion : e ∈ Set.iUnion (fun w : C => exteriorEdgeSet Hs C w) := by
    rw [exteriorEdgeSet_iUnion H C]
    exact he
  rw [Set.mem_iUnion] at heunion
  rcases heunion with ⟨w, hw⟩
  let K := B.connectedComponentMk w.1
  have hw' : e ∈ exteriorEdgeSetOfComponent Hs C K := by
    simpa [K, exteriorEdgeSet] using hw
  rcases hw' with ⟨eK, heK, hmap⟩
  have hv' : (v.1.1 : V) ∈ Sym2.map (fun u : K => (u.1.1 : V)) eK := by
    rw [hmap]
    exact hv
  rw [Sym2.mem_map] at hv'
  rcases hv' with ⟨u, hu, huv⟩
  have hu_eq : u.1 = v.1 := Subtype.ext huv
  have hv_supp : v.1 ∈ K.supp := by
    rw [← hu_eq]
    exact u.2
  have hw_supp : w.1 ∈ K.supp := (K.mem_supp_iff w.1).mpr rfl
  have hreach : B.Reachable v.1 w.1 := K.reachable_of_mem_supp hv_supp hw_supp
  have hvw : v = w := exterior_component_unique_block_vertex H C hreach
  rw [← hvw] at hw
  exact hw


lemma mem_chainCoord_of_unmarked_block_vertex
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    {v : V} {vC : C} (hv : (vC.1.1 : V) = v)
    (hvM : v ∉ markSetV (H : StampedSubgraph G S) C M)
    {f : Sym2 V} (hf : f ∈ (H : StampedSubgraph G S).sub.edgeSet)
    (hfv : v ∈ f) :
    ∃ i : ChainIndex (C.toSimpleGraph) U,
      vC ∈ chainInteriorVertices (C.toSimpleGraph) U i ∧
      f ∈ chainCoordEdges (H : StampedSubgraph G S) C U i := by
  classical
  let Hs : StampedSubgraph G S := (H : StampedSubgraph G S)
  have hvCnotM : vC ∉ M := by
    intro h
    apply hvM
    rw [mem_markSetV]
    exact ⟨vC, h, hv⟩
  have hvCU : vC ∈ U := by
    rw [hU]
    exact hvCnotM
  have hmemUnion : vC ∈ Set.iUnion (chainInteriorVertices (C.toSimpleGraph) U) := by
    rw [chainInteriorVertices_iUnion]
    exact hvCU
  rw [Set.mem_iUnion] at hmemUnion
  rcases hmemUnion with ⟨i, hvi⟩
  cases i with
  | inr eM =>
      exfalso
      simpa [chainInteriorVertices] using hvi
  | inl K =>
      refine ⟨Sum.inl K, hvi, ?_⟩
      have hS : vC ∈ componentVertices (C.toSimpleGraph) U K := hvi
      have hf_union : f ∈ blockEdgeSetV Hs C ∪ outsideEdgeSetV Hs C := by
        have h := hf
        rw [blockEdgeSetV_union_outsideEdgeSetV] at h
        exact h
      rcases hf_union with hblock | houtside
      · rcases hblock with ⟨fC, hfC, hmap⟩
        have hv' : v ∈ Sym2.map (fun x : C => (x.1.1 : V)) fC := by
          rw [hmap]
          exact hfv
        rw [Sym2.mem_map] at hv'
        rcases hv' with ⟨xC, hxC, hxCv⟩
        have hxC_eq : xC = vC := by
          apply blockVertexMap_injective Hs C
          exact hxCv.trans hv.symm
        rw [hxC_eq] at hxC
        have hmemChainEdges : fC ∈ chainEdges (C.toSimpleGraph) U (Sum.inl K) := by
          rw [chainEdges]
          refine ⟨hfC, ?_⟩
          have hmemOut := (sym2_mem_out_iff fC vC).mp hxC
          rcases hmemOut with h | h
          · left
            rw [← h]
            exact hS
          · right
            rw [← h]
            exact hS
        have hfBlockChain : f ∈ blockChainEdgesV Hs C U (Sum.inl K) := by
          rw [blockChainEdgesV]
          exact ⟨fC, hmemChainEdges, hmap⟩
        exact Or.inl hfBlockChain
      · have hv_in_f : (vC.1.1 : V) ∈ f := by
          rw [hv]
          exact hfv
        have hfExt : f ∈ exteriorEdgeSet Hs C vC :=
          mem_exteriorEdgeSet_of_mem_outsideEdgeSetV_of_block_vertex H C houtside hv_in_f
        have hfChainExt : f ∈ chainExteriorEdges Hs C U (Sum.inl K) := by
          rw [chainExteriorEdges, Set.mem_iUnion]
          exact ⟨⟨vC, hvi⟩, hfExt⟩
        exact Or.inr hfChainExt


lemma exists_component_vertex_of_mem_exteriorEdgeSet
    (Hs : StampedSubgraph G S) (C : (blockGraph Hs).ConnectedComponent) {w : C} {e : Sym2 V}
    (he : e ∈ exteriorEdgeSet Hs C w) {v : V} (hv : v ∈ e) :
    ∃ vH : Hs.sub.verts, (vH : V) = v ∧
      vH ∈ ((outsideBlockGraph Hs C).connectedComponentMk w.1).supp := by
  classical
  let K := (outsideBlockGraph Hs C).connectedComponentMk w.1
  have he' : e ∈ exteriorEdgeSetOfComponent Hs C K := by
    simpa [K, exteriorEdgeSet] using he
  rcases he' with ⟨eK, heK, hmap⟩
  have hv' : v ∈ Sym2.map (fun u : K => (u.1.1 : V)) eK := by
    rw [hmap]
    exact hv
  rw [Sym2.mem_map] at hv'
  rcases hv' with ⟨u, hu, huv⟩
  exact ⟨u.1, huv, u.2⟩


lemma mem_exteriorEdgeSet_of_outside_edge_incident
    (Hs : StampedSubgraph G S) (C : (blockGraph Hs).ConnectedComponent) {w : C}
    {vH : Hs.sub.verts}
    (hvK : vH ∈ ((outsideBlockGraph Hs C).connectedComponentMk w.1).supp)
    (hvC : vH ∉ C.supp)
    {f : Sym2 V} (fH : Sym2 Hs.sub.verts)
    (hfH : fH ∈ Hs.sub.coe.edgeSet)
    (hmap : Sym2.map (fun x : Hs.sub.verts => (x : V)) fH = f)
    (hfvH : vH ∈ fH) :
    f ∈ exteriorEdgeSet Hs C w := by
  classical
  let B := outsideBlockGraph Hs C
  let K := B.connectedComponentMk w.1
  let a := fH.out.1
  let b := fH.out.2
  have hfH_eq : fH = s(a, b) := fH.out_eq.symm
  have hAdjH : Hs.sub.coe.Adj a b := by
    have hmem : s(a, b) ∈ Hs.sub.coe.edgeSet := by
      rw [← hfH_eq]
      exact hfH
    exact (SimpleGraph.mem_edgeSet (G := Hs.sub.coe)).mp hmem
  have hv_eq : vH = a ∨ vH = b := by
    have hmem : vH ∈ fH := hfvH
    rw [hfH_eq] at hmem
    exact Sym2.mem_iff.mp hmem
  have hnotBlock : fH ∉ blockEdgeSet Hs C := by
    intro hblock
    have hends := blockEdgeSet_endpoints_mem Hs C hblock
    have haC : a ∈ C.supp := by simpa [a] using hends.1
    have hbC : b ∈ C.supp := by simpa [b] using hends.2
    rcases hv_eq with h | h
    · exact hvC (by rw [h]; exact haC)
    · exact hvC (by rw [h]; exact hbC)
  have hBmem : fH ∈ B.edgeSet := by
    dsimp [B, outsideBlockGraph]
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨hfH, hnotBlock⟩
  have hAdjB : B.Adj a b := by
    have hmem : s(a, b) ∈ B.edgeSet := by
      rw [← hfH_eq]
      exact hBmem
    exact (SimpleGraph.mem_edgeSet (G := B)).mp hmem
  have hfinish (haK : a ∈ K.supp) (hbK : b ∈ K.supp) :
      f ∈ exteriorEdgeSet Hs C w := by
    have hAdjK : K.toSimpleGraph.Adj ⟨a, haK⟩ ⟨b, hbK⟩ :=
      (SimpleGraph.ConnectedComponent.toSimpleGraph_adj K haK hbK).mpr hAdjB
    have hmemK : s(⟨a, haK⟩, ⟨b, hbK⟩) ∈ K.toSimpleGraph.edgeSet :=
      (SimpleGraph.mem_edgeSet (G := K.toSimpleGraph)).mpr hAdjK
    have hmapK : Sym2.map (fun u : K => (u.1.1 : V)) s(⟨a, haK⟩, ⟨b, hbK⟩) = f := by
      rw [Sym2.map_mk]
      rw [← hmap, hfH_eq, Sym2.map_mk]
    have hmemExt : f ∈ exteriorEdgeSetOfComponent Hs C K :=
      ⟨s(⟨a, haK⟩, ⟨b, hbK⟩), hmemK, hmapK⟩
    simpa [K, exteriorEdgeSet] using hmemExt
  rcases hv_eq with h | h
  · have haK : a ∈ K.supp := by rwa [← h]
    have hbK : b ∈ K.supp := K.mem_supp_of_adj_mem_supp haK hAdjB
    exact hfinish haK hbK
  · have hbK : b ∈ K.supp := by rwa [← h]
    have haK : a ∈ K.supp := K.mem_supp_of_adj_mem_supp hbK hAdjB.symm
    exact hfinish haK hbK


lemma mem_chainCoord_of_unmarked_outside_vertex
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    {v : V} {vH : (H : StampedSubgraph G S).sub.verts} (hvH : (vH : V) = v)
    (hvC : vH ∉ C.supp)
    (hvM : v ∉ markSetV (H : StampedSubgraph G S) C M)
    {i : ChainIndex (C.toSimpleGraph) U}
    {e f : Sym2 V}
    (he : e ∈ (H : StampedSubgraph G S).sub.edgeSet)
    (hev : v ∈ e)
    (hcoorde : e ∈ chainCoordEdges (H : StampedSubgraph G S) C U i)
    (hf : f ∈ (H : StampedSubgraph G S).sub.edgeSet)
    (hfv : v ∈ f) :
    f ∈ chainCoordEdges (H : StampedSubgraph G S) C U i := by
  classical
  let Hs : StampedSubgraph G S := (H : StampedSubgraph G S)
  have he_notBlock : e ∉ blockChainEdgesV Hs C U i := by
    intro hblock
    obtain ⟨vC, hvCv⟩ := exists_block_vertex_of_mem_blockChainEdgesV Hs C U i hblock hev
    have hvH_eq : vH = vC.1 := Subtype.ext (hvH.trans hvCv.symm)
    have hvCsupp : vH ∈ C.supp := by
      rw [hvH_eq]
      exact vC.2
    exact hvC hvCsupp
  have heChainExt : e ∈ chainExteriorEdges Hs C U i := by
    rw [chainCoordEdges] at hcoorde
    rcases hcoorde with hblock | hchain
    · exact (he_notBlock hblock).elim
    · exact hchain
  rw [chainExteriorEdges, Set.mem_iUnion] at heChainExt
  rcases heChainExt with ⟨wInt, heExt⟩
  let wC : C := wInt.1
  have hwInterior : wC ∈ chainInteriorVertices (C.toSimpleGraph) U i := wInt.2
  obtain ⟨uH, huHv, huK⟩ :=
    exists_component_vertex_of_mem_exteriorEdgeSet Hs C heExt hev
  have huH_eq : uH = vH := Subtype.ext (huHv.trans hvH.symm)
  have hvK : vH ∈ ((outsideBlockGraph Hs C).connectedComponentMk wC.1).supp := by
    rw [← huH_eq]
    exact huK
  obtain ⟨fH, hfHmem, hfHmap⟩ := exists_preimage_edge Hs hf
  have hfv' : v ∈ Sym2.map (fun x : Hs.sub.verts => (x : V)) fH := by
    rw [hfHmap]
    exact hfv
  rw [Sym2.mem_map] at hfv'
  rcases hfv' with ⟨uHf, huHf_mem, huHf_eqv⟩
  have huHf_eq : uHf = vH := Subtype.ext (huHf_eqv.trans hvH.symm)
  have hvHf : vH ∈ fH := by
    rw [← huHf_eq]
    exact huHf_mem
  have hfExt : f ∈ exteriorEdgeSet Hs C wC :=
    mem_exteriorEdgeSet_of_outside_edge_incident Hs C hvK hvC fH hfHmem hfHmap hvHf
  have hfChainExt : f ∈ chainExteriorEdges Hs C U i := by
    rw [chainExteriorEdges, Set.mem_iUnion]
    exact ⟨⟨wC, hwInterior⟩, hfExt⟩
  rw [chainCoordEdges]
  exact Or.inr hfChainExt


lemma image_K_edgeSet_subset_blockChainEdgesV
    (Hs : StampedSubgraph G S) (C : (blockGraph Hs).ConnectedComponent)
    (U : Set C) (K : ((C.toSimpleGraph).induce U).ConnectedComponent) :
    Sym2.map (fun v : K => ((v.1.1 : C).1.1 : V)) '' K.toSimpleGraph.edgeSet ⊆
      blockChainEdgesV Hs C U (Sum.inl K) := by
  classical
  rintro e ⟨eK, heK, rfl⟩
  induction eK using Sym2.ind with
  | _ k l =>
      have hadjK : K.toSimpleGraph.Adj k l :=
        (SimpleGraph.mem_edgeSet (G := K.toSimpleGraph)).mp heK
      have hadjU : (C.toSimpleGraph.induce U).Adj k.1 l.1 :=
        (SimpleGraph.ConnectedComponent.toSimpleGraph_adj K k.2 l.2).mp hadjK
      have hadjC : C.toSimpleGraph.Adj k.1.1 l.1.1 := by
        simpa using hadjU
      let eC : Sym2 C := s(k.1.1, l.1.1)
      have heC : eC ∈ chainEdges (C.toSimpleGraph) U (Sum.inl K) := by
        rw [chainEdges]
        refine ⟨hadjC, ?_⟩
        left
        have hmem : eC.out.1 ∈ eC := Sym2.out_fst_mem eC
        have hmem' : eC.out.1 ∈ s(k.1.1, l.1.1) := by simpa [eC] using hmem
        rcases Sym2.mem_iff.mp hmem' with h | h
        · rw [h]
          exact ⟨k, rfl⟩
        · rw [h]
          exact ⟨l, rfl⟩
      refine ⟨eC, heC, ?_⟩
      simp [eC]

lemma exists_K_adj_of_component_vertices_ne
    {α : Type*} (G : SimpleGraph α) (U : Set α) (K : (G.induce U).ConnectedComponent)
    {s s' : α} (hs : s ∈ componentVertices G U K) (hs' : s' ∈ componentVertices G U K)
    (hne : s ≠ s') :
    ∃ k w : K, k.1.1 = s ∧ K.toSimpleGraph.Adj k w := by
  classical
  obtain ⟨k, hk⟩ := hs
  obtain ⟨k', hk'⟩ := hs'
  have hkk' : k ≠ k' := by
    intro h
    apply hne
    rw [← hk, ← hk', h]
  obtain ⟨p⟩ := K.connected_toSimpleGraph.preconnected k k'
  cases p with
  | nil => exact (hkk' rfl).elim
  | cons a p' => exact ⟨k, _, hk, a⟩


lemma chainCoordEdges_join_closed
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    {i : ChainIndex (C.toSimpleGraph) U}
    {e f : Sym2 V}
    (he : e ∈ chainCoordEdges (H : StampedSubgraph G S) C U i)
    (hf : f ∈ (H : StampedSubgraph G S).sub.edgeSet)
    (hjoin : edgeJoin (markSetV (H : StampedSubgraph G S) C M) e f) :
    f ∈ chainCoordEdges (H : StampedSubgraph G S) C U i := by
  classical
  obtain ⟨v, hvM, hve, hvf⟩ := hjoin
  let Hs : StampedSubgraph G S := (H : StampedSubgraph G S)
  have he_mem : e ∈ Hs.sub.edgeSet := by
    rw [chainCoordEdges] at he
    rcases he with hblock | hext
    · exact blockEdgeSetV_subset_H Hs C (blockChainEdgesV_subset Hs C U i hblock)
    · have h := chainExteriorEdges_subset_outside Hs C U i hext
      rw [blockEdgeSetV_union_outsideEdgeSetV Hs C]
      exact Or.inr h
  obtain ⟨_eH, vH, _heH, _hmapE, _hvHe, hvHv⟩ :=
    exists_preimage_edge_vertex Hs he_mem hve
  by_cases hvC : vH ∈ C.supp
  · let vC : C := ⟨vH, hvC⟩
    have hvC_val : (vC.1.1 : V) = v := hvHv
    obtain ⟨j, hvCj, hej⟩ :=
      mem_chainCoord_of_unmarked_block_vertex H C M U hU hvC_val hvM he_mem hve
    obtain ⟨k, hvCk, hfk⟩ :=
      mem_chainCoord_of_unmarked_block_vertex H C M U hU hvC_val hvM hf hvf
    have hkj : k = j := by
      by_contra hne
      have hdisj := chainInteriorVertices_disjoint (C.toSimpleGraph) U hne
      exact (Set.disjoint_left.mp hdisj) hvCk hvCj
    have hji : j = i := by
      by_contra hne
      have hdisj := chainCoordEdges_disjoint H C U hne
      exact (Set.disjoint_left.mp hdisj) hej he
    rw [hkj, hji] at hfk
    exact hfk
  · exact mem_chainCoord_of_unmarked_outside_vertex H C M U hU hvHv hvC hvM
      he_mem hve he hf hvf


/-- Cube-root gap at scale `g - 1`. -/
noncomputable def cubeGap1 (g : ℕ) : ℝ :=
  1 / (3 * (g : ℝ) - 3) - (1 - (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (1 / 3 : ℝ))

/-- Cube-root gap at scale `g - 2`. -/
noncomputable def cubeGap2 (g : ℕ) : ℝ :=
  2 / (3 * (g : ℝ) - 3) - (1 - (((g - 2 : ℕ) : ℝ) / (g : ℝ)) ^ (1 / 3 : ℝ))

lemma cubeGap1_pos (g : ℕ) (hg : 5 ≤ g) : 0 < cubeGap1 g := by
  have h := one_sub_cuberoot_lt_one g hg
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have heq : (((g - 1 : ℕ) : ℝ) / (g : ℝ)) = 1 - 1 / (g : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ g)]
    field_simp [hgR.ne']
    ring
  dsimp [cubeGap1]
  rw [heq]
  linarith

lemma cubeGap2_pos (g : ℕ) (hg : 5 ≤ g) : 0 < cubeGap2 g := by
  have h := one_sub_cuberoot_lt_two g hg
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have heq : (((g - 2 : ℕ) : ℝ) / (g : ℝ)) = 1 - 2 / (g : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ g)]
    field_simp [hgR.ne']
    ring
  dsimp [cubeGap2]
  rw [heq]
  linarith

lemma exists_uniform_cube_gap (R : ℕ) (hR : 5 ≤ R) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g, 5 ≤ g → g ≤ R → ε ≤ cubeGap1 g ∧ ε ≤ cubeGap2 g := by
  classical
  let s := Finset.Icc 5 R
  let f : ℕ → ℝ := fun g => min (cubeGap1 g) (cubeGap2 g)
  have hs : s.Nonempty := ⟨5, by rw [Finset.mem_Icc]; exact ⟨le_rfl, hR⟩⟩
  obtain ⟨g0, hg0, hmin⟩ := Finset.exists_min_image s f hs
  have hg05 : 5 ≤ g0 := (Finset.mem_Icc.mp hg0).1
  refine ⟨f g0, ?_, ?_⟩
  · dsimp [f]
    exact lt_min (cubeGap1_pos g0 hg05) (cubeGap2_pos g0 hg05)
  · intro g hg hgR
    have hgmem : g ∈ s := by rw [Finset.mem_Icc]; exact ⟨hg, hgR⟩
    have hle : f g0 ≤ f g := hmin g hgmem
    exact ⟨le_trans hle (min_le_left _ _), le_trans hle (min_le_right _ _)⟩

lemma one_add_two_x_div_three_le_cuberoot {x : ℝ}
    (hx_ge : (1 : ℝ) / 5 ≤ x) (hx_le : x ≤ 1) :
    (1 + 2 * x) / 3 ≤ x ^ (1 / 3 : ℝ) := by
  have hx_nonneg : 0 ≤ x := by linarith
  have hpoly : 8 * x ^ 3 + 12 * x ^ 2 - 21 * x + 1 ≤ 0 := by
    have hfact : 8 * x ^ 3 + 12 * x ^ 2 - 21 * x + 1 =
        (x - 1) * (8 * x ^ 2 + 20 * x - 1) := by ring
    rw [hfact]
    have hx1 : x - 1 ≤ 0 := by linarith
    have hquad : 0 ≤ 8 * x ^ 2 + 20 * x - 1 := by nlinarith [hx_ge]
    exact mul_nonpos_of_nonpos_of_nonneg hx1 hquad
  have hcube_le : (1 + 2 * x) ^ 3 ≤ 27 * x := by
    nlinarith [hpoly]
  have hb_cube : (3 * x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 27 * x := by
    rw [mul_pow]
    have hxpow : (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul hx_nonneg]
      norm_num
    rw [hxpow]
    norm_num
  have hcube_le_b : (1 + 2 * x) ^ 3 ≤ (3 * x ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [hb_cube]
    exact hcube_le
  have hle_3 : 1 + 2 * x ≤ 3 * x ^ (1 / 3 : ℝ) := by
    by_contra hnot
    have hlt : 3 * x ^ (1 / 3 : ℝ) < 1 + 2 * x := lt_of_not_ge hnot
    have hb : 0 ≤ 3 * x ^ (1 / 3 : ℝ) := by
      apply mul_nonneg (by norm_num)
      exact Real.rpow_nonneg hx_nonneg _
    have hpow : (3 * x ^ (1 / 3 : ℝ)) ^ 3 < (1 + 2 * x) ^ 3 :=
      pow_lt_pow_left₀ hlt hb (by norm_num : (3 : ℕ) ≠ 0)
    linarith [hcube_le_b, hpow]
  linarith

lemma df_div_le_scaled (g h d f : ℕ) (hg5 : 5 ≤ g) (hhg : h ≤ g) (hgh : g ≤ 5 * h)
    (hdf : d + f ≤ g + 2 * h - 3) :
    ((d + f : ℕ) : ℝ) / (3 * (g : ℝ) - 3) ≤
      (1 + 2 * ((h : ℝ) / (g : ℝ))) / 3 := by
  have hgRpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hgR5 : (5 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg5
  have hh_le_g : (h : ℝ) ≤ (g : ℝ) := by exact_mod_cast hhg
  have hden : (0 : ℝ) < 3 * (g : ℝ) - 3 := by nlinarith [hgR5]
  have hg1ne : (g : ℝ) - 1 ≠ 0 := by nlinarith [hgR5]
  have hdf_add : d + f + 3 ≤ g + 2 * h := by omega
  have hdfR : (d : ℝ) + (f : ℝ) ≤ (g : ℝ) + 2 * (h : ℝ) - 3 := by
    have hcast : ((d : ℝ) + (f : ℝ) + 3) ≤ (g : ℝ) + 2 * (h : ℝ) := by
      exact_mod_cast hdf_add
    linarith
  have hdfcast : ((d + f : ℕ) : ℝ) = (d : ℝ) + (f : ℝ) := by push_cast; ring
  have hbase : ((g : ℝ) + 2 * (h : ℝ) - 3) / (3 * (g : ℝ) - 3) ≤
      (1 + 2 * ((h : ℝ) / (g : ℝ))) / 3 := by
    have hden' : (0 : ℝ) < 3 * ((g : ℝ) - 1) := by nlinarith [hgR5]
    have hRHS : (1 + 2 * ((h : ℝ) / (g : ℝ))) / 3 =
        ((g : ℝ) + 2 * (h : ℝ)) / (3 * (g : ℝ)) := by
      field_simp [hgRpos.ne']
    rw [show (3 : ℝ) * (g : ℝ) - 3 = 3 * ((g : ℝ) - 1) by ring, hRHS]
    rw [div_le_div_iff₀ hden' (by positivity : (0 : ℝ) < 3 * (g : ℝ))]
    nlinarith [hh_le_g]
  have h1 : ((d : ℝ) + (f : ℝ)) / (3 * (g : ℝ) - 3) ≤
      ((g : ℝ) + 2 * (h : ℝ) - 3) / (3 * (g : ℝ) - 3) :=
    div_le_div_of_nonneg_right hdfR hden.le
  rw [hdfcast]
  linarith

lemma deletion_exponent_gap
    (φ : ℕ → ℝ) (K R g h d f : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hK : 1 ≤ K) (hg5 : 5 ≤ g) (hgR : g ≤ R)
    (hhK : K ≤ h) (hhg : h ≤ g) (hg5K : 5 * K ≤ g) (hgh : g ≤ 5 * h)
    (hφpos : ∀ j, K ≤ j → j ≤ R → 0 < φ j)
    (hscale : ∀ j k, K ≤ j → j ≤ k → k ≤ R →
      φ k / (k : ℝ) ^ (1 / 3 : ℝ) ≤ φ j / (j : ℝ) ^ (1 / 3 : ℝ))
    (hdf : d + f ≤ g + 2 * h - 3) (hfd : f ≤ d) (hd : 0 < d)
    (hε1 : ε ≤ cubeGap1 g) (hε2 : ε ≤ cubeGap2 g) :
    ((d - f : ℕ) : ℝ) * (1 - φ (g - 1) / φ g) +
        (f : ℝ) * (1 - φ (g - 2) / φ g) ≤
      φ h / φ g - ε := by
  have hKg : K ≤ g := by omega
  have hKg1 : K ≤ g - 1 := by omega
  have hKg2 : K ≤ g - 2 := by omega
  have hφg : 0 < φ g := hφpos g hKg hgR
  have hφg1 : 0 < φ (g - 1) := hφpos (g - 1) hKg1 (by omega)
  have hφg2 : 0 < φ (g - 2) := hφpos (g - 2) hKg2 (by omega)
  have hφh : 0 < φ h := hφpos h hhK (by omega)
  have hgRpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hratio1 : (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (1 / 3 : ℝ) ≤
      φ (g - 1) / φ g := by
    have hsc := hscale (g - 1) g hKg1 (by omega) hgR
    have h1 := rpow_div_of_scale φ hK hKg1 (by omega) hgR hφg1 hφg hsc
    rw [Real.div_rpow (by positivity) (by positivity)]
    exact h1
  have hratio2 : (((g - 2 : ℕ) : ℝ) / (g : ℝ)) ^ (1 / 3 : ℝ) ≤
      φ (g - 2) / φ g := by
    have hsc := hscale (g - 2) g hKg2 (by omega) hgR
    have h1 := rpow_div_of_scale φ hK hKg2 (by omega) hgR hφg2 hφg hsc
    rw [Real.div_rpow (by positivity) (by positivity)]
    exact h1
  have hbound1 : 1 - φ (g - 1) / φ g ≤ 1 / (3 * (g : ℝ) - 3) - ε := by
    have hle : 1 - φ (g - 1) / φ g ≤
        1 - (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (1 / 3 : ℝ) := by linarith
    have hgap : 1 - (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (1 / 3 : ℝ) =
        1 / (3 * (g : ℝ) - 3) - cubeGap1 g := by
      unfold cubeGap1
      ring
    linarith [hle, hgap, hε1]
  have hbound2 : 1 - φ (g - 2) / φ g ≤ 2 / (3 * (g : ℝ) - 3) - ε := by
    have hle : 1 - φ (g - 2) / φ g ≤
        1 - (((g - 2 : ℕ) : ℝ) / (g : ℝ)) ^ (1 / 3 : ℝ) := by linarith
    have hgap : 1 - (((g - 2 : ℕ) : ℝ) / (g : ℝ)) ^ (1 / 3 : ℝ) =
        2 / (3 * (g : ℝ) - 3) - cubeGap2 g := by
      unfold cubeGap2
      ring
    linarith [hle, hgap, hε2]
  let c1 : ℝ := ((d - f : ℕ) : ℝ)
  let c2 : ℝ := (f : ℝ)
  have hc1_nonneg : 0 ≤ c1 := by dsimp [c1]; positivity
  have hc2_nonneg : 0 ≤ c2 := by dsimp [c2]; positivity
  have hweighted : c1 * (1 - φ (g - 1) / φ g) + c2 * (1 - φ (g - 2) / φ g) ≤
      c1 * (1 / (3 * (g : ℝ) - 3) - ε) + c2 * (2 / (3 * (g : ℝ) - 3) - ε) := by
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left hbound1 hc1_nonneg
    · exact mul_le_mul_of_nonneg_left hbound2 hc2_nonneg
  have hsub : c1 * (1 / (3 * (g : ℝ) - 3) - ε) +
      c2 * (2 / (3 * (g : ℝ) - 3) - ε) =
      (c1 * (1 / (3 * (g : ℝ) - 3)) + c2 * (2 / (3 * (g : ℝ) - 3))) -
        ε * (c1 + c2) := by ring
  have hcsum : c1 + c2 = (d : ℝ) := by
    dsimp [c1, c2]
    rw [← Nat.cast_add, Nat.sub_add_cancel hfd]
  have hBsum : c1 * (1 / (3 * (g : ℝ) - 3)) + c2 * (2 / (3 * (g : ℝ) - 3)) =
      ((d + f : ℕ) : ℝ) / (3 * (g : ℝ) - 3) := by
    have hc12 : c1 + 2 * c2 = (d : ℝ) + (f : ℝ) := by
      calc
        c1 + 2 * c2 = (c1 + c2) + c2 := by ring
        _ = (d : ℝ) + (f : ℝ) := by simp [hcsum, c2]
    have hdfcast : ((d + f : ℕ) : ℝ) = (d : ℝ) + (f : ℝ) := by push_cast; ring
    have hg1ne : (g : ℝ) - 1 ≠ 0 := by
      have hgR5 : (5 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg5
      nlinarith [hgR5]
    rw [hdfcast]
    rw [show (3 : ℝ) * (g : ℝ) - 3 = 3 * ((g : ℝ) - 1) by ring]
    field_simp [hgRpos.ne', hg1ne]
    linarith [hc12]
  have hloss_df : c1 * (1 - φ (g - 1) / φ g) + c2 * (1 - φ (g - 2) / φ g) ≤
      ((d + f : ℕ) : ℝ) / (3 * (g : ℝ) - 3) - ε * (d : ℝ) := by
    rw [← hBsum, ← hcsum]
    linarith [hweighted, hsub]
  let x : ℝ := (h : ℝ) / (g : ℝ)
  have hx_le : x ≤ 1 := by
    dsimp [x]
    rw [div_le_one hgRpos]
    exact_mod_cast hhg
  have hx_ge : (1 : ℝ) / 5 ≤ x := by
    dsimp [x]
    rw [le_div_iff₀ hgRpos]
    have : (g : ℝ) ≤ 5 * (h : ℝ) := by exact_mod_cast hgh
    linarith
  have hcubic := one_add_two_x_div_three_le_cuberoot hx_ge hx_le
  have hscaled := df_div_le_scaled g h d f hg5 hhg hgh hdf
  have hratio_h : ((h : ℝ) / (g : ℝ)) ^ (1 / 3 : ℝ) ≤ φ h / φ g := by
    have hsc := hscale h g hhK hhg hgR
    have h1 := rpow_div_of_scale φ hK hhK hhg hgR hφh hφg hsc
    rw [Real.div_rpow (by positivity) (by positivity)]
    exact h1
  have hεd : ε ≤ ε * (d : ℝ) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have := mul_le_mul_of_nonneg_left hd1 hε
    simpa using this
  calc
    ((d - f : ℕ) : ℝ) * (1 - φ (g - 1) / φ g) +
        (f : ℝ) * (1 - φ (g - 2) / φ g)
        = c1 * (1 - φ (g - 1) / φ g) + c2 * (1 - φ (g - 2) / φ g) := by
          simp [c1, c2]
    _ ≤ ((d + f : ℕ) : ℝ) / (3 * (g : ℝ) - 3) - ε * (d : ℝ) := hloss_df
    _ ≤ (1 + 2 * x) / 3 - ε * (d : ℝ) := by
          dsimp [x]
          linarith [hscaled]
    _ ≤ x ^ (1 / 3 : ℝ) - ε * (d : ℝ) := by linarith [hcubic]
    _ ≤ φ h / φ g - ε * (d : ℝ) := by
          dsimp [x]
          linarith [hratio_h]
    _ ≤ φ h / φ g - ε := by linarith [hεd]

lemma option_slot_mass_lower
    (φ : ℕ → ℝ) (K R g h d f : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hK : 1 ≤ K) (hg5 : 5 ≤ g) (hgR : g ≤ R)
    (hhK : K ≤ h) (hhg : h ≤ g) (hg5K : 5 * K ≤ g) (hgh : g ≤ 5 * h)
    (hφpos : ∀ j, K ≤ j → j ≤ R → 0 < φ j)
    (hscale : ∀ j k, K ≤ j → j ≤ k → k ≤ R →
      φ k / (k : ℝ) ^ (1 / 3 : ℝ) ≤ φ j / (j : ℝ) ^ (1 / 3 : ℝ))
    (hdf : d + f ≤ g + 2 * h - 3) (hfd : f ≤ d) (hd : 0 < d)
    (hε1 : ε ≤ cubeGap1 g) (hε2 : ε ≤ cubeGap2 g) :
    φ h + ((d - f : ℕ) : ℝ) * φ (g - 1) + (f : ℝ) * φ (g - 2) ≥
      ((d : ℝ) + ε) * φ g := by
  have hloss := deletion_exponent_gap φ K R g h d f ε hε hK hg5 hgR hhK hhg hg5K hgh
    hφpos hscale hdf hfd hd hε1 hε2
  have hφg : 0 < φ g := hφpos g (by omega) hgR
  set c1 : ℝ := ((d - f : ℕ) : ℝ)
  set c2 : ℝ := (f : ℝ)
  have hden : φ g ≠ 0 := ne_of_gt hφg
  have hmul := mul_le_mul_of_nonneg_right hloss hφg.le
  have hL : (c1 * (1 - φ (g - 1) / φ g) + c2 * (1 - φ (g - 2) / φ g)) * φ g =
      c1 * (φ g - φ (g - 1)) + c2 * (φ g - φ (g - 2)) := by
    field_simp [hden]
  have hRhs : (φ h / φ g - ε) * φ g = φ h - ε * φ g := by
    field_simp [hden]
  have hkey : c1 * (φ g - φ (g - 1)) + c2 * (φ g - φ (g - 2)) ≤ φ h - ε * φ g := by
    rw [← hL, ← hRhs]
    simpa [c1, c2] using hmul
  have hcsum : c1 + c2 = (d : ℝ) := by
    dsimp [c1, c2]
    rw [← Nat.cast_add, Nat.sub_add_cancel hfd]
  have : ((d : ℝ) + ε) * φ g ≤
      φ h + c1 * φ (g - 1) + c2 * φ (g - 2) := by
    have hS : φ h + (c1 + c2) * φ g - (φ h - ε * φ g) =
        ((d : ℝ) + ε) * φ g := by
      rw [hcsum]
      ring
    have hdrop : φ h + (c1 + c2) * φ g -
        (c1 * (φ g - φ (g - 1)) + c2 * (φ g - φ (g - 2))) ≤
        φ h + c1 * φ (g - 1) + c2 * φ (g - 2) := by ring_nf; linarith
    have hcmp : φ h + (c1 + c2) * φ g - (φ h - ε * φ g) ≤
        φ h + (c1 + c2) * φ g -
          (c1 * (φ g - φ (g - 1)) + c2 * (φ g - φ (g - 2))) := by
      linarith [hkey]
    linarith [hS, hdrop, hcmp]
  simpa [c1, c2] using this

lemma equal_slot_mass_lower
    (φ : ℕ → ℝ) (K R g d f : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hK : 1 ≤ K) (hg5 : 5 ≤ g) (hgR : g ≤ R)
    (hg5K : 5 * K ≤ g) (hgh : g ≤ 5 * g)
    (hφpos : ∀ j, K ≤ j → j ≤ R → 0 < φ j)
    (hscale : ∀ j k, K ≤ j → j ≤ k → k ≤ R →
      φ k / (k : ℝ) ^ (1 / 3 : ℝ) ≤ φ j / (j : ℝ) ^ (1 / 3 : ℝ))
    (hdf : d + f ≤ g + 2 * g - 3) (hfd : f ≤ d) (hd : 0 < d)
    (hε1 : ε ≤ cubeGap1 g) (hε2 : ε ≤ cubeGap2 g) :
    ((d - f : ℕ) : ℝ) * φ (g - 1) + (f : ℝ) * φ (g - 2) ≥
      (((d - 1 : ℕ) : ℝ) + ε) * φ g := by
  have hhg : g ≤ g := le_rfl
  have hhK : K ≤ g := by omega
  have hloss := deletion_exponent_gap φ K R g g d f ε hε hK hg5 hgR hhK hhg hg5K hgh
    hφpos hscale hdf hfd hd hε1 hε2
  have hφg : 0 < φ g := hφpos g (by omega) hgR
  set c1 : ℝ := ((d - f : ℕ) : ℝ)
  set c2 : ℝ := (f : ℝ)
  have hden : φ g ≠ 0 := ne_of_gt hφg
  have hL : (c1 * (1 - φ (g - 1) / φ g) + c2 * (1 - φ (g - 2) / φ g)) * φ g =
      c1 * (φ g - φ (g - 1)) + c2 * (φ g - φ (g - 2)) := by
    field_simp [hden]
  have hRhs : (φ g / φ g - ε) * φ g = φ g - ε * φ g := by
    field_simp [hden]
  have hkey : c1 * (φ g - φ (g - 1)) + c2 * (φ g - φ (g - 2)) ≤ φ g - ε * φ g := by
    have hloss' : c1 * (1 - φ (g - 1) / φ g) + c2 * (1 - φ (g - 2) / φ g) ≤
        φ g / φ g - ε := by simpa [c1, c2] using hloss
    have hmul' := mul_le_mul_of_nonneg_right hloss' hφg.le
    rw [hL, hRhs] at hmul'
    exact hmul'
  have hcsum : c1 + c2 = (d : ℝ) := by
    dsimp [c1, c2]
    rw [← Nat.cast_add, Nat.sub_add_cancel hfd]
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    norm_num
  have : ((d : ℝ) - 1 + ε) * φ g ≤ c1 * φ (g - 1) + c2 * φ (g - 2) := by
    have hS : (c1 + c2) * φ g - (φ g - ε * φ g) = ((d : ℝ) - 1 + ε) * φ g := by
      rw [hcsum]
      ring
    have hdrop : (c1 + c2) * φ g -
        (c1 * (φ g - φ (g - 1)) + c2 * (φ g - φ (g - 2))) =
        c1 * φ (g - 1) + c2 * φ (g - 2) := by ring
    have hcmp : (c1 + c2) * φ g - (φ g - ε * φ g) ≤
        (c1 + c2) * φ g - (c1 * (φ g - φ (g - 1)) + c2 * (φ g - φ (g - 2))) := by
      linarith [hkey]
    linarith [hS, hdrop, hcmp]
  rw [← hd1] at this
  simpa [c1, c2] using this

lemma real_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hfa : f a ≤ 1 := h1 a (Finset.mem_insert_self _ _)
      have h0s : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      have h1s : ∀ i ∈ s, f i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
      have hprod0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg h0s
      calc
        f a * ∏ i ∈ s, f i ≤ 1 * ∏ i ∈ s, f i :=
          mul_le_mul_of_nonneg_right hfa hprod0
        _ = ∏ i ∈ s, f i := by rw [one_mul]
        _ ≤ 1 := ih h0s h1s

lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self _ _)
      have hle : f a ≤ g a := h a (Finset.mem_insert_self _ _)
      have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hgs : ∀ i ∈ s, f i ≤ g i := fun i hi => h i (Finset.mem_insert_of_mem hi)
      have ih' := ih hfs hgs
      have hprod0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
      have hga : 0 ≤ g a := le_trans hfa hle
      exact mul_le_mul hle ih' hprod0 hga

lemma weight_le_rankSum
    (F : Finset (Sym2 V)) (W : ConnStampedSubgraph G S → ℝ) (hW : ∀ H, 0 ≤ W H)
    (H : ConnStampedSubgraph G S) :
    W H ≤ rankSum F W (stampedRank F (H : StampedSubgraph G S)) := by
  classical
  have hterm : ∀ H' : ConnStampedSubgraph G S,
      0 ≤ (if stampedRank F (H' : StampedSubgraph G S) =
        stampedRank F (H : StampedSubgraph G S) then W H' else 0) := by
    intro H'
    split_ifs
    · exact hW H'
    · exact le_rfl
  have hself : W H =
      (if stampedRank F (H : StampedSubgraph G S) =
        stampedRank F (H : StampedSubgraph G S) then W H else 0) := by simp
  rw [hself, rankSum]
  exact Finset.single_le_sum (fun H' _ => hterm H') (Finset.mem_univ H)

lemma exactCover_weight_pow_le_prod
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ConnStampedSubgraph G S) (J : ι → ConnStampedSubgraph G S)
    (X : ι → Set (Sym2 V)) (p : ℕ) (hp : 1 ≤ p)
    (hcard : Fintype.card ι = p + 1)
    (hJ : IsExactCover H p J)
    (hJedge : ∀ i, (J i : StampedSubgraph G S).sub.edgeSet =
        (H : StampedSubgraph G S).sub.edgeSet \ X i)
    (hXsub : ∀ i, X i ⊆ (H : StampedSubgraph G S).sub.edgeSet)
    (hXdisj : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hXcover : Set.iUnion X = (H : StampedSubgraph G S).sub.edgeSet)
    (lam0 : ℝ) (hlam0 : 0 ≤ lam0)
    (W : ConnStampedSubgraph G S → ℝ) (hW : ∀ H, 0 ≤ W H)
    (hQ : SatisfiesExactCover (penalizedWeight lam0 W)) :
    (W H) ^ p ≤ ∏ i, W (J i) := by
  refine le_trans (exactCover_weighted_pow_le H J X p hp hcard hJ hJedge hXsub hXdisj hXcover
    lam0 hlam0 W hW hQ) ?_
  rw [Finset.prod_mul_distrib]
  have hexp : ∏ i, Real.exp (-(lam0 * (edgeCount (J i : StampedSubgraph G S) : ℝ) / (p : ℝ))) ≤ 1 := by
    apply real_prod_le_one
    · intro i _
      exact (Real.exp_pos _).le
    · intro i _
      rw [Real.exp_le_one_iff]
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hnum : 0 ≤ lam0 * (edgeCount (J i : StampedSubgraph G S) : ℝ) :=
        mul_nonneg hlam0 (by positivity)
      have hdiv : 0 ≤ lam0 * (edgeCount (J i : StampedSubgraph G S) : ℝ) / (p : ℝ) :=
        div_nonneg hnum hp0.le
      linarith
  have hWprod : 0 ≤ ∏ i, W (J i) := Finset.prod_nonneg (fun i _ => hW _)
  exact le_trans (mul_le_mul_of_nonneg_right hexp hWprod) (by simp)

lemma le_exp_of_pow_le_exp {w A B : ℝ} {p : ℕ}
    (hw : 0 ≤ w) (hp : 0 < p)
    (hpow : w ^ p ≤ Real.exp (-A))
    (hAB : (p : ℝ) * B ≤ A) :
    w ≤ Real.exp (-B) := by
  have hp0 : p ≠ 0 := by omega
  have hA' : w ^ p ≤ (Real.exp (-B)) ^ p := by
    rw [← Real.exp_natCast_mul p (-B)]
    refine le_trans hpow (Real.exp_le_exp.mpr ?_)
    have hneg : (p : ℝ) * (-B) = -((p : ℝ) * B) := by ring
    linarith [hneg, hAB]
  exact (pow_le_pow_iff_left₀ hw (Real.exp_pos (-B)).le hp0).mp hA'

lemma rankSum_nat_pow_le_exp
    (F : Finset (Sym2 V)) {W : ConnStampedSubgraph G S → ℝ} (hW : ∀ H, 0 ≤ W H)
    {φ : ℕ → ℝ} {K g j n : ℕ}
    (hZ : ∀ j, K ≤ j → j < g → rankSum F W j ≤ Real.exp (-φ j))
    (hn : n = 0 ∨ K ≤ j ∧ j < g) :
    rankSum F W j ^ n ≤ Real.exp (-((n : ℝ) * φ j)) := by
  classical
  rcases hn with rfl | ⟨hjK, hjg⟩
  · simp [Real.exp_zero]
  · have hle := hZ j hjK hjg
    have hpow := pow_le_pow_left₀ (rankSum_nonneg F hW j) hle n
    rw [← Real.exp_natCast_mul n (-φ j)] at hpow
    have hneg : (n : ℝ) * (-φ j) = -((n : ℝ) * φ j) := by ring
    rw [hneg] at hpow
    exact hpow

lemma rate_absorb (p : ℕ) (ε R φ : ℝ) (hε : 0 ≤ ε) (hR : 0 < R)
    (hple : (p : ℝ) ≤ R) (hφ : 0 ≤ φ) :
    (p : ℝ) * ((1 + ε / R) * φ) ≤ ((p : ℝ) + ε) * φ := by
  have hstep : (p : ℝ) * (ε / R) ≤ ε := by
    have hdiv : (p : ℝ) * (ε / R) = ((p : ℝ) * ε) / R := by
      field_simp [hR.ne']
    rw [hdiv, div_le_iff₀ hR]
    nlinarith [mul_le_mul_of_nonneg_right hple hε]
  nlinarith

lemma rankSum_eq_small_add_large
    (F : Finset (Sym2 V)) (W : ConnStampedSubgraph G S → ℝ) (g : ℕ) :
    rankSum F W g =
      (∑ H : ConnStampedSubgraph G S, if HasSmallBlocks F H g then W H else 0) +
      (∑ H : ConnStampedSubgraph G S,
        if stampedRank F (H : StampedSubgraph G S) = g ∧ ¬ HasSmallBlocks F H g then
          W H else 0) := by
  classical
  rw [rankSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro H _
  by_cases hs : HasSmallBlocks F H g
  · have hg : stampedRank F (H : StampedSubgraph G S) = g := hs.1
    have hnot : ¬ (stampedRank F (H : StampedSubgraph G S) = g ∧ ¬ HasSmallBlocks F H g) :=
      fun h => h.2 hs
    rw [if_pos hg, if_pos hs, if_neg hnot]
    exact (add_zero _).symm
  · by_cases hg : stampedRank F (H : StampedSubgraph G S) = g
    · rw [if_pos hg, if_neg hs, if_pos ⟨hg, hs⟩]
      exact (zero_add _).symm
    · have hnot : ¬ (stampedRank F (H : StampedSubgraph G S) = g ∧ ¬ HasSmallBlocks F H g) :=
        fun h => hg h.1
      rw [if_neg hg, if_neg hs, if_neg hnot]
      exact (zero_add (0 : ℝ)).symm

lemma chain_count_parameters
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S) (g : ℕ)
    (hg : stampedRank F (H : StampedSubgraph G S) = g)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (hMsub : blockBasicMarks F H C ⊆ M) (hMcard : 2 ≤ M.card)
    (hMmax : M.card ≤ max 2 (blockBasicMarks F H C).card)
    (hGconn : C.toSimpleGraph.Connected)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (hpos : 0 < blockRank F (H : StampedSubgraph G S) C)
    (hg5 : 5 ≤ g) :
    2 ≤ Nat.card (ChainIndex (C.toSimpleGraph) U) ∧
      blockDistinguished F (H : StampedSubgraph G S) C ≤
        Nat.card (ChainIndex (C.toSimpleGraph) U) ∧
      Nat.card (ChainIndex (C.toSimpleGraph) U) +
          blockDistinguished F (H : StampedSubgraph G S) C ≤
        g + 2 * blockRank F (H : StampedSubgraph G S) C - 3 := by
  let d := Nat.card (ChainIndex (C.toSimpleGraph) U)
  let f := blockDistinguished F (H : StampedSubgraph G S) C
  let h := blockRank F (H : StampedSubgraph G S) C
  change 2 ≤ d ∧ f ≤ d ∧ d + f ≤ g + 2 * h - 3
  have hhg5 : 5 ≤ stampedRank F (H : StampedSubgraph G S) := by simpa [hg] using hg5
  have hd2 : 2 ≤ d := by
    simpa [d] using two_le_natCard_chainIndex (H : StampedSubgraph G S) C M U hU
      hMcard hGconn hdeg hEdge
  have hMnonempty : M.Nonempty := Finset.card_pos.mp (by omega : 0 < M.card)
  have hr1 : 1 ≤ C.toSimpleGraph.edgeSet.ncard + 1 - Nat.card C :=
    one_le_blockCycleRank (H : StampedSubgraph G S) C hEdge
  have hd_eq : d = M.card + (C.toSimpleGraph.edgeSet.ncard + 1 - Nat.card C) - 1 := by
    simpa [d] using natCard_chainIndex_eq_marks_add_cycleRank_sub_one
      (C.toSimpleGraph) M U hU hMnonempty hGconn hdeg hr1
  have hMle := blockMarks_card_le F H C hpos hhg5 M hMsub hMcard hMmax
  have hh : h = (C.toSimpleGraph.edgeSet.ncard + 1 - Nat.card C) + f := by
    simp [h, f, blockRank]
  have hdf : d + f ≤ g + 2 * h - 3 := by
    have hst : stampedRank F (H : StampedSubgraph G S) = g := hg
    omega
  have hfd : f ≤ d := by
    have hcard := distinguishedChainFinset_card F H C M U hU hMsub
    have hle : (distinguishedChainFinset F H C U).card ≤
        Fintype.card (ChainIndex (C.toSimpleGraph) U) := Finset.card_le_univ _
    have hdcard : Fintype.card (ChainIndex (C.toSimpleGraph) U) = d := by
      simpa [d] using (Nat.card_eq_fintype_card (α := ChainIndex (C.toSimpleGraph) U)).symm
    omega
  exact ⟨hd2, hfd, hdf⟩

set_option maxHeartbeats 1600000 in
lemma option_deletion_weight_le
    (F : Finset (Sym2 V))
    (W : ConnStampedSubgraph G S → ℝ) (hW : ∀ H, 0 ≤ W H)
    (lam0 : ℝ) (hlam0 : 0 ≤ lam0)
    (hQ : SatisfiesExactCover (penalizedWeight (G := G) (S := S) lam0 W))
    (R K g : ℕ) (hK : 1 ≤ K) (hg5K : 5 * K ≤ g) (hgR : g ≤ R)
    (φ : ℕ → ℝ)
    (hφpos : ∀ j, K ≤ j → j ≤ R → 0 < φ j)
    (hscale : ∀ j k, K ≤ j → j ≤ k → k ≤ R →
      φ k / (k : ℝ) ^ (1 / 3 : ℝ) ≤ φ j / (j : ℝ) ^ (1 / 3 : ℝ))
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ cubeGap1 g) (hε2 : ε ≤ cubeGap2 g)
    (hZ : ∀ j, K ≤ j → j < g → rankSum F W j ≤ Real.exp (-φ j))
    (H : ConnStampedSubgraph G S)
    (hg : stampedRank F (H : StampedSubgraph G S) = g)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (hMsub : blockBasicMarks F H C ⊆ M) (hMcard : 2 ≤ M.card)
    (hMmax : M.card ≤ max 2 (blockBasicMarks F H C).card)
    (hpos : 0 < blockRank F (H : StampedSubgraph G S) C)
    (hge : (g : ℝ) / 5 ≤ (blockRank F (H : StampedSubgraph G S) C : ℝ))
    (hlt : blockRank F (H : StampedSubgraph G S) C < g) :
    W H ≤ Real.exp (-(1 + ε / (3 * (R : ℝ))) * φ g) := by
  classical
  have hg5 : 5 ≤ g := by omega
  have hEdge := block_edgeSet_nonempty_of_blockRank_pos F (H : StampedSubgraph G S) C hpos
  have hGconn : C.toSimpleGraph.Connected :=
    SimpleGraph.ConnectedComponent.connected_toSimpleGraph C
  have hnoBridge := blockComponent_no_bridge (H : StampedSubgraph G S) C
  have hHigh : blockHighDegreeVertices (H : StampedSubgraph G S) C ⊆ M := by
    intro v hv
    apply hMsub
    have hbasic : blockBasicMarks F H C =
        (blockHighDegreeVertices (H : StampedSubgraph G S) C ∪
          blockDistinguishedEndpoints F (H : StampedSubgraph G S) C) ∪
          positiveExteriorVertices F H C := by rfl
    rw [hbasic]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  have hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2 :=
    fun v hv => block_unmarked_degree_eq_two (H : StampedSubgraph G S) C M hEdge hHigh hv
  let U : Set C := {x | x ∉ M}
  have hU : U = {x | x ∉ M} := rfl
  let d : ℕ := Nat.card (ChainIndex (C.toSimpleGraph) U)
  let f : ℕ := blockDistinguished F (H : StampedSubgraph G S) C
  let h : ℕ := blockRank F (H : StampedSubgraph G S) C
  have hparams := chain_count_parameters F H g hg C M U hU hMsub hMcard hMmax
    hGconn hdeg hEdge hpos hg5
  have hd2 : 2 ≤ d := hparams.1
  have hfd : f ≤ d := hparams.2.1
  have hdf : d + f ≤ g + 2 * h - 3 := hparams.2.2
  have hdpos : 0 < d := by omega
  have hhlt : h < g := hlt
  have hhK : K ≤ h := by
    have hdiv : (K : ℝ) ≤ (g : ℝ) / 5 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5), mul_comm]
      exact_mod_cast hg5K
    have hhge : (g : ℝ) / 5 ≤ (h : ℝ) := hge
    exact Nat.cast_le.mp (le_trans hdiv hhge)
  have hhg_le : h ≤ g := le_of_lt hhlt
  have hgh : g ≤ 5 * h := by
    have hhge : (g : ℝ) / 5 ≤ (h : ℝ) := hge
    have : (g : ℝ) ≤ 5 * (h : ℝ) := by
      have hmul := (div_le_iff₀ (by norm_num : (0 : ℝ) < 5)).mp hhge
      linarith
    exact_mod_cast this
  have hS := option_slot_mass_lower φ K R g h d f ε hε hK hg5 hgR hhK hhg_le hg5K hgh
    hφpos hscale hdf hfd hdpos hε1 hε2
  let J := largeBlockJConn H C M U hU hMcard hGconn hnoBridge hdeg hEdge
  let X := largeBlockCoordEdges (H : StampedSubgraph G S) C M U
  have hp : 1 ≤ d := by omega
  have hcard : Fintype.card (Option (ChainIndex (C.toSimpleGraph) U)) = d + 1 := by
    rw [Fintype.card_option]
    congr 1
    exact (Nat.card_eq_fintype_card (α := ChainIndex (C.toSimpleGraph) U)).symm
  have hJ := largeBlockJConn_exactCover F H C M U hU hMcard hGconn hnoBridge hdeg hEdge hMsub
    (by rw [hg]; exact hlt)
  have hJedge : ∀ i, (J i : StampedSubgraph G S).sub.edgeSet =
      (H : StampedSubgraph G S).sub.edgeSet \ X i := by
    intro i
    change (largeBlockJ (H : StampedSubgraph G S) C M U i).sub.edgeSet =
      (H : StampedSubgraph G S).sub.edgeSet \ X i
    exact largeBlockJ_edgeSet (H : StampedSubgraph G S) C M U i
  have hXsub : ∀ i, X i ⊆ (H : StampedSubgraph G S).sub.edgeSet := by
    intro i e he
    have hcov := largeBlockCoordEdges_iUnion H C M U hU
    rw [← hcov]
    exact Set.mem_iUnion.mpr ⟨i, he⟩
  have hXdisj := largeBlockCoordEdges_disjoint H C M U hU
  have hXcover := largeBlockCoordEdges_iUnion H C M U hU
  have hpow := exactCover_weight_pow_le_prod H J X d hp hcard hJ hJedge hXsub hXdisj hXcover
    lam0 hlam0 W hW hQ
  have hprodW : (∏ i, W (J i)) ≤
      ∏ i, rankSum F W (stampedRank F (largeBlockJ (H : StampedSubgraph G S) C M U i)) := by
    apply real_prod_le_prod
    · intro i _
      exact hW _
    · intro i _
      have hst : stampedRank F (J i : StampedSubgraph G S) =
          stampedRank F (largeBlockJ (H : StampedSubgraph G S) C M U i) := by
        change stampedRank F (largeBlockJ (H : StampedSubgraph G S) C M U i) = _
        rfl
      rw [← hst]
      exact weight_le_rankSum F W hW (J i)
  have hclosed := largeBlock_option_prod_rankSum F H C M U hU hMcard hGconn hnoBridge hdeg hEdge
    hMsub W g hg
  have hKg1 : K ≤ g - 1 := by omega
  have hKg2 : K ≤ g - 2 := by omega
  have hZ1 := rankSum_nat_pow_le_exp F hW hZ (j := g - 1) (n := d - f)
    (Or.inr ⟨hKg1, by omega⟩)
  have hZ2 := rankSum_nat_pow_le_exp F hW hZ (j := g - 2) (n := f)
    (Or.inr ⟨hKg2, by omega⟩)
  have hZh : rankSum F W h ≤ Real.exp (-φ h) := hZ h hhK hhlt
  have hnonneg1 : 0 ≤ rankSum F W (g - 1) ^ (d - f) :=
    pow_nonneg (rankSum_nonneg F hW _) _
  have hnonneg2 : 0 ≤ rankSum F W (g - 2) ^ f :=
    pow_nonneg (rankSum_nonneg F hW _) _
  have hZprod : rankSum F W h * rankSum F W (g - 1) ^ (d - f) *
      rankSum F W (g - 2) ^ f ≤
      Real.exp (-(φ h + ((d - f : ℕ) : ℝ) * φ (g - 1) + (f : ℝ) * φ (g - 2))) := by
    have hmul := mul_le_mul hZh hZ1 hnonneg1 (Real.exp_pos _).le
    have hmul2 := mul_le_mul hmul hZ2 hnonneg2
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    refine le_trans hmul2 ?_
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only []
  have hle_prod : (W H) ^ d ≤
      ∏ i, rankSum F W (stampedRank F (largeBlockJ (H : StampedSubgraph G S) C M U i)) :=
    le_trans hpow hprodW
  have hclosed_use : (W H) ^ d ≤
      rankSum F W h * rankSum F W (g - 1) ^
        (Nat.card (ChainIndex (C.toSimpleGraph) U) - f) *
      rankSum F W (g - 2) ^ f := by
    exact le_trans hle_prod (le_of_eq hclosed)
  have hrewrite : rankSum F W h * rankSum F W (g - 1) ^
        (Nat.card (ChainIndex (C.toSimpleGraph) U) - f) *
      rankSum F W (g - 2) ^ f =
      rankSum F W h * rankSum F W (g - 1) ^ (d - f) *
        rankSum F W (g - 2) ^ f := by
    have hdcard : Nat.card (ChainIndex (C.toSimpleGraph) U) = d := rfl
    rw [hdcard]
  have hWpow_bound : (W H) ^ d ≤ Real.exp (-(((d : ℝ) + ε) * φ g)) := by
    refine le_trans hclosed_use ?_
    refine le_trans (le_of_eq hrewrite) ?_
    refine le_trans hZprod ?_
    apply Real.exp_le_exp.mpr
    exact neg_le_neg hS
  have hdle : d ≤ 3 * R :=
    largeBlock_chainCount_le F H C M U hU hMcard hGconn hdeg hEdge hMsub hpos
      (by rw [hg]; exact hg5) hMmax R (by rw [hg]; exact hgR)
  have hRpos : (0 : ℝ) < 3 * (R : ℝ) := by
    have hR0 : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    exact mul_pos (by norm_num : (0 : ℝ) < 3) hR0
  have hdleR : (d : ℝ) ≤ 3 * (R : ℝ) := by
    have hcast : (d : ℝ) ≤ ((3 * R : ℕ) : ℝ) := Nat.cast_le.mpr hdle
    rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
    exact hcast
  have hAB := rate_absorb d ε (3 * (R : ℝ)) (φ g) hε hRpos hdleR
    (hφpos g (by omega) hgR).le
  have hroot : W H ≤ Real.exp (-((1 + ε / (3 * (R : ℝ))) * φ g)) := by
    have hpow_le : (W H) ^ d ≤
        (Real.exp (-((1 + ε / (3 * (R : ℝ))) * φ g))) ^ d := by
      rw [← Real.exp_natCast_mul]
      refine le_trans hWpow_bound (Real.exp_le_exp.mpr ?_)
      have hneg : (d : ℝ) * (-((1 + ε / (3 * (R : ℝ))) * φ g)) =
          -((d : ℝ) * ((1 + ε / (3 * (R : ℝ))) * φ g)) := by ring
      linarith only [hAB, hneg]
    exact (pow_le_pow_iff_left₀ (hW H) (Real.exp_pos _).le (by omega : d ≠ 0)).mp hpow_le
  have hexp : -((1 + ε / (3 * (R : ℝ))) * φ g) =
      -(1 + ε / (3 * (R : ℝ))) * φ g := by ring
  rw [← hexp]
  exact hroot

set_option maxHeartbeats 1600000 in
lemma equal_deletion_weight_le
    (F : Finset (Sym2 V))
    (W : ConnStampedSubgraph G S → ℝ) (hW : ∀ H, 0 ≤ W H)
    (lam0 : ℝ) (hlam0 : 0 ≤ lam0)
    (hQ : SatisfiesExactCover (penalizedWeight (G := G) (S := S) lam0 W))
    (R K g : ℕ) (hK : 1 ≤ K) (hg5K : 5 * K ≤ g) (hgR : g ≤ R)
    (φ : ℕ → ℝ)
    (hφpos : ∀ j, K ≤ j → j ≤ R → 0 < φ j)
    (hscale : ∀ j k, K ≤ j → j ≤ k → k ≤ R →
      φ k / (k : ℝ) ^ (1 / 3 : ℝ) ≤ φ j / (j : ℝ) ^ (1 / 3 : ℝ))
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ cubeGap1 g) (hε2 : ε ≤ cubeGap2 g)
    (hZ : ∀ j, K ≤ j → j < g → rankSum F W j ≤ Real.exp (-φ j))
    (H : ConnStampedSubgraph G S)
    (hg : stampedRank F (H : StampedSubgraph G S) = g)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (hMsub : blockBasicMarks F H C ⊆ M) (hMcard : 2 ≤ M.card)
    (hMmax : M.card ≤ max 2 (blockBasicMarks F H C).card)
    (hpos : 0 < blockRank F (H : StampedSubgraph G S) C)
    (hge : (g : ℝ) / 5 ≤ (blockRank F (H : StampedSubgraph G S) C : ℝ))
    (heq : blockRank F (H : StampedSubgraph G S) C = g) :
    W H ≤ Real.exp (-(1 + ε / (3 * (R : ℝ))) * φ g) := by
  classical
  have hg5 : 5 ≤ g := by omega
  have hEdge := block_edgeSet_nonempty_of_blockRank_pos F (H : StampedSubgraph G S) C hpos
  have hGconn : C.toSimpleGraph.Connected :=
    SimpleGraph.ConnectedComponent.connected_toSimpleGraph C
  have hnoBridge := blockComponent_no_bridge (H : StampedSubgraph G S) C
  have hHigh : blockHighDegreeVertices (H : StampedSubgraph G S) C ⊆ M := by
    intro v hv
    apply hMsub
    have hbasic : blockBasicMarks F H C =
        (blockHighDegreeVertices (H : StampedSubgraph G S) C ∪
          blockDistinguishedEndpoints F (H : StampedSubgraph G S) C) ∪
          positiveExteriorVertices F H C := by rfl
    rw [hbasic]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  have hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2 :=
    fun v hv => block_unmarked_degree_eq_two (H : StampedSubgraph G S) C M hEdge hHigh hv
  let U : Set C := {x | x ∉ M}
  have hU : U = {x | x ∉ M} := rfl
  let d : ℕ := Nat.card (ChainIndex (C.toSimpleGraph) U)
  let f : ℕ := blockDistinguished F (H : StampedSubgraph G S) C
  let h : ℕ := blockRank F (H : StampedSubgraph G S) C
  have hparams := chain_count_parameters F H g hg C M U hU hMsub hMcard hMmax
    hGconn hdeg hEdge hpos hg5
  have hd2 : 2 ≤ d := hparams.1
  have hfd : f ≤ d := hparams.2.1
  have hdf0 : d + f ≤ g + 2 * h - 3 := hparams.2.2
  have hheq : h = g := heq
  have hdf : d + f ≤ g + 2 * g - 3 := by
    simpa [hheq] using hdf0
  have hdpos : 0 < d := by omega
  have hp : 0 < d - 1 := by omega
  have hS := equal_slot_mass_lower φ K R g d f ε hε hK hg5 hgR hg5K (by omega) hφpos hscale
    hdf hfd hdpos hε1 hε2
  have hcardpos : 0 < Fintype.card (ChainIndex (C.toSimpleGraph) U) := by
    rw [← Nat.card_eq_fintype_card]
    exact hdpos
  obtain ⟨i0⟩ := Fintype.card_pos_iff.mp hcardpos
  let J := largeBlockJEqConn H C M U hU i0 hMcard hGconn hnoBridge hdeg hEdge
  let X := largeBlockCoordEdgesEq (H : StampedSubgraph G S) C M U i0
  have hpcard : 1 ≤ d - 1 := by omega
  have hcard : Fintype.card (ChainIndex (C.toSimpleGraph) U) = (d - 1) + 1 := by
    have : Fintype.card (ChainIndex (C.toSimpleGraph) U) = d :=
      (Nat.card_eq_fintype_card (α := ChainIndex (C.toSimpleGraph) U)).symm
    omega
  have hJ := largeBlockJEqConn_exactCover H C M U hU i0 hMcard hGconn hnoBridge hdeg hEdge
  have hJedge : ∀ i, (J i : StampedSubgraph G S).sub.edgeSet =
      (H : StampedSubgraph G S).sub.edgeSet \ X i := by
    intro i
    change (largeBlockJEq (H : StampedSubgraph G S) C M U i0 i).sub.edgeSet =
      (H : StampedSubgraph G S).sub.edgeSet \ X i
    exact largeBlockJEq_edgeSet (H : StampedSubgraph G S) C M U i0 i
  have hXsub : ∀ i, X i ⊆ (H : StampedSubgraph G S).sub.edgeSet := by
    intro i e he
    have hcov := largeBlockCoordEdgesEq_iUnion H C M U hU i0
    rw [← hcov]
    exact Set.mem_iUnion.mpr ⟨i, he⟩
  have hXdisj := largeBlockCoordEdgesEq_disjoint H C M U hU i0
  have hXcover := largeBlockCoordEdgesEq_iUnion H C M U hU i0
  have hpow := exactCover_weight_pow_le_prod H J X (d - 1) hpcard hcard hJ hJedge hXsub hXdisj
    hXcover lam0 hlam0 W hW hQ
  have hprodW : (∏ i, W (J i)) ≤
      ∏ i, rankSum F W (stampedRank F
        (largeBlockJEq (H : StampedSubgraph G S) C M U i0 i)) := by
    apply real_prod_le_prod
    · intro i _
      exact hW _
    · intro i _
      have hst : stampedRank F (J i : StampedSubgraph G S) =
          stampedRank F (largeBlockJEq (H : StampedSubgraph G S) C M U i0 i) := by
        change stampedRank F (largeBlockJEq (H : StampedSubgraph G S) C M U i0 i) = _
        rfl
      rw [← hst]
      exact weight_le_rankSum F W hW (J i)
  have hTop : blockRank F (H : StampedSubgraph G S) C =
      stampedRank F (H : StampedSubgraph G S) := by rw [hg, heq]
  have hclosed := largeBlockEq_prod_rankSum F H C M U hU i0 hMcard hGconn hnoBridge hdeg hEdge
    hMsub W g hg hTop
  have hKg1 : K ≤ g - 1 := by omega
  have hKg2 : K ≤ g - 2 := by omega
  have hZ1 := rankSum_nat_pow_le_exp F hW hZ (j := g - 1) (n := d - f)
    (Or.inr ⟨hKg1, by omega⟩)
  have hZ2 := rankSum_nat_pow_le_exp F hW hZ (j := g - 2) (n := f)
    (Or.inr ⟨hKg2, by omega⟩)
  have hnonneg1 : 0 ≤ rankSum F W (g - 1) ^ (d - f) :=
    pow_nonneg (rankSum_nonneg F hW _) _
  have hnonneg2 : 0 ≤ rankSum F W (g - 2) ^ f :=
    pow_nonneg (rankSum_nonneg F hW _) _
  have hZprod : rankSum F W (g - 1) ^ (d - f) * rankSum F W (g - 2) ^ f ≤
      Real.exp (-(((d - f : ℕ) : ℝ) * φ (g - 1) + (f : ℝ) * φ (g - 2))) := by
    have hmul := mul_le_mul hZ1 hZ2 hnonneg2 (Real.exp_pos _).le
    refine le_trans hmul ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only []
  have hle_prod : (W H) ^ (d - 1) ≤
      ∏ i, rankSum F W (stampedRank F
        (largeBlockJEq (H : StampedSubgraph G S) C M U i0 i)) :=
    le_trans hpow hprodW
  have hclosed_use : (W H) ^ (d - 1) ≤
      rankSum F W (g - 1) ^ (Nat.card (ChainIndex (C.toSimpleGraph) U) - f) *
        rankSum F W (g - 2) ^ f := by
    exact le_trans hle_prod (le_of_eq hclosed)
  have hrewrite : rankSum F W (g - 1) ^
        (Nat.card (ChainIndex (C.toSimpleGraph) U) - f) *
      rankSum F W (g - 2) ^ f =
      rankSum F W (g - 1) ^ (d - f) * rankSum F W (g - 2) ^ f := by
    have hdcard : Nat.card (ChainIndex (C.toSimpleGraph) U) = d := rfl
    rw [hdcard]
  have hWpow_bound : (W H) ^ (d - 1) ≤
      Real.exp (-((((d - 1 : ℕ) : ℝ) + ε) * φ g)) := by
    refine le_trans hclosed_use ?_
    refine le_trans (le_of_eq hrewrite) ?_
    refine le_trans hZprod ?_
    apply Real.exp_le_exp.mpr
    exact neg_le_neg hS
  have hdle : d ≤ 3 * R :=
    largeBlock_chainCount_le F H C M U hU hMcard hGconn hdeg hEdge hMsub hpos
      (by rw [hg]; exact hg5) hMmax R (by rw [hg]; exact hgR)
  have hple : d - 1 ≤ 3 * R := by omega
  have hRpos : (0 : ℝ) < 3 * (R : ℝ) := by
    have hR0 : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    exact mul_pos (by norm_num : (0 : ℝ) < 3) hR0
  have hpleR : ((d - 1 : ℕ) : ℝ) ≤ 3 * (R : ℝ) := by
    have hcast : ((d - 1 : ℕ) : ℝ) ≤ ((3 * R : ℕ) : ℝ) := Nat.cast_le.mpr hple
    rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
    exact hcast
  have hAB := rate_absorb (d - 1) ε (3 * (R : ℝ)) (φ g) hε hRpos hpleR
    (hφpos g (by omega) hgR).le
  have hroot : W H ≤ Real.exp (-((1 + ε / (3 * (R : ℝ))) * φ g)) := by
    have hpow_le : (W H) ^ (d - 1) ≤
        (Real.exp (-((1 + ε / (3 * (R : ℝ))) * φ g))) ^ (d - 1) := by
      rw [← Real.exp_natCast_mul]
      refine le_trans hWpow_bound (Real.exp_le_exp.mpr ?_)
      have hneg : ((d - 1 : ℕ) : ℝ) * (-((1 + ε / (3 * (R : ℝ))) * φ g)) =
          -(((d - 1 : ℕ) : ℝ) * ((1 + ε / (3 * (R : ℝ))) * φ g)) := by ring
      linarith only [hAB, hneg]
    exact (pow_le_pow_iff_left₀ (hW H) (Real.exp_pos _).le (by omega : d - 1 ≠ 0)).mp hpow_le
  have hexp : -((1 + ε / (3 * (R : ℝ))) * φ g) =
      -(1 + ε / (3 * (R : ℝ))) * φ g := by ring
  rw [← hexp]
  exact hroot

lemma large_graph_weight_le
    (F : Finset (Sym2 V))
    (W : ConnStampedSubgraph G S → ℝ) (hW : ∀ H, 0 ≤ W H)
    (lam0 : ℝ) (hlam0 : 0 ≤ lam0)
    (hQ : SatisfiesExactCover (penalizedWeight (G := G) (S := S) lam0 W))
    (R K g : ℕ) (hK : 1 ≤ K) (hg5K : 5 * K ≤ g) (hgR : g ≤ R)
    (φ : ℕ → ℝ)
    (hφpos : ∀ j, K ≤ j → j ≤ R → 0 < φ j)
    (hscale : ∀ j k, K ≤ j → j ≤ k → k ≤ R →
      φ k / (k : ℝ) ^ (1 / 3 : ℝ) ≤ φ j / (j : ℝ) ^ (1 / 3 : ℝ))
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ cubeGap1 g) (hε2 : ε ≤ cubeGap2 g)
    (hZ : ∀ j, K ≤ j → j < g → rankSum F W j ≤ Real.exp (-φ j))
    (H : ConnStampedSubgraph G S)
    (hrank : stampedRank F (H : StampedSubgraph G S) = g)
    (hnot : ¬ HasSmallBlocks F H g) :
    W H ≤ Real.exp (-(1 + ε / (3 * (R : ℝ))) * φ g) := by
  classical
  have hg5 : 5 ≤ g := by omega
  have hblock : ∃ C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent,
      (g : ℝ) / 5 ≤ (blockRank F (H : StampedSubgraph G S) C : ℝ) := by
    simp only [HasSmallBlocks, hrank, true_and, not_forall, not_lt] at hnot
    exact hnot
  obtain ⟨C, hge⟩ := hblock
  have hposR : (1 : ℝ) ≤ (blockRank F (H : StampedSubgraph G S) C : ℝ) := by
    have hone : (1 : ℝ) ≤ (g : ℝ) / 5 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5)]
      exact_mod_cast hg5
    exact le_trans hone hge
  have hpos : 0 < blockRank F (H : StampedSubgraph G S) C := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hposR)
  have hEdge := block_edgeSet_nonempty_of_blockRank_pos F (H : StampedSubgraph G S) C hpos
  have hC2 : 2 ≤ Nat.card C := two_le_natCard_of_edgeSet_nonempty C.toSimpleGraph hEdge
  obtain ⟨M, hMsub, hMcard, hMmax⟩ := exists_blockMarks F H C hC2
  have hle : blockRank F (H : StampedSubgraph G S) C ≤ g := by
    have := blockRank_le_stampedRank F H C
    simpa [hrank] using this
  by_cases hlt : blockRank F (H : StampedSubgraph G S) C < g
  · exact option_deletion_weight_le F W hW lam0 hlam0 hQ R K g hK hg5K hgR φ hφpos hscale
      ε hε hε1 hε2 hZ H hrank C M hMsub hMcard hMmax hpos hge hlt
  · have heq : blockRank F (H : StampedSubgraph G S) C = g := by omega
    exact equal_deletion_weight_le F W hW lam0 hlam0 hQ R K g hK hg5K hgR φ hφpos hscale
      ε hε hε1 hε2 hZ H hrank C M hMsub hMcard hMmax hpos hge heq

end Section2
end CoulombR3
