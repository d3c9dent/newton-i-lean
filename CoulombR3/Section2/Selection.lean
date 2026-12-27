import CoulombR3.Section2.Counting
import CoulombR3.Section2.Deletion

/-!
# Section 2.7: Selection by extension and deletion

This file defines the selection law, extension weights and the deletion hypothesis of
Section 2.7, and states the selection theorem (Theorem "Selection by extension and deletion").
-/

open scoped BigOperators
open scoped Classical
open Set

namespace CoulombR3
namespace Section2

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Adding one stamped edge -/

/-- Add the ambient edge `s(u, v)` with stamp `l` to a stamped subgraph. -/
noncomputable def StampedSubgraph.addEdge (H : StampedSubgraph G S) (u v : V)
    (huv : G.Adj u v) (l : S) : StampedSubgraph G S where
  sub := H.sub ⊔ G.subgraphOfAdj huv
  stamp := Function.update H.stamp s(u, v) (some l)
  stamp_support := by
    intro e
    rw [SimpleGraph.Subgraph.edgeSet_sup, SimpleGraph.edgeSet_subgraphOfAdj]
    by_cases he : e = s(u, v)
    · subst he
      simp [Function.update]
    · simp [Function.update, he, H.stamp_support e]

/-- Add an edge joining two vertices of a connected stamped subgraph. The result is again
connected. -/
noncomputable def ConnStampedSubgraph.addEdge (H : ConnStampedSubgraph G S)
    (u v : V) (hu : u ∈ H.1.sub.verts) (hv : v ∈ H.1.sub.verts)
    (huv : G.Adj u v) (l : S) : ConnStampedSubgraph G S :=
  ⟨H.1.addEdge u v huv l, by
    have hle : H.1.sub ≤ H.1.sub ⊔ G.subgraphOfAdj huv := le_sup_left
    have hverts : (H.1.sub ⊔ G.subgraphOfAdj huv).verts = H.1.sub.verts := by
      rw [SimpleGraph.Subgraph.verts_sup, SimpleGraph.subgraphOfAdj_verts]
      exact Set.union_eq_left.mpr (by
        intro x hx
        rcases hx with rfl | rfl
        · exact hu
        · exact hv)
    exact SimpleGraph.Subgraph.Connected.mono hle hverts.symm H.2⟩

/-- Re-adding a deleted edge with the stamp it had recovers the original stamped subgraph. -/
lemma StampedSubgraph.addEdge_deleteEdge (H : StampedSubgraph G S) (u v : V)
    (huv : G.Adj u v) {l : S} (hstamp : H.stamp s(u, v) = some l) :
    (H.deleteEdge s(u, v)).addEdge u v huv l = H := by
  have hstamp_ne : H.stamp s(u, v) ≠ none := by rw [hstamp]; simp
  have hmem : s(u, v) ∈ H.sub.edgeSet := (H.stamp_support _).mp hstamp_ne
  have huvH : H.sub.Adj u v := by simpa using hmem
  apply StampedSubgraph.ext
  · have hverts : ((H.deleteEdge s(u, v)).sub ⊔ G.subgraphOfAdj huv).verts =
        H.sub.verts := by
      change (H.sub.deleteEdges {s(u, v)} ⊔ G.subgraphOfAdj huv).verts = H.sub.verts
      rw [SimpleGraph.Subgraph.verts_sup, SimpleGraph.Subgraph.deleteEdges_verts,
        SimpleGraph.subgraphOfAdj_verts]
      exact Set.union_eq_left.mpr (by
        intro x hx
        rcases hx with rfl | rfl
        · exact H.sub.edge_vert huvH
        · exact H.sub.edge_vert huvH.symm)
    apply SimpleGraph.Subgraph.ext hverts
    funext a b
    apply propext
    constructor
    · intro h
      change ((H.sub.deleteEdges {s(u, v)}).Adj a b ∨ (G.subgraphOfAdj huv).Adj a b) at h
      rw [SimpleGraph.Subgraph.deleteEdges_adj, SimpleGraph.subgraphOfAdj_adj] at h
      rcases h with ⟨hHab, _⟩ | hEq
      · exact hHab
      · change s(a, b) ∈ H.sub.edgeSet
        rw [← hEq]
        exact hmem
    · intro hH
      change (H.sub.deleteEdges {s(u, v)}).Adj a b ∨ (G.subgraphOfAdj huv).Adj a b
      by_cases hEq : s(a, b) = s(u, v)
      · refine Or.inr ?_
        simpa [SimpleGraph.subgraphOfAdj_adj] using hEq.symm
      · refine Or.inl ?_
        rw [SimpleGraph.Subgraph.deleteEdges_adj]
        exact ⟨hH, by simpa using hEq⟩
  · funext e
    by_cases he : e = s(u, v)
    · subst he
      simp [StampedSubgraph.deleteEdge, StampedSubgraph.addEdge, Function.update, hstamp]
    · simp [StampedSubgraph.deleteEdge, StampedSubgraph.addEdge, Function.update, he]

/-- The deletion hypothesis `(delhyp)`: adding a missing edge at any of its possible stamps
costs at most `v_e W(J)`. -/
noncomputable def DeletionHypothesis (W : ConnStampedSubgraph G S → ℝ)
    (v : Sym2 V → ℝ) : Prop :=
  ∀ (J : ConnStampedSubgraph G S) (u w : V) (huv : G.Adj u w)
    (hu : u ∈ J.1.sub.verts) (hw : w ∈ J.1.sub.verts),
    s(u, w) ∉ J.1.sub.edgeSet →
    (∑ l : S, W (J.addEdge u w hu hw huv l)) ≤ v s(u, w) * W J

/-! ### The selection law -/

/-- The sum `z_g = ∑_{H ⊇ A, g(H) = g} W(H)` over connected stamped subgraphs containing
the prescribed ordinary subgraph `A`. -/
noncomputable def specifiedRankSum (F : Finset (Sym2 V)) (A : G.Subgraph)
    (W : ConnStampedSubgraph G S → ℝ) (j : ℕ) : ℝ := by
  classical
  exact ∑ H : ConnStampedSubgraph G S,
    if A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G S) = j then W H else 0

/-- `z_g` with the convention `z_g = 0` for negative `g`. -/
noncomputable def specifiedRankSumInt (F : Finset (Sym2 V)) (A : G.Subgraph)
    (W : ConnStampedSubgraph G S → ℝ) (j : ℤ) : ℝ :=
  if 0 ≤ j then specifiedRankSum F A W j.toNat else 0

/-- The normalizing constant `Z = ∑_{g=0}^R a_g z_g`. -/
noncomputable def selectionZ (F : Finset (Sym2 V)) (A : G.Subgraph) (R : ℕ)
    (a : ℕ → ℝ) (W : ConnStampedSubgraph G S → ℝ) : ℝ :=
  ∑ g ∈ Finset.range (R + 1), a g * specifiedRankSum F A W g

/-- The selection weight `π(H) = a_{g(H)} W(H) / Z` on connected stamped subgraphs `H ⊇ A`
of rank at most `R`, extended by zero elsewhere. -/
noncomputable def selectionMass (F : Finset (Sym2 V)) (A : G.Subgraph) (R : ℕ)
    (a : ℕ → ℝ) (W : ConnStampedSubgraph G S → ℝ)
    (H : ConnStampedSubgraph G S) : ℝ := by
  classical
  exact if A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G S) ≤ R then
    a (stampedRank F (H : StampedSubgraph G S)) * W H / selectionZ F A R a W
  else 0

/-- The extension weight `𝓔_j^{(n)}(H)` of rank increment `j`. -/
noncomputable def extensionWeight (F : Finset (Sym2 V))
    (W : ConnStampedSubgraph G S → ℝ) (n : ℕ)
    (H : ConnStampedSubgraph G S) (j : ℕ) : ℝ := by
  classical
  exact ∑ J : ConnStampedSubgraph G S,
    if (H : StampedSubgraph G S) ≤ (J : StampedSubgraph G S) ∧
        edgeCount (J : StampedSubgraph G S) ≤ n ∧
        stampedRank F (J : StampedSubgraph G S) =
          stampedRank F (H : StampedSubgraph G S) + j then
      W J / W H
    else 0

/-- Edges of `H` outside `A` that lie on at least one cycle of `H`. -/
noncomputable def cyclicEdgesOutside (A : G.Subgraph) (H : ConnStampedSubgraph G S) :
    Set (Sym2 V) :=
  {e | e ∈ H.1.sub.edgeSet ∧ e ∉ A.edgeSet ∧
    ¬ H.1.sub.spanningCoe.IsBridge e}

/-- The fixed-rank deletion event used in the proof of the selection estimate. -/
def deletionHBad (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ) (s : ℕ → ℝ)
    (v : Sym2 V → ℝ) (H : ConnStampedSubgraph G S) : Prop :=
  ∃ e : Sym2 V,
    A ≤ H.1.sub ∧
      edgeCount (H : StampedSubgraph G S) ≤ n ∧
      stampedRank F (H : StampedSubgraph G S) = g ∧
      e ∈ cyclicEdgesOutside A H ∧
      v e < s g

/-- The rank condition for a graph obtained by deleting a bad edge: its rank is `g - 1` or
`g - 2`, and the corresponding lower bound on `g` holds. -/
def deletionRankOK (F : Finset (Sym2 V)) (g : ℕ) (J : ConnStampedSubgraph G S) : Prop :=
  (1 ≤ g ∧ stampedRank F (J : StampedSubgraph G S) = g - 1) ∨
    (2 ≤ g ∧ stampedRank F (J : StampedSubgraph G S) = g - 2)

/-- The graph `J` obtained after deleting a bad edge, together with its size and rank
conditions. -/
def deletionTargetGood (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ)
    (J : ConnStampedSubgraph G S) : Prop :=
  A ≤ J.1.sub ∧
    edgeCount (J : StampedSubgraph G S) ≤ n ∧
    deletionRankOK F g J

/-- Target graphs of the deletion map. -/
abbrev DeletionTarget (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ) :=
  {J : ConnStampedSubgraph G S // deletionTargetGood F A n g J}

noncomputable instance instFintypeDeletionTarget (F : Finset (Sym2 V)) (A : G.Subgraph)
    (n g : ℕ) : Fintype (DeletionTarget (G := G) (S := S) F A n g) := by
  classical
  exact Fintype.ofFinite _

/-- Data for the codomain of the deletion map: a target graph `J` and endpoints `u,w` of the
deleted edge, together with the side conditions needed to apply the deletion hypothesis. -/
def deletionBaseGood (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ) (s : ℕ → ℝ)
    (v : Sym2 V → ℝ) (b : ConnStampedSubgraph G S × V × V) : Prop :=
  let J : ConnStampedSubgraph G S := b.1
  let u : V := b.2.1
  let w : V := b.2.2
  deletionTargetGood F A n g J ∧
    u ∈ J.1.sub.verts ∧ w ∈ J.1.sub.verts ∧
    G.Adj u w ∧ s(u, w) ∉ J.1.sub.edgeSet ∧ v s(u, w) < s g

/-- The type of possible deletion targets `(J,u,w)`. -/
abbrev DeletionBase (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ) (s : ℕ → ℝ)
    (v : Sym2 V → ℝ) :=
  {b : ConnStampedSubgraph G S × V × V //
    deletionBaseGood F A n g s v b}

noncomputable instance instFintypeDeletionBase (F : Finset (Sym2 V)) (A : G.Subgraph)
    (n g : ℕ) (s : ℕ → ℝ) (v : Sym2 V → ℝ) :
    Fintype (DeletionBase (G := G) (S := S) F A n g s v) := by
  classical
  exact Fintype.ofFinite _

/-- The extension part of the bad event of the selection theorem. -/
noncomputable def selectionExtBad (F : Finset (Sym2 V)) (A : G.Subgraph) (R n : ℕ)
    (W : ConnStampedSubgraph G S → ℝ) (T : ℕ → ℕ → ℝ)
    (H : ConnStampedSubgraph G S) : Prop :=
  A ≤ H.1.sub ∧
    edgeCount (H : StampedSubgraph G S) ≤ n ∧
    stampedRank F (H : StampedSubgraph G S) ≤ R ∧
    ∃ j, j ≤ R - stampedRank F (H : StampedSubgraph G S) ∧
      T (stampedRank F (H : StampedSubgraph G S)) j <
        extensionWeight F W n H j

/-- The deletion part of the bad event of the selection theorem. -/
noncomputable def selectionDelBad (F : Finset (Sym2 V)) (A : G.Subgraph) (R n : ℕ)
    (s : ℕ → ℝ) (v : Sym2 V → ℝ) (H : ConnStampedSubgraph G S) : Prop :=
  A ≤ H.1.sub ∧
    edgeCount (H : StampedSubgraph G S) ≤ n ∧
    stampedRank F (H : StampedSubgraph G S) ≤ R ∧
    ∃ e ∈ cyclicEdgesOutside A H,
      v e < s (stampedRank F (H : StampedSubgraph G S))

/-- The bad event of the selection theorem. -/
noncomputable def selectionBad (F : Finset (Sym2 V)) (A : G.Subgraph) (R n : ℕ)
    (W : ConnStampedSubgraph G S → ℝ) (T : ℕ → ℕ → ℝ) (s : ℕ → ℝ)
    (v : Sym2 V → ℝ) (H : ConnStampedSubgraph G S) : Prop :=
  selectionExtBad F A R n W T H ∨ selectionDelBad F A R n s v H

/-- Probability mass of the bad event under the selection law. -/
noncomputable def selectionBadMass (F : Finset (Sym2 V)) (A : G.Subgraph) (R n : ℕ)
    (a : ℕ → ℝ) (W : ConnStampedSubgraph G S → ℝ) (T : ℕ → ℕ → ℝ)
    (s : ℕ → ℝ) (v : Sym2 V → ℝ) : ℝ := by
  classical
  exact ∑ H : ConnStampedSubgraph G S,
    if selectionBad F A R n W T s v H then selectionMass F A R a W H else 0

/-- The right-hand side of the selection estimate `(selectioncost)`. -/
noncomputable def selectionBound (F : Finset (Sym2 V)) (A : G.Subgraph) (R n : ℕ)
    (a : ℕ → ℝ) (W : ConnStampedSubgraph G S → ℝ) (T : ℕ → ℕ → ℝ)
    (s : ℕ → ℝ) : ℝ :=
  (1 / selectionZ F A R a W) *
    ∑ g ∈ Finset.range (R + 1), a g *
      (((n : ℝ) + 1) * 2 ^ n *
          ∑ j ∈ Finset.range (R - g + 1),
            specifiedRankSum F A W (g + j) / T g j
        + ((n : ℝ) + 1) ^ 2 * s g *
          (specifiedRankSumInt F A W ((g : ℤ) - 1) +
            specifiedRankSumInt F A W ((g : ℤ) - 2)))

/-! ### Nonnegativity lemmas -/

lemma specifiedRankSum_nonneg {F : Finset (Sym2 V)} {A : G.Subgraph}
    {W : ConnStampedSubgraph G S → ℝ} (hW : ∀ H, 0 ≤ W H) (j : ℕ) :
    0 ≤ specifiedRankSum F A W j := by
  classical
  unfold specifiedRankSum
  apply Finset.sum_nonneg
  intro H _
  split_ifs with h
  · exact hW H
  · exact le_rfl

lemma specifiedRankSumInt_nonneg {F : Finset (Sym2 V)} {A : G.Subgraph}
    {W : ConnStampedSubgraph G S → ℝ} (hW : ∀ H, 0 ≤ W H) (j : ℤ) :
    0 ≤ specifiedRankSumInt F A W j := by
  unfold specifiedRankSumInt
  split_ifs with h
  · exact specifiedRankSum_nonneg hW j.toNat
  · exact le_rfl

lemma sum_rankInt_le_specifiedRankSumInt
    (F : Finset (Sym2 V)) (A : G.Subgraph) (W : ConnStampedSubgraph G S → ℝ) (j : ℤ) :
    (∑ H : ConnStampedSubgraph G S,
      if A ≤ H.1.sub ∧ (stampedRank F (H : StampedSubgraph G S) : ℤ) = j
      then W H else 0)
    ≤ specifiedRankSumInt F A W j := by
  classical
  by_cases hj : 0 ≤ j
  · have hsum : (∑ H : ConnStampedSubgraph G S,
        if A ≤ H.1.sub ∧ (stampedRank F (H : StampedSubgraph G S) : ℤ) = j
        then W H else 0) = specifiedRankSum F A W j.toNat := by
      unfold specifiedRankSum
      apply Finset.sum_congr rfl
      intro H _
      have hiff : (A ≤ H.1.sub ∧ (stampedRank F (H : StampedSubgraph G S) : ℤ) = j) ↔
          (A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G S) = j.toNat) := by
        constructor
        · rintro ⟨hA, hR⟩
          exact ⟨hA, by omega⟩
        · rintro ⟨hA, hR⟩
          exact ⟨hA, by omega⟩
      by_cases hL : A ≤ H.1.sub ∧ (stampedRank F (H : StampedSubgraph G S) : ℤ) = j
      · have hR : A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G S) = j.toNat :=
          hiff.mp hL
        rw [if_pos hL, if_pos hR]
      · have hRnot : ¬ (A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G S) = j.toNat) :=
          fun hR => hL (hiff.mpr hR)
        rw [if_neg hL, if_neg hRnot]
    rw [specifiedRankSumInt, if_pos hj]
    exact le_of_eq hsum
  · rw [specifiedRankSumInt, if_neg hj]
    have hzero : (∑ H : ConnStampedSubgraph G S,
        if A ≤ H.1.sub ∧ (stampedRank F (H : StampedSubgraph G S) : ℤ) = j
        then W H else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro H _
      have hnot : ¬ (A ≤ H.1.sub ∧ (stampedRank F (H : StampedSubgraph G S) : ℤ) = j) := by
        intro h
        have hnonneg : (0 : ℤ) ≤ (stampedRank F (H : StampedSubgraph G S) : ℤ) :=
          Int.natCast_nonneg _
        linarith [h.2, not_le.mp hj]
      simp [hnot]
    rw [hzero]

lemma extensionWeight_nonneg {F : Finset (Sym2 V)}
    {W : ConnStampedSubgraph G S → ℝ} (hW : ∀ H, 0 ≤ W H) (n : ℕ)
    (H : ConnStampedSubgraph G S) (j : ℕ) :
    0 ≤ extensionWeight F W n H j := by
  classical
  unfold extensionWeight
  apply Finset.sum_nonneg
  intro J _
  split_ifs with h
  · exact div_nonneg (hW J) (hW H)
  · exact le_rfl

lemma selectionMass_nonneg {F : Finset (Sym2 V)} {A : G.Subgraph} {R : ℕ}
    {a : ℕ → ℝ} {W : ConnStampedSubgraph G S → ℝ}
    (ha : ∀ g, 0 ≤ a g) (hW : ∀ H, 0 ≤ W H) (hZ : 0 < selectionZ F A R a W)
    (H : ConnStampedSubgraph G S) :
    0 ≤ selectionMass F A R a W H := by
  classical
  unfold selectionMass
  split_ifs with h
  · exact div_nonneg (mul_nonneg (ha _) (hW H)) (le_of_lt hZ)
  · exact le_rfl

/-! ### The extension part of the selection estimate -/

/-- Base graphs of rank `g` and size at most `n` containing `A`. -/
def extensionBase (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ)
    (H : ConnStampedSubgraph G S) : Prop :=
  A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G S) = g ∧
    edgeCount (H : StampedSubgraph G S) ≤ n

/-- Graphs of rank `g + j` and size at most `n` containing `A`. -/
def extensionTarget (F : Finset (Sym2 V)) (A : G.Subgraph) (n g j : ℕ)
    (J : ConnStampedSubgraph G S) : Prop :=
  A ≤ J.1.sub ∧ stampedRank F (J : StampedSubgraph G S) = g + j ∧
    edgeCount (J : StampedSubgraph G S) ≤ n

/-- Markov bound for the extension event at fixed ranks `g` and `g + j`. -/
lemma extensionRankEvent_le
    {F : Finset (Sym2 V)} {A : G.Subgraph} {n g j : ℕ}
    {W : ConnStampedSubgraph G S → ℝ} (hW : ∀ H, 0 ≤ W H) {T : ℝ} (hT : 0 < T) :
    (∑ H : ConnStampedSubgraph G S,
      if extensionBase F A n g H ∧ T < extensionWeight F W n H j
      then W H else 0)
    ≤ (1 / T) *
      ∑ H : ConnStampedSubgraph G S,
        if extensionBase F A n g H
          then W H * extensionWeight F W n H j else 0 := by
  classical
  have hpoint : ∀ H : ConnStampedSubgraph G S,
      (if extensionBase F A n g H ∧ T < extensionWeight F W n H j
        then W H else 0)
      ≤ (1 / T) *
        (if extensionBase F A n g H
          then W H * extensionWeight F W n H j else 0) := by
    intro H
    by_cases hdom : extensionBase F A n g H
    · by_cases hthr : T < extensionWeight F W n H j
      · have hmul : W H * T ≤ W H * extensionWeight F W n H j :=
          mul_le_mul_of_nonneg_left (le_of_lt hthr) (hW H)
        have h1 : W H ≤ (1 / T) * (W H * extensionWeight F W n H j) := by
          have hTne : T ≠ 0 := ne_of_gt hT
          calc
            W H = (W H * T) / T := by
              rw [mul_div_cancel_right₀ _ hTne]
            _ ≤ (W H * extensionWeight F W n H j) / T :=
              div_le_div_of_nonneg_right hmul (le_of_lt hT)
            _ = (1 / T) * (W H * extensionWeight F W n H j) := by ring
        simpa [hdom, hthr] using h1
      · have hnonneg : 0 ≤ (1 / T) * (W H * extensionWeight F W n H j) := by
          have hE0 := extensionWeight_nonneg (F := F) (W := W) hW n H j
          exact mul_nonneg (div_nonneg zero_le_one (le_of_lt hT))
            (mul_nonneg (hW H) hE0)
        simpa [hdom, hthr] using hnonneg
    · simp [hdom]
  calc
    (∑ H : ConnStampedSubgraph G S,
      if extensionBase F A n g H ∧ T < extensionWeight F W n H j
      then W H else 0)
        ≤ ∑ H : ConnStampedSubgraph G S,
          (1 / T) *
            (if extensionBase F A n g H
              then W H * extensionWeight F W n H j else 0) :=
      Finset.sum_le_sum (fun H _ => hpoint H)
    _ = (1 / T) *
        ∑ H : ConnStampedSubgraph G S,
          if extensionBase F A n g H
            then W H * extensionWeight F W n H j else 0 := by
      rw [Finset.mul_sum]

lemma mul_div_self_le {x y : ℝ} (hy : 0 ≤ y) : x * (y / x) ≤ y := by
  by_cases hx : x = 0
  · simp [hx, hy]
  · have hxy : x * (y / x) = y := by field_simp [hx]
    rw [hxy]

lemma sum_le_sum_of_injective {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β} (hf : Function.Injective f)
    {w : α → ℝ} {g : β → ℝ} (hg : ∀ b, 0 ≤ g b)
    (hw : ∀ a, w a ≤ g (f a)) :
    (∑ a, w a) ≤ ∑ b, g b := by
  classical
  calc
    (∑ a, w a) ≤ ∑ a, g (f a) :=
      Finset.sum_le_sum (fun a _ => hw a)
    _ = ∑ b ∈ Finset.univ.image f, g b := by
      rw [Finset.sum_image]
      intro a _ b _ h
      exact hf h
    _ ≤ ∑ b, g b :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun b _ _ => hg b)

lemma sum_set_indicator {α : Type*} [Fintype α] (s : Set α) (c : ℝ) :
    (∑ x : α, if x ∈ s then c else 0) = (Nat.card s : ℝ) * c := by
  classical
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun x : α => x ∈ s)).card = Nat.card s := by
    rw [← Fintype.card_subtype (fun x : α => x ∈ s)]
    exact (Nat.card_eq_fintype_card).symm
  rw [hcard]

lemma sum_set_indicator_pair {α : Type*} [Fintype α] (s : Set α) (c : ℝ) :
    (∑ u : α, ∑ v : α, if u ∈ s ∧ v ∈ s then c else 0) =
      (Nat.card s : ℝ) * (Nat.card s : ℝ) * c := by
  classical
  calc
    (∑ u : α, ∑ v : α, if u ∈ s ∧ v ∈ s then c else 0)
        = ∑ u : α, if u ∈ s then (Nat.card s : ℝ) * c else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : u ∈ s
      · simp [hu, sum_set_indicator]
      · simp [hu]
    _ = (Nat.card s : ℝ) * ((Nat.card s : ℝ) * c) :=
      sum_set_indicator s ((Nat.card s : ℝ) * c)
    _ = (Nat.card s : ℝ) * (Nat.card s : ℝ) * c := by ring

lemma sum_indicator_eq_sum_subtype {α : Type*} [Fintype α] (p : α → Prop) (f : α → ℝ) :
    (∑ a : α, if p a then f a else 0) = ∑ a : {a // p a}, f a.1 := by
  classical
  have h := Fintype.sum_subtype_add_sum_subtype (p := p)
    (f := fun a => if p a then f a else 0)
  have h1 : (∑ i : {x // p x}, (if p i then f i else 0)) =
      ∑ i : {x // p x}, f i.1 := by
    apply Finset.sum_congr rfl
    intro i _
    simp [i.2]
  have h2 : (∑ i : {x // ¬ p x}, (if p i then f i else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [i.2]
  rw [h1, h2, add_zero] at h
  exact h.symm

lemma natCast_count (n : ℕ) (x : ℝ) :
    ((((n + 1) * 2 ^ n : ℕ) : ℝ)) * x = ((n : ℝ) + 1) * 2 ^ n * x := by
  push_cast
  ring

/-- The total `W`-weight of the extension event at fixed ranks `g` and `g + j` is at most
`(n+1) 2^n z_{g+j}`, by double counting extensions. -/
lemma extensionBase_sum_le
    {F : Finset (Sym2 V)} {A : G.Subgraph} {n g j : ℕ}
    {W : ConnStampedSubgraph G S → ℝ} (hW : ∀ H, 0 ≤ W H) (hn : 1 ≤ n) :
    (∑ H : ConnStampedSubgraph G S,
      if extensionBase F A n g H then W H * extensionWeight F W n H j else 0)
    ≤ ((n : ℝ) + 1) * 2 ^ n * specifiedRankSum F A W (g + j) := by
  classical
  let cond (H J : ConnStampedSubgraph G S) : Prop :=
    extensionBase F A n g H ∧
      (H : StampedSubgraph G S) ≤ (J : StampedSubgraph G S) ∧
      edgeCount (J : StampedSubgraph G S) ≤ n ∧
      stampedRank F (J : StampedSubgraph G S) = g + j
  have hExpand :
      (∑ H : ConnStampedSubgraph G S,
        if extensionBase F A n g H then W H * extensionWeight F W n H j else 0)
      = ∑ H : ConnStampedSubgraph G S, ∑ J : ConnStampedSubgraph G S,
          if cond H J then W H * (W J / W H) else 0 := by
    apply Finset.sum_congr rfl
    intro H _
    by_cases hdom : extensionBase F A n g H
    · have hrank : stampedRank F (H : StampedSubgraph G S) = g := hdom.2.1
      simp [cond, hdom, extensionWeight, Finset.mul_sum, mul_ite, hrank]
    · simp [cond, hdom]
  rw [hExpand, Finset.sum_comm]
  calc
    (∑ J : ConnStampedSubgraph G S, ∑ H : ConnStampedSubgraph G S,
        if cond H J then W H * (W J / W H) else 0)
        ≤ ∑ J : ConnStampedSubgraph G S,
          if extensionTarget F A n g j J then
            (Nat.card {H : ConnStampedSubgraph G S //
              (H : StampedSubgraph G S) ≤ (J : StampedSubgraph G S)} : ℝ) * W J
          else 0 := by
      apply Finset.sum_le_sum
      intro J _
      by_cases htarget : extensionTarget F A n g j J
      · have hinner :
            (∑ H : ConnStampedSubgraph G S,
              if cond H J then W H * (W J / W H) else 0)
            ≤ (Nat.card {H : ConnStampedSubgraph G S //
              (H : StampedSubgraph G S) ≤ (J : StampedSubgraph G S)} : ℝ) * W J := by
          calc
            (∑ H : ConnStampedSubgraph G S,
                if cond H J then W H * (W J / W H) else 0)
                ≤ ∑ H : ConnStampedSubgraph G S,
                    if (H : StampedSubgraph G S) ≤ (J : StampedSubgraph G S)
                    then W J else 0 := by
              apply Finset.sum_le_sum
              intro H _
              by_cases hcond : cond H J
              · have hle : (H : StampedSubgraph G S) ≤ (J : StampedSubgraph G S) :=
                  hcond.2.1
                have hterm : W H * (W J / W H) ≤ W J :=
                  mul_div_self_le (hW J)
                simp [hcond, hle, hterm]
              · by_cases hle : (H : StampedSubgraph G S) ≤ (J : StampedSubgraph G S)
                · simp [hcond, hle, hW J]
                · simp [hcond, hle]
            _ = (Nat.card {H : ConnStampedSubgraph G S //
                (H : StampedSubgraph G S) ≤ (J : StampedSubgraph G S)} : ℝ) * W J := by
              have hcard :
                  (Finset.univ.filter (fun H : ConnStampedSubgraph G S =>
                    (H : StampedSubgraph G S) ≤ (J : StampedSubgraph G S))).card =
                  Nat.card {H : ConnStampedSubgraph G S //
                    (H : StampedSubgraph G S) ≤ (J : StampedSubgraph G S)} := by
                rw [← Fintype.card_subtype (fun H : ConnStampedSubgraph G S =>
                  (H : StampedSubgraph G S) ≤ (J : StampedSubgraph G S))]
                rw [← Nat.card_eq_fintype_card]
              rw [← Finset.sum_filter]
              simp only [Finset.sum_const, nsmul_eq_mul]
              rw [hcard]
        simpa [htarget] using hinner
      · have hnone : ∀ H : ConnStampedSubgraph G S, ¬ cond H J := by
          intro H hcond
          exact htarget ⟨hcond.1.1.trans hcond.2.1.1, hcond.2.2.2, hcond.2.2.1⟩
        have hzero : (∑ H : ConnStampedSubgraph G S,
            if cond H J then W H * (W J / W H) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro H _
          exact if_neg (hnone H)
        rw [hzero]
        simp [htarget]
    _ ≤ ∑ J : ConnStampedSubgraph G S,
          if extensionTarget F A n g j J then
            (((n + 1) * 2 ^ n : ℕ) : ℝ) * W J
          else 0 := by
      apply Finset.sum_le_sum
      intro J _
      by_cases htarget : extensionTarget F A n g j J
      · have hcount := natCard_connSubgraphs_le_of_edgeCount_le
          (J := J) hn htarget.2.2
        have hcountR :
            (Nat.card {H : ConnStampedSubgraph G S //
              (H : StampedSubgraph G S) ≤ (J : StampedSubgraph G S)} : ℝ)
              ≤ (((n + 1) * 2 ^ n : ℕ) : ℝ) := by
          exact_mod_cast hcount
        rw [if_pos htarget, if_pos htarget]
        exact mul_le_mul_of_nonneg_right hcountR (hW J)
      · simp [htarget]
    _ ≤ ((n : ℝ) + 1) * 2 ^ n * specifiedRankSum F A W (g + j) := by
      have hsumle :
          (∑ J : ConnStampedSubgraph G S,
            if extensionTarget F A n g j J then W J else 0)
            ≤ specifiedRankSum F A W (g + j) := by
        apply Finset.sum_le_sum
        intro J _
        by_cases htarget : extensionTarget F A n g j J
        · have hspec : A ≤ J.1.sub ∧
              stampedRank F (J : StampedSubgraph G S) = g + j :=
            ⟨htarget.1, htarget.2.1⟩
          simp [htarget, hspec]
        · by_cases hspec : A ≤ J.1.sub ∧
              stampedRank F (J : StampedSubgraph G S) = g + j
          · simp [htarget, hspec, hW J]
          · simp [htarget, hspec]
      calc
        (∑ J : ConnStampedSubgraph G S,
            if extensionTarget F A n g j J then
              (((n + 1) * 2 ^ n : ℕ) : ℝ) * W J
            else 0)
            = (((n + 1) * 2 ^ n : ℕ) : ℝ) *
                (∑ J : ConnStampedSubgraph G S,
                  if extensionTarget F A n g j J then W J else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro J _
          split_ifs <;> ring
        _ ≤ (((n + 1) * 2 ^ n : ℕ) : ℝ) * specifiedRankSum F A W (g + j) :=
          mul_le_mul_of_nonneg_left hsumle (Nat.cast_nonneg _)
        _ = ((n : ℝ) + 1) * 2 ^ n * specifiedRankSum F A W (g + j) := by
          rw [natCast_count]

/-! ### Assembling the extension part -/

lemma selectionExtWeight_le
    {F : Finset (Sym2 V)} {A : G.Subgraph} {R n : ℕ}
    {a : ℕ → ℝ} {W : ConnStampedSubgraph G S → ℝ} {T : ℕ → ℕ → ℝ}
    (ha : ∀ g, 0 ≤ a g) (hW : ∀ H, 0 ≤ W H) (hn : 1 ≤ n)
    (hT : ∀ g j, 0 < T g j) :
    (∑ H : ConnStampedSubgraph G S,
      if selectionExtBad F A R n W T H
      then a (stampedRank F (H : StampedSubgraph G S)) * W H else 0)
    ≤ ∑ g ∈ Finset.range (R + 1), a g *
        (((n : ℝ) + 1) * 2 ^ n *
          ∑ j ∈ Finset.range (R - g + 1),
            specifiedRankSum F A W (g + j) / T g j) := by
  classical
  have hpoint : ∀ H : ConnStampedSubgraph G S,
      (if selectionExtBad F A R n W T H
        then a (stampedRank F (H : StampedSubgraph G S)) * W H else 0)
      ≤ ∑ g ∈ Finset.range (R + 1), ∑ j ∈ Finset.range (R - g + 1),
          if extensionBase F A n g H ∧
              T g j < extensionWeight F W n H j
            then a g * W H else 0 := by
    intro H
    by_cases hbad : selectionExtBad F A R n W T H
    · have hbad' := hbad
      rcases hbad with ⟨hA, hk, hgR, j, hj, hthr⟩
      let g := stampedRank F (H : StampedSubgraph G S)
      have hgR' : g ≤ R := hgR
      have hgmem : g ∈ Finset.range (R + 1) := by
        simp only [Finset.mem_range]
        omega
      have hjmem : j ∈ Finset.range (R - g + 1) := by
        simp only [Finset.mem_range]
        omega
      have hcond : extensionBase F A n g H ∧
          T g j < extensionWeight F W n H j := by
        refine ⟨⟨hA, rfl, hk⟩, ?_⟩
        simpa [g] using hthr
      have hinner_nonneg : ∀ j' ∈ Finset.range (R - g + 1),
          0 ≤ (if extensionBase F A n g H ∧
              T g j' < extensionWeight F W n H j'
            then a g * W H else 0) := by
        intro j' _
        split_ifs
        · exact mul_nonneg (ha g) (hW H)
        · exact le_rfl
      have hinner : a g * W H ≤
          ∑ j' ∈ Finset.range (R - g + 1),
            if extensionBase F A n g H ∧
                T g j' < extensionWeight F W n H j'
              then a g * W H else 0 := by
        have hsingle := Finset.single_le_sum
          (s := Finset.range (R - g + 1))
          (f := fun j' => if extensionBase F A n g H ∧
              T g j' < extensionWeight F W n H j'
            then a g * W H else 0)
          hinner_nonneg hjmem
        simpa [hcond] using hsingle
      have houter_nonneg : ∀ g' ∈ Finset.range (R + 1),
          0 ≤ ∑ j' ∈ Finset.range (R - g' + 1),
            if extensionBase F A n g' H ∧
                T g' j' < extensionWeight F W n H j'
              then a g' * W H else 0 := by
        intro g' _
        exact Finset.sum_nonneg (fun j' _ => by
          split_ifs
          · exact mul_nonneg (ha g') (hW H)
          · exact le_rfl)
      have houter := Finset.single_le_sum
        (s := Finset.range (R + 1))
        (f := fun g' => ∑ j' ∈ Finset.range (R - g' + 1),
          if extensionBase F A n g' H ∧
              T g' j' < extensionWeight F W n H j'
            then a g' * W H else 0)
        houter_nonneg hgmem
      have hbound : a g * W H ≤
          ∑ g' ∈ Finset.range (R + 1), ∑ j' ∈ Finset.range (R - g' + 1),
            if extensionBase F A n g' H ∧
                T g' j' < extensionWeight F W n H j'
              then a g' * W H else 0 :=
        hinner.trans houter
      simpa [hbad', g] using hbound
    · have hnonneg : 0 ≤
          ∑ g ∈ Finset.range (R + 1), ∑ j ∈ Finset.range (R - g + 1),
            if extensionBase F A n g H ∧
                T g j < extensionWeight F W n H j
              then a g * W H else 0 := by
        apply Finset.sum_nonneg
        intro g _
        apply Finset.sum_nonneg
        intro j _
        split_ifs
        · exact mul_nonneg (ha g) (hW H)
        · exact le_rfl
      simpa [hbad] using hnonneg
  calc
    (∑ H : ConnStampedSubgraph G S,
      if selectionExtBad F A R n W T H
      then a (stampedRank F (H : StampedSubgraph G S)) * W H else 0)
        ≤ ∑ H : ConnStampedSubgraph G S,
            ∑ g ∈ Finset.range (R + 1), ∑ j ∈ Finset.range (R - g + 1),
              if extensionBase F A n g H ∧
                  T g j < extensionWeight F W n H j
                then a g * W H else 0 :=
      Finset.sum_le_sum (fun H _ => hpoint H)
    _ = ∑ g ∈ Finset.range (R + 1), ∑ j ∈ Finset.range (R - g + 1),
          ∑ H : ConnStampedSubgraph G S,
            if extensionBase F A n g H ∧
                T g j < extensionWeight F W n H j
              then a g * W H else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.sum_comm]
    _ = ∑ g ∈ Finset.range (R + 1), ∑ j ∈ Finset.range (R - g + 1),
          a g * ∑ H : ConnStampedSubgraph G S,
            if extensionBase F A n g H ∧
                T g j < extensionWeight F W n H j
              then W H else 0 := by
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro H _
      split_ifs <;> ring
    _ ≤ ∑ g ∈ Finset.range (R + 1), ∑ j ∈ Finset.range (R - g + 1),
          a g * (((n : ℝ) + 1) * 2 ^ n *
            (specifiedRankSum F A W (g + j) / T g j)) := by
      apply Finset.sum_le_sum
      intro g _
      apply Finset.sum_le_sum
      intro j _
      have hmarkov := extensionRankEvent_le (F := F) (A := A) (n := n)
        (g := g) (j := j) (W := W) hW (hT g j)
      have hbase := extensionBase_sum_le (F := F) (A := A) (n := n)
        (g := g) (j := j) (W := W) hW hn
      have hscale_nonneg : 0 ≤ 1 / T g j := div_nonneg zero_le_one (le_of_lt (hT g j))
      calc
        a g * (∑ H : ConnStampedSubgraph G S,
            if extensionBase F A n g H ∧
                T g j < extensionWeight F W n H j
              then W H else 0)
            ≤ a g * ((1 / T g j) *
                ∑ H : ConnStampedSubgraph G S,
                  if extensionBase F A n g H
                  then W H * extensionWeight F W n H j else 0) :=
          mul_le_mul_of_nonneg_left hmarkov (ha g)
        _ ≤ a g * ((1 / T g j) *
              (((n : ℝ) + 1) * 2 ^ n * specifiedRankSum F A W (g + j))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hbase hscale_nonneg) (ha g)
        _ = a g * (((n : ℝ) + 1) * 2 ^ n *
              (specifiedRankSum F A W (g + j) / T g j)) := by
          ring
    _ = ∑ g ∈ Finset.range (R + 1), a g *
        (((n : ℝ) + 1) * 2 ^ n *
          ∑ j ∈ Finset.range (R - g + 1),
            specifiedRankSum F A W (g + j) / T g j) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [← Finset.mul_sum, ← Finset.mul_sum]


/-! ### Construction of the deletion map -/

noncomputable def deletionBaseOfEdge
    (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ) (s : ℕ → ℝ) (v : Sym2 V → ℝ)
    (H : ConnStampedSubgraph G S) (e : Sym2 V)
    (hA : A ≤ H.1.sub)
    (hk : edgeCount (H : StampedSubgraph G S) ≤ n)
    (hrank : stampedRank F (H : StampedSubgraph G S) = g)
    (hecyc : e ∈ cyclicEdgesOutside A H)
    (hvlt : v e < s g) :
    DeletionBase (G := G) (S := S) F A n g s v × S := by
  classical
  rcases hecyc with ⟨he, heA, hbr⟩
  let J : ConnStampedSubgraph G S := ConnStampedSubgraph.deleteEdge H he hbr
  let u : V := e.out.fst
  let w : V := e.out.snd
  have he_eq : s(u, w) = e := Sym2.mk_fst_out_snd_out e
  have hAdjH : H.1.sub.Adj u w := by
    have hmem : s(u, w) ∈ H.1.sub.edgeSet := by simpa [u, w, he_eq] using he
    simpa using hmem
  have hGAdj : G.Adj u w := H.1.sub.adj_sub hAdjH
  have huH : u ∈ H.1.sub.verts := H.1.sub.edge_vert hAdjH
  have hwH : w ∈ H.1.sub.verts := H.1.sub.edge_vert hAdjH.symm
  have huJ : u ∈ J.1.sub.verts := by
    simpa [J, ConnStampedSubgraph.deleteEdge, StampedSubgraph.deleteEdge] using huH
  have hwJ : w ∈ J.1.sub.verts := by
    simpa [J, ConnStampedSubgraph.deleteEdge, StampedSubgraph.deleteEdge] using hwH
  have hmiss : s(u, w) ∉ J.1.sub.edgeSet := by
    rw [he_eq]
    simp [J, ConnStampedSubgraph.deleteEdge, StampedSubgraph.deleteEdge,
      SimpleGraph.Subgraph.mem_edgeSet_deleteEdges]
  have hvlt' : v s(u, w) < s g := by simpa [he_eq] using hvlt
  have hA_J : A ≤ J.1.sub := by
    simpa [J, ConnStampedSubgraph.deleteEdge, StampedSubgraph.deleteEdge] using
      (SimpleGraph.Subgraph.le_deleteEdges_of_le_of_not_mem (H := H.1.sub) (e := e) hA heA)
  have hkJ : edgeCount (J : StampedSubgraph G S) ≤ n := by
    have hkJ_eq : edgeCount (J : StampedSubgraph G S) = edgeCount (H : StampedSubgraph G S) - 1 := by
      simpa [J, ConnStampedSubgraph.deleteEdge] using edgeCount_deleteEdge_of_mem H.1 he
    omega
  have hrankJ : stampedRank F (J : StampedSubgraph G S) =
      stampedRank F (H : StampedSubgraph G S) - 1 - (if e ∈ F then 1 else 0) := by
    simpa [J, ConnStampedSubgraph.deleteEdge] using stampedRank_deleteEdge F H he
  have hrankTarget : (1 ≤ g ∧ stampedRank F (J : StampedSubgraph G S) = g - 1) ∨
      (2 ≤ g ∧ stampedRank F (J : StampedSubgraph G S) = g - 2) := by
    by_cases heF : e ∈ F
    · have hg2 : 2 ≤ g := by
        have := two_le_stampedRank_of_cyclic_of_mem_F F H he hbr heF
        omega
      refine Or.inr ⟨hg2, ?_⟩
      rw [hrankJ, hrank]
      simp [heF]
      omega
    · have hg1 : 1 ≤ g := by
        have := one_le_stampedRank_of_cyclic F H he hbr
        omega
      refine Or.inl ⟨hg1, ?_⟩
      rw [hrankJ, hrank]
      simp [heF]
  have hstamp_ne : H.1.stamp e ≠ none := (H.1.stamp_support e).mpr he
  let l : S := Classical.choose (Option.ne_none_iff_exists'.mp hstamp_ne)
  have hl : H.1.stamp e = some l := Classical.choose_spec (Option.ne_none_iff_exists'.mp hstamp_ne)
  let hTarget : deletionTargetGood F A n g J := ⟨hA_J, hkJ, hrankTarget⟩
  have hstamp : H.1.stamp s(u, w) = some l := by simpa [he_eq] using hl
  let b : DeletionBase (G := G) (S := S) F A n g s v :=
    ⟨(J, u, w), ⟨hTarget, huJ, hwJ, hGAdj, hmiss, hvlt'⟩⟩
  refine (b, l)

lemma deletionBaseOfEdge_eq_addEdge
    (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ) (s : ℕ → ℝ) (v : Sym2 V → ℝ)
    (H : ConnStampedSubgraph G S) (e : Sym2 V)
    (hA : A ≤ H.1.sub)
    (hk : edgeCount (H : StampedSubgraph G S) ≤ n)
    (hrank : stampedRank F (H : StampedSubgraph G S) = g)
    (hecyc : e ∈ cyclicEdgesOutside A H)
    (hvlt : v e < s g) :
    H.1 = (deletionBaseOfEdge F A n g s v H e hA hk hrank hecyc hvlt).1.1.1.1.addEdge
      (deletionBaseOfEdge F A n g s v H e hA hk hrank hecyc hvlt).1.1.2.1
      (deletionBaseOfEdge F A n g s v H e hA hk hrank hecyc hvlt).1.1.2.2
      (deletionBaseOfEdge F A n g s v H e hA hk hrank hecyc hvlt).1.2.2.2.2.1
      (deletionBaseOfEdge F A n g s v H e hA hk hrank hecyc hvlt).2 := by
  classical
  set out := deletionBaseOfEdge F A n g s v H e hA hk hrank hecyc hvlt
  have hu : out.1.1.2.1 = e.out.fst := rfl
  have hw : out.1.1.2.2 = e.out.snd := rfl
  have he : e ∈ H.1.sub.edgeSet := hecyc.1
  have he_eq : s(e.out.fst, e.out.snd) = e := Sym2.mk_fst_out_snd_out e
  have hJ : out.1.1.1.1 = H.1.deleteEdge s(out.1.1.2.1, out.1.1.2.2) := by
    rw [hu, hw, he_eq]
    rfl
  have hstamp_ne : H.1.stamp e ≠ none := (H.1.stamp_support e).mpr he
  have hstamp_e : H.1.stamp e = some out.2 := by
    simp only [out, deletionBaseOfEdge]
    exact Classical.choose_spec (Option.ne_none_iff_exists'.mp hstamp_ne)
  have hstamp_out : H.1.stamp s(out.1.1.2.1, out.1.1.2.2) = some out.2 := by
    rw [hu, hw, he_eq]
    exact hstamp_e
  have h := (StampedSubgraph.addEdge_deleteEdge H.1 out.1.1.2.1 out.1.1.2.2
    out.1.2.2.2.2.1 hstamp_out).symm
  simpa [hJ] using h

abbrev DeletionDomain (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ) (s : ℕ → ℝ)
    (v : Sym2 V → ℝ) :=
  {H : ConnStampedSubgraph G S // deletionHBad F A n g s v H}

noncomputable def deletionMap (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ)
    (s : ℕ → ℝ) (v : Sym2 V → ℝ) (H : DeletionDomain (G := G) (S := S) F A n g s v) :
    DeletionBase (G := G) (S := S) F A n g s v × S :=
  let e := Classical.choose H.2
  have hspec := Classical.choose_spec H.2
  deletionBaseOfEdge F A n g s v H.1 e hspec.1 hspec.2.1 hspec.2.2.1
    hspec.2.2.2.1 hspec.2.2.2.2

lemma deletionMap_recover (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ)
    (s : ℕ → ℝ) (v : Sym2 V → ℝ) (H : DeletionDomain (G := G) (S := S) F A n g s v) :
    ((deletionMap F A n g s v H).1.1.1).addEdge
        (deletionMap F A n g s v H).1.1.2.1
        (deletionMap F A n g s v H).1.1.2.2
        (deletionMap F A n g s v H).1.2.2.1
        (deletionMap F A n g s v H).1.2.2.2.1
        (deletionMap F A n g s v H).1.2.2.2.2.1
        (deletionMap F A n g s v H).2 = H.1 := by
  classical
  set out := deletionMap F A n g s v H
  have he : Classical.choose H.2 ∈ cyclicEdgesOutside A H.1 :=
    (Classical.choose_spec H.2).2.2.2.1
  have hspec := Classical.choose_spec H.2
  have hrec := deletionBaseOfEdge_eq_addEdge F A n g s v H.1
    (Classical.choose H.2) hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2
  simp only [out, deletionMap]
  apply Subtype.ext
  exact hrec.symm

lemma deletionMap_injective (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ)
    (s : ℕ → ℝ) (v : Sym2 V → ℝ) :
    Function.Injective (deletionMap (G := G) (S := S) F A n g s v) := by
  classical
  intro H1 H2 hEq
  have hrec1 := deletionMap_recover F A n g s v H1
  have hrec2 := deletionMap_recover F A n g s v H2
  apply Subtype.ext
  calc
    H1.1 = ((deletionMap F A n g s v H1).1.1.1).addEdge
        (deletionMap F A n g s v H1).1.1.2.1
        (deletionMap F A n g s v H1).1.1.2.2
        (deletionMap F A n g s v H1).1.2.2.1
        (deletionMap F A n g s v H1).1.2.2.2.1
        (deletionMap F A n g s v H1).1.2.2.2.2.1
        (deletionMap F A n g s v H1).2 := hrec1.symm
    _ = ((deletionMap F A n g s v H2).1.1.1).addEdge
        (deletionMap F A n g s v H2).1.1.2.1
        (deletionMap F A n g s v H2).1.1.2.2
        (deletionMap F A n g s v H2).1.2.2.1
        (deletionMap F A n g s v H2).1.2.2.2.1
        (deletionMap F A n g s v H2).1.2.2.2.2.1
        (deletionMap F A n g s v H2).2 := by rw [hEq]
    _ = H2.1 := hrec2

noncomputable def deletionBaseWeight (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ)
    (s : ℕ → ℝ) (v : Sym2 V → ℝ) (W : ConnStampedSubgraph G S → ℝ)
    (b : DeletionBase (G := G) (S := S) F A n g s v × S) : ℝ :=
  W ((b.1.1.1).addEdge b.1.1.2.1 b.1.1.2.2 b.1.2.2.1 b.1.2.2.2.1
    b.1.2.2.2.2.1 b.2)

lemma deletionMap_weight (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ)
    (s : ℕ → ℝ) (v : Sym2 V → ℝ) (W : ConnStampedSubgraph G S → ℝ)
    (H : DeletionDomain (G := G) (S := S) F A n g s v) :
    deletionBaseWeight F A n g s v W (deletionMap F A n g s v H) = W H.1 := by
  classical
  unfold deletionBaseWeight
  rw [deletionMap_recover]

lemma deletionDomain_sum_le_codomain (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ)
    (s : ℕ → ℝ) (v : Sym2 V → ℝ) (W : ConnStampedSubgraph G S → ℝ)
    (hW : ∀ H, 0 ≤ W H) :
    (∑ H : DeletionDomain (G := G) (S := S) F A n g s v, W H.1) ≤
      ∑ b : DeletionBase (G := G) (S := S) F A n g s v × S,
        deletionBaseWeight F A n g s v W b := by
  classical
  apply sum_le_sum_of_injective (f := deletionMap F A n g s v)
  · exact deletionMap_injective F A n g s v
  · intro b
    unfold deletionBaseWeight
    exact hW _
  · intro H
    rw [deletionMap_weight]

lemma deletionCodomain_sum_le (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ)
    (s : ℕ → ℝ) (v : Sym2 V → ℝ) (W : ConnStampedSubgraph G S → ℝ)
    (hW : ∀ H, 0 ≤ W H) (hdel : DeletionHypothesis (G := G) (S := S) W v) :
    (∑ b : DeletionBase (G := G) (S := S) F A n g s v × S,
        deletionBaseWeight F A n g s v W b)
      ≤ s g * (∑ b : DeletionBase (G := G) (S := S) F A n g s v, W b.1.1) := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    (∑ b : DeletionBase (G := G) (S := S) F A n g s v,
        ∑ l : S, deletionBaseWeight F A n g s v W (b, l))
        ≤ ∑ b : DeletionBase (G := G) (S := S) F A n g s v,
            v s(b.1.2.1, b.1.2.2) * W b.1.1 := by
      apply Finset.sum_le_sum
      intro b _
      rcases b with ⟨⟨J, u, w⟩, hprop⟩
      rcases hprop with ⟨hTarget, hu, hw, huv, hmiss, hvlt⟩
      have hdelb := hdel J u w huv hu hw hmiss
      simpa [deletionBaseWeight] using hdelb
    _ ≤ ∑ b : DeletionBase (G := G) (S := S) F A n g s v, s g * W b.1.1 := by
      apply Finset.sum_le_sum
      intro b _
      rcases b with ⟨⟨J, u, w⟩, hprop⟩
      rcases hprop with ⟨hTarget, hu, hw, huv, hmiss, hvlt⟩
      exact mul_le_mul_of_nonneg_right (le_of_lt hvlt) (hW J)
    _ = s g * (∑ b : DeletionBase (G := G) (S := S) F A n g s v, W b.1.1) := by
      rw [Finset.mul_sum]

noncomputable def deletionBaseToTarget (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ)
    (s : ℕ → ℝ) (v : Sym2 V → ℝ)
    (b : DeletionBase (G := G) (S := S) F A n g s v) :
    DeletionTarget (G := G) (S := S) F A n g × V × V :=
  (⟨b.1.1, b.2.1⟩, b.1.2.1, b.1.2.2)

lemma deletionBaseToTarget_injective (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ)
    (s : ℕ → ℝ) (v : Sym2 V → ℝ) :
    Function.Injective (deletionBaseToTarget (G := G) (S := S) F A n g s v) := by
  intro b1 b2 h
  apply Subtype.ext
  have hJ : b1.1.1 = b2.1.1 :=
    congrArg (fun p : DeletionTarget (G := G) (S := S) F A n g × V × V => p.1.1) h
  have hu : b1.1.2.1 = b2.1.2.1 :=
    congrArg (fun p : DeletionTarget (G := G) (S := S) F A n g × V × V => p.2.1) h
  have hw : b1.1.2.2 = b2.1.2.2 :=
    congrArg (fun p : DeletionTarget (G := G) (S := S) F A n g × V × V => p.2.2) h
  exact Prod.ext hJ (Prod.ext hu hw)

noncomputable def deletionTargetWeight (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ)
    (W : ConnStampedSubgraph G S → ℝ)
    (p : DeletionTarget (G := G) (S := S) F A n g × V × V) : ℝ := by
  classical
  exact if p.2.1 ∈ p.1.1.1.sub.verts ∧ p.2.2 ∈ p.1.1.1.sub.verts
    then W p.1.1 else 0

lemma deletionBase_sum_le_target (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ)
    (s : ℕ → ℝ) (v : Sym2 V → ℝ) (W : ConnStampedSubgraph G S → ℝ)
    (hW : ∀ H, 0 ≤ W H) :
    (∑ b : DeletionBase (G := G) (S := S) F A n g s v, W b.1.1)
      ≤ ∑ p : DeletionTarget (G := G) (S := S) F A n g × V × V,
          deletionTargetWeight F A n g W p := by
  classical
  apply sum_le_sum_of_injective (f := deletionBaseToTarget F A n g s v)
  · exact deletionBaseToTarget_injective F A n g s v
  · intro p
    unfold deletionTargetWeight
    split_ifs
    · exact hW p.1.1
    · exact le_rfl
  · intro b
    rcases b with ⟨⟨J, u, w⟩, hprop⟩
    rcases hprop with ⟨hTarget, hu, hw, huv, hmiss, hvlt⟩
    simp [deletionTargetWeight, deletionBaseToTarget, hu, hw]

lemma deletionTargetWeight_sum_eq (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ)
    (W : ConnStampedSubgraph G S → ℝ) :
    (∑ p : DeletionTarget (G := G) (S := S) F A n g × V × V,
        deletionTargetWeight F A n g W p)
      = ∑ J : DeletionTarget (G := G) (S := S) F A n g,
          (Nat.card J.1.1.sub.verts : ℝ) * (Nat.card J.1.1.sub.verts : ℝ) * W J.1 := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro J _
  rw [Fintype.sum_prod_type]
  simpa [deletionTargetWeight] using
    (sum_set_indicator_pair (α := V) J.1.1.sub.verts (W J.1))

lemma deletionTarget_card_le (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ)
    (J : DeletionTarget (G := G) (S := S) F A n g) :
    Nat.card J.1.1.sub.verts ≤ n + 1 := by
  rcases J with ⟨Jc, hA, hk, hrank⟩
  have hvle := vertexCount_le_edgeCount_add_one Jc
  have hvcard : Nat.card Jc.1.sub.verts = vertexCount (Jc : StampedSubgraph G S) :=
    (vertexCount_eq_natCard (Jc : StampedSubgraph G S)).symm
  rw [hvcard]
  omega

lemma deletionTargetWeight_sum_le (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ)
    (W : ConnStampedSubgraph G S → ℝ) (hW : ∀ H, 0 ≤ W H) :
    (∑ p : DeletionTarget (G := G) (S := S) F A n g × V × V,
        deletionTargetWeight F A n g W p)
      ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) *
          ∑ J : DeletionTarget (G := G) (S := S) F A n g, W J.1 := by
  classical
  rw [deletionTargetWeight_sum_eq]
  calc
    (∑ J : DeletionTarget (G := G) (S := S) F A n g,
        (Nat.card J.1.1.sub.verts : ℝ) * (Nat.card J.1.1.sub.verts : ℝ) * W J.1)
        ≤ ∑ J : DeletionTarget (G := G) (S := S) F A n g,
            ((n : ℝ) + 1) * ((n : ℝ) + 1) * W J.1 := by
      apply Finset.sum_le_sum
      intro J _
      have hcardNat := deletionTarget_card_le F A n g J
      have hcard : (Nat.card J.1.1.sub.verts : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast hcardNat
      have hsq : (Nat.card J.1.1.sub.verts : ℝ) * (Nat.card J.1.1.sub.verts : ℝ)
          ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) := by
        nlinarith [hcard, Nat.cast_nonneg (α := ℝ) (Nat.card J.1.1.sub.verts)]
      exact mul_le_mul_of_nonneg_right hsq (hW J.1)
    _ = ((n : ℝ) + 1) * ((n : ℝ) + 1) *
          ∑ J : DeletionTarget (G := G) (S := S) F A n g, W J.1 := by
      rw [Finset.mul_sum]

lemma deletionTarget_sum_le_zInt (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ)
    (W : ConnStampedSubgraph G S → ℝ) (hW : ∀ H, 0 ≤ W H) :
    (∑ J : DeletionTarget (G := G) (S := S) F A n g, W J.1)
      ≤ specifiedRankSumInt F A W ((g : ℤ) - 1) +
          specifiedRankSumInt F A W ((g : ℤ) - 2) := by
  classical
  have h1 : (∑ J : DeletionTarget (G := G) (S := S) F A n g, W J.1)
      ≤ ∑ J : ConnStampedSubgraph G S,
          if A ≤ J.1.sub ∧ deletionRankOK F g J then W J else 0 := by
    apply sum_le_sum_of_injective (f := Subtype.val)
    · intro J₁ J₂ h
      exact Subtype.ext h
    · intro J
      by_cases h : A ≤ J.1.sub ∧ deletionRankOK F g J
      · simpa [h] using hW J
      · simp [h]
    · intro J
      rcases J with ⟨Jc, hA, hk, hrank⟩
      simp [hA, hrank]
  have h2 : (∑ J : ConnStampedSubgraph G S,
        if A ≤ J.1.sub ∧ deletionRankOK F g J then W J else 0)
      ≤ (∑ J : ConnStampedSubgraph G S,
          if A ≤ J.1.sub ∧ (stampedRank F (J : StampedSubgraph G S) : ℤ) = (g : ℤ) - 1
          then W J else 0)
        + (∑ J : ConnStampedSubgraph G S,
          if A ≤ J.1.sub ∧ (stampedRank F (J : StampedSubgraph G S) : ℤ) = (g : ℤ) - 2
          then W J else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro J _
    by_cases hcond : A ≤ J.1.sub ∧ deletionRankOK F g J
    · have hA := hcond.1
      have hOK := hcond.2
      rcases hOK with ⟨hg1, hrg1⟩ | ⟨hg2, hrg2⟩
      · have hint : (stampedRank F (J : StampedSubgraph G S) : ℤ) = (g : ℤ) - 1 := by
          omega
        have h1' : A ≤ J.1.sub ∧
            (stampedRank F (J : StampedSubgraph G S) : ℤ) = (g : ℤ) - 1 := ⟨hA, hint⟩
        have h2' : ¬ (A ≤ J.1.sub ∧
            (stampedRank F (J : StampedSubgraph G S) : ℤ) = (g : ℤ) - 2) := by
          intro h
          omega
        rw [if_pos hcond, if_pos h1', if_neg h2']
        simp
      · have hint : (stampedRank F (J : StampedSubgraph G S) : ℤ) = (g : ℤ) - 2 := by
          omega
        have h2' : A ≤ J.1.sub ∧
            (stampedRank F (J : StampedSubgraph G S) : ℤ) = (g : ℤ) - 2 := ⟨hA, hint⟩
        have h1' : ¬ (A ≤ J.1.sub ∧
            (stampedRank F (J : StampedSubgraph G S) : ℤ) = (g : ℤ) - 1) := by
          intro h
          omega
        rw [if_pos hcond, if_neg h1', if_pos h2']
        simp
    · have hnonneg :
          0 ≤ (if A ≤ J.1.sub ∧
                (stampedRank F (J : StampedSubgraph G S) : ℤ) = (g : ℤ) - 1
              then W J else 0) +
              (if A ≤ J.1.sub ∧
                (stampedRank F (J : StampedSubgraph G S) : ℤ) = (g : ℤ) - 2
              then W J else 0) := by
        split_ifs <;> simp [hW J]
      simpa [hcond] using hnonneg
  have z1 := sum_rankInt_le_specifiedRankSumInt F A W ((g : ℤ) - 1)
  have z2 := sum_rankInt_le_specifiedRankSumInt F A W ((g : ℤ) - 2)
  calc
    (∑ J : DeletionTarget (G := G) (S := S) F A n g, W J.1)
        ≤ ∑ J : ConnStampedSubgraph G S,
            if A ≤ J.1.sub ∧ deletionRankOK F g J then W J else 0 := h1
    _ ≤ (∑ J : ConnStampedSubgraph G S,
            if A ≤ J.1.sub ∧ (stampedRank F (J : StampedSubgraph G S) : ℤ) = (g : ℤ) - 1
            then W J else 0)
          + (∑ J : ConnStampedSubgraph G S,
            if A ≤ J.1.sub ∧ (stampedRank F (J : StampedSubgraph G S) : ℤ) = (g : ℤ) - 2
            then W J else 0) := h2
    _ ≤ specifiedRankSumInt F A W ((g : ℤ) - 1) +
          specifiedRankSumInt F A W ((g : ℤ) - 2) := add_le_add z1 z2

lemma deletionFixedRankWeight_le (F : Finset (Sym2 V)) (A : G.Subgraph) (n g : ℕ)
    (s : ℕ → ℝ) (v : Sym2 V → ℝ) (W : ConnStampedSubgraph G S → ℝ)
    (hW : ∀ H, 0 ≤ W H) (hsg : 0 ≤ s g)
    (hdel : DeletionHypothesis (G := G) (S := S) W v) :
    (∑ H : ConnStampedSubgraph G S,
      if deletionHBad F A n g s v H then W H else 0)
      ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) * s g *
          (specifiedRankSumInt F A W ((g : ℤ) - 1) +
            specifiedRankSumInt F A W ((g : ℤ) - 2)) := by
  classical
  rw [sum_indicator_eq_sum_subtype (p := deletionHBad F A n g s v) (f := W)]
  calc
    (∑ H : DeletionDomain (G := G) (S := S) F A n g s v, W H.1)
        ≤ ∑ b : DeletionBase (G := G) (S := S) F A n g s v × S,
            deletionBaseWeight F A n g s v W b :=
      deletionDomain_sum_le_codomain F A n g s v W hW
    _ ≤ s g * (∑ b : DeletionBase (G := G) (S := S) F A n g s v, W b.1.1) :=
      deletionCodomain_sum_le F A n g s v W hW hdel
    _ ≤ s g * (∑ p : DeletionTarget (G := G) (S := S) F A n g × V × V,
          deletionTargetWeight F A n g W p) := by
      exact mul_le_mul_of_nonneg_left (deletionBase_sum_le_target F A n g s v W hW) hsg
    _ ≤ s g * (((n : ℝ) + 1) * ((n : ℝ) + 1) *
          ∑ J : DeletionTarget (G := G) (S := S) F A n g, W J.1) := by
      exact mul_le_mul_of_nonneg_left (deletionTargetWeight_sum_le F A n g W hW) hsg
    _ ≤ s g * (((n : ℝ) + 1) * ((n : ℝ) + 1) *
          (specifiedRankSumInt F A W ((g : ℤ) - 1) +
            specifiedRankSumInt F A W ((g : ℤ) - 2))) := by
      have hC : 0 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) := by positivity
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (deletionTarget_sum_le_zInt F A n g W hW) hC) hsg
    _ = ((n : ℝ) + 1) * ((n : ℝ) + 1) * s g *
          (specifiedRankSumInt F A W ((g : ℤ) - 1) +
            specifiedRankSumInt F A W ((g : ℤ) - 2)) := by ring

lemma selectionDelWeight_le (F : Finset (Sym2 V)) (A : G.Subgraph) (R n : ℕ)
    (s : ℕ → ℝ) (v : Sym2 V → ℝ) (W : ConnStampedSubgraph G S → ℝ) (a : ℕ → ℝ)
    (ha : ∀ g, 0 ≤ a g) (hW : ∀ H, 0 ≤ W H) (hs : ∀ g, 0 ≤ s g)
    (hdel : DeletionHypothesis (G := G) (S := S) W v) :
    (∑ H : ConnStampedSubgraph G S,
      if selectionDelBad F A R n s v H
      then a (stampedRank F (H : StampedSubgraph G S)) * W H else 0)
      ≤ ∑ g ∈ Finset.range (R + 1), a g *
          (((n : ℝ) + 1) * ((n : ℝ) + 1) * s g *
            (specifiedRankSumInt F A W ((g : ℤ) - 1) +
              specifiedRankSumInt F A W ((g : ℤ) - 2))) := by
  classical
  have hpoint : ∀ H : ConnStampedSubgraph G S,
      (if selectionDelBad F A R n s v H
        then a (stampedRank F (H : StampedSubgraph G S)) * W H else 0)
      ≤ ∑ g ∈ Finset.range (R + 1),
          if deletionHBad F A n g s v H then a g * W H else 0 := by
    intro H
    by_cases hsel : selectionDelBad F A R n s v H
    · have hsel' := hsel
      let g := stampedRank F (H : StampedSubgraph G S)
      rcases hsel with ⟨hA, hk, hR, e, hecyc, hvlt⟩
      have hgmem : g ∈ Finset.range (R + 1) := by
        simp only [Finset.mem_range]
        omega
      have hdelbad : deletionHBad F A n g s v H := by
        refine ⟨e, hA, hk, ?_, hecyc, ?_⟩
        · rfl
        · simpa [g] using hvlt
      have hnonneg : ∀ g' ∈ Finset.range (R + 1),
          0 ≤ (if deletionHBad F A n g' s v H then a g' * W H else 0) := by
        intro g' _
        split_ifs
        · exact mul_nonneg (ha g') (hW H)
        · exact le_rfl
      have hsingle := Finset.single_le_sum hnonneg hgmem
      have hlit : a g * W H ≤
          ∑ g' ∈ Finset.range (R + 1),
            if deletionHBad F A n g' s v H then a g' * W H else 0 := by
        simpa [hdelbad] using hsingle
      simpa [hsel', g] using hlit
    · have hnonneg : 0 ≤
          ∑ g ∈ Finset.range (R + 1),
            if deletionHBad F A n g s v H then a g * W H else 0 := by
        apply Finset.sum_nonneg
        intro g _
        split_ifs
        · exact mul_nonneg (ha g) (hW H)
        · exact le_rfl
      simpa [hsel] using hnonneg
  calc
    (∑ H : ConnStampedSubgraph G S,
      if selectionDelBad F A R n s v H
      then a (stampedRank F (H : StampedSubgraph G S)) * W H else 0)
        ≤ ∑ H : ConnStampedSubgraph G S,
            ∑ g ∈ Finset.range (R + 1),
              if deletionHBad F A n g s v H then a g * W H else 0 :=
      Finset.sum_le_sum (fun H _ => hpoint H)
    _ = ∑ g ∈ Finset.range (R + 1),
          ∑ H : ConnStampedSubgraph G S,
            if deletionHBad F A n g s v H then a g * W H else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ g ∈ Finset.range (R + 1), a g *
          ∑ H : ConnStampedSubgraph G S,
            if deletionHBad F A n g s v H then W H else 0 := by
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro H _
      split_ifs <;> ring
    _ ≤ ∑ g ∈ Finset.range (R + 1), a g *
          (((n : ℝ) + 1) * ((n : ℝ) + 1) * s g *
            (specifiedRankSumInt F A W ((g : ℤ) - 1) +
              specifiedRankSumInt F A W ((g : ℤ) - 2))) := by
      apply Finset.sum_le_sum
      intro g _
      have hdelg := deletionFixedRankWeight_le F A n g s v W hW (hs g) hdel
      exact mul_le_mul_of_nonneg_left hdelg (ha g)

lemma selectionBad_support {F : Finset (Sym2 V)} {A : G.Subgraph} {R n : ℕ}
    {W : ConnStampedSubgraph G S → ℝ} {T : ℕ → ℕ → ℝ} {s : ℕ → ℝ}
    {v : Sym2 V → ℝ} {H : ConnStampedSubgraph G S}
    (h : selectionBad F A R n W T s v H) :
    A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G S) ≤ R := by
  rcases h with h | h
  · exact ⟨h.1, h.2.2.1⟩
  · exact ⟨h.1, h.2.2.1⟩

lemma selectionBadMass_eq_weight_div (F : Finset (Sym2 V)) (A : G.Subgraph) (R n : ℕ)
    (a : ℕ → ℝ) (W : ConnStampedSubgraph G S → ℝ) (T : ℕ → ℕ → ℝ)
    (s : ℕ → ℝ) (v : Sym2 V → ℝ) :
    selectionBadMass F A R n a W T s v =
      (∑ H : ConnStampedSubgraph G S,
        if selectionBad F A R n W T s v H then
          a (stampedRank F (H : StampedSubgraph G S)) * W H else 0) /
        selectionZ F A R a W := by
  classical
  have hterm : ∀ H : ConnStampedSubgraph G S,
      (if selectionBad F A R n W T s v H then
          selectionMass F A R a W H else 0) =
        (if selectionBad F A R n W T s v H then
          a (stampedRank F (H : StampedSubgraph G S)) * W H else 0) /
          selectionZ F A R a W := by
    intro H
    by_cases h : selectionBad F A R n W T s v H
    · have hsup := selectionBad_support h
      unfold selectionMass
      rw [if_pos hsup]
      simp [h]
    · simp [h]
  unfold selectionBadMass
  calc
    (∑ H : ConnStampedSubgraph G S,
        if selectionBad F A R n W T s v H then
          selectionMass F A R a W H else 0)
        = ∑ H : ConnStampedSubgraph G S,
            (if selectionBad F A R n W T s v H then
              a (stampedRank F (H : StampedSubgraph G S)) * W H else 0) /
              selectionZ F A R a W := by
      apply Finset.sum_congr rfl
      intro H _
      exact hterm H
    _ = (∑ H : ConnStampedSubgraph G S,
          if selectionBad F A R n W T s v H then
            a (stampedRank F (H : StampedSubgraph G S)) * W H else 0) /
          selectionZ F A R a W := by
      rw [Finset.sum_div]

lemma selectionBadWeight_le_ext_add_del (F : Finset (Sym2 V)) (A : G.Subgraph) (R n : ℕ)
    (a : ℕ → ℝ) (W : ConnStampedSubgraph G S → ℝ) (T : ℕ → ℕ → ℝ)
    (s : ℕ → ℝ) (v : Sym2 V → ℝ)
    (ha : ∀ g, 0 ≤ a g) (hW : ∀ H, 0 ≤ W H) :
    (∑ H : ConnStampedSubgraph G S,
      if selectionBad F A R n W T s v H then
        a (stampedRank F (H : StampedSubgraph G S)) * W H else 0)
      ≤ (∑ H : ConnStampedSubgraph G S,
          if selectionExtBad F A R n W T H then
            a (stampedRank F (H : StampedSubgraph G S)) * W H else 0)
        + (∑ H : ConnStampedSubgraph G S,
          if selectionDelBad F A R n s v H then
            a (stampedRank F (H : StampedSubgraph G S)) * W H else 0) := by
  classical
  have hpoint : ∀ H : ConnStampedSubgraph G S,
      (if selectionBad F A R n W T s v H then
          a (stampedRank F (H : StampedSubgraph G S)) * W H else 0)
      ≤ (if selectionExtBad F A R n W T H then
            a (stampedRank F (H : StampedSubgraph G S)) * W H else 0)
        + (if selectionDelBad F A R n s v H then
            a (stampedRank F (H : StampedSubgraph G S)) * W H else 0) := by
    intro H
    by_cases hE : selectionExtBad F A R n W T H
    · by_cases hD : selectionDelBad F A R n s v H
      · have hbad : selectionBad F A R n W T s v H := Or.inl hE
        have hnonneg : 0 ≤ a (stampedRank F (H : StampedSubgraph G S)) * W H :=
          mul_nonneg (ha _) (hW H)
        simp [hbad, hE, hD]
        linarith [hnonneg]
      · have hbad : selectionBad F A R n W T s v H := Or.inl hE
        simp [hbad, hE, hD]
    · by_cases hD : selectionDelBad F A R n s v H
      · have hbad : selectionBad F A R n W T s v H := Or.inr hD
        simp [hbad, hE, hD]
      · have hbad : ¬ selectionBad F A R n W T s v H := by
          intro h
          rcases h with h | h
          · exact hE h
          · exact hD h
        simp [hbad, hE, hD]
  calc
    (∑ H : ConnStampedSubgraph G S,
      if selectionBad F A R n W T s v H then
        a (stampedRank F (H : StampedSubgraph G S)) * W H else 0)
        ≤ ∑ H : ConnStampedSubgraph G S,
            ((if selectionExtBad F A R n W T H then
                a (stampedRank F (H : StampedSubgraph G S)) * W H else 0) +
              (if selectionDelBad F A R n s v H then
                a (stampedRank F (H : StampedSubgraph G S)) * W H else 0)) :=
      Finset.sum_le_sum (fun H _ => hpoint H)
    _ = (∑ H : ConnStampedSubgraph G S,
            if selectionExtBad F A R n W T H then
              a (stampedRank F (H : StampedSubgraph G S)) * W H else 0)
        + (∑ H : ConnStampedSubgraph G S,
            if selectionDelBad F A R n s v H then
              a (stampedRank F (H : StampedSubgraph G S)) * W H else 0) := by
      rw [Finset.sum_add_distrib]

/-- Theorem "Selection by extension and deletion" of Section 2.7. -/
theorem selection_by_extension_and_deletion
    (F : Finset (Sym2 V)) (hF : (F : Set (Sym2 V)) ⊆ G.edgeSet)
    (A : G.Subgraph) (R n : ℕ) (hn : 1 ≤ n)
    (a : ℕ → ℝ) (ha : ∀ g, 0 ≤ a g)
    (W : ConnStampedSubgraph G S → ℝ) (hW : ∀ H, 0 ≤ W H)
    (hZ : 0 < selectionZ F A R a W)
    (T : ℕ → ℕ → ℝ) (hT : ∀ g j, 0 < T g j)
    (s : ℕ → ℝ) (hs : ∀ g, 0 ≤ s g)
    (v : Sym2 V → ℝ) (hv : ∀ e, 0 < v e)
    (hdel : DeletionHypothesis (G := G) (S := S) W v) :
    selectionBadMass F A R n a W T s v ≤ selectionBound F A R n a W T s := by
  classical
  let extTerm : ℕ → ℝ := fun g =>
    ((n : ℝ) + 1) * 2 ^ n *
      ∑ j ∈ Finset.range (R - g + 1),
        specifiedRankSum F A W (g + j) / T g j
  let delTerm : ℕ → ℝ := fun g =>
    ((n : ℝ) + 1) ^ 2 * s g *
      (specifiedRankSumInt F A W ((g : ℤ) - 1) +
        specifiedRankSumInt F A W ((g : ℤ) - 2))
  have hext :
      (∑ H : ConnStampedSubgraph G S,
        if selectionExtBad F A R n W T H then
          a (stampedRank F (H : StampedSubgraph G S)) * W H else 0)
        ≤ ∑ g ∈ Finset.range (R + 1), a g * extTerm g := by
    simpa [extTerm] using
      (selectionExtWeight_le (F := F) (A := A) (R := R) (n := n)
        (a := a) (W := W) (T := T) ha hW hn hT)
  have hdelw :
      (∑ H : ConnStampedSubgraph G S,
        if selectionDelBad F A R n s v H then
          a (stampedRank F (H : StampedSubgraph G S)) * W H else 0)
        ≤ ∑ g ∈ Finset.range (R + 1), a g * delTerm g := by
    simpa [delTerm, pow_two, mul_assoc] using
      (selectionDelWeight_le F A R n s v W a ha hW hs hdel)
  have hsplit := selectionBadWeight_le_ext_add_del F A R n a W T s v ha hW
  have hweight_le :
      (∑ H : ConnStampedSubgraph G S,
        if selectionBad F A R n W T s v H then
          a (stampedRank F (H : StampedSubgraph G S)) * W H else 0)
        ≤ (∑ g ∈ Finset.range (R + 1), a g * extTerm g) +
          (∑ g ∈ Finset.range (R + 1), a g * delTerm g) :=
    hsplit.trans (add_le_add hext hdelw)
  have hRHS_eq :
      (∑ g ∈ Finset.range (R + 1), a g * extTerm g) +
        (∑ g ∈ Finset.range (R + 1), a g * delTerm g)
      = ∑ g ∈ Finset.range (R + 1), a g * (extTerm g + delTerm g) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    ring
  have hZ_nonneg : 0 ≤ 1 / selectionZ F A R a W :=
    one_div_nonneg.mpr (le_of_lt hZ)
  calc
    selectionBadMass F A R n a W T s v
        = (1 / selectionZ F A R a W) *
            (∑ H : ConnStampedSubgraph G S,
              if selectionBad F A R n W T s v H then
                a (stampedRank F (H : StampedSubgraph G S)) * W H else 0) := by
      rw [selectionBadMass_eq_weight_div]
      ring
    _ ≤ (1 / selectionZ F A R a W) *
          ((∑ g ∈ Finset.range (R + 1), a g * extTerm g) +
            (∑ g ∈ Finset.range (R + 1), a g * delTerm g)) :=
      mul_le_mul_of_nonneg_left hweight_le hZ_nonneg
    _ = selectionBound F A R n a W T s := by
      rw [hRHS_eq]
      simp [selectionBound, extTerm, delTerm]

/-- Theorem C, moreover: when every deletion threshold vanishes, the extension bound
does not use the deletion hypothesis. -/
theorem selection_by_extension_when_thresholds_vanish
    (F : Finset (Sym2 V)) (hF : (F : Set (Sym2 V)) ⊆ G.edgeSet)
    (A : G.Subgraph) (R n : ℕ) (hn : 1 ≤ n)
    (a : ℕ → ℝ) (ha : ∀ g, 0 ≤ a g)
    (W : ConnStampedSubgraph G S → ℝ) (hW : ∀ H, 0 ≤ W H)
    (hZ : 0 < selectionZ F A R a W)
    (T : ℕ → ℕ → ℝ) (hT : ∀ g j, 0 < T g j)
    (s : ℕ → ℝ) (hs : ∀ g, s g = 0)
    (v : Sym2 V → ℝ) (hv : ∀ e, 0 < v e) :
    selectionBadMass F A R n a W T s v ≤ selectionBound F A R n a W T s := by
  classical
  have hdel_false : ∀ H : ConnStampedSubgraph G S, ¬ selectionDelBad F A R n s v H := by
    intro H hbad
    obtain ⟨e, -, hvlt⟩ := hbad.2.2.2
    have hlt : v e < 0 := by simpa [hs] using hvlt
    exact lt_irrefl (v e) (lt_of_lt_of_le hlt (hv e).le)
  have hbad_iff : ∀ H, selectionBad F A R n W T s v H ↔
      selectionExtBad F A R n W T H := by
    intro H
    constructor
    · rintro (hext | hdel)
      · exact hext
      · exact absurd hdel (hdel_false H)
    · exact Or.inl
  let extTerm : ℕ → ℝ := fun g =>
    ((n : ℝ) + 1) * 2 ^ n *
      ∑ j ∈ Finset.range (R - g + 1),
        specifiedRankSum F A W (g + j) / T g j
  have hext :
      (∑ H : ConnStampedSubgraph G S,
        if selectionExtBad F A R n W T H then
          a (stampedRank F (H : StampedSubgraph G S)) * W H else 0)
        ≤ ∑ g ∈ Finset.range (R + 1), a g * extTerm g := by
    simpa [extTerm] using
      (selectionExtWeight_le (F := F) (A := A) (R := R) (n := n)
        (a := a) (W := W) (T := T) ha hW hn hT)
  have hsum_eq :
      (∑ H : ConnStampedSubgraph G S,
        if selectionBad F A R n W T s v H then
          a (stampedRank F (H : StampedSubgraph G S)) * W H else 0) =
      (∑ H : ConnStampedSubgraph G S,
        if selectionExtBad F A R n W T H then
          a (stampedRank F (H : StampedSubgraph G S)) * W H else 0) := by
    apply Finset.sum_congr rfl
    intro H _
    by_cases hb : selectionBad F A R n W T s v H
    · have he : selectionExtBad F A R n W T H := (hbad_iff H).mp hb
      simp [hb, he]
    · have he : ¬ selectionExtBad F A R n W T H := by
        intro hext
        exact hb ((hbad_iff H).mpr hext)
      simp [hb, he]
  have hZ_nonneg : 0 ≤ 1 / selectionZ F A R a W :=
    one_div_nonneg.mpr (le_of_lt hZ)
  have hweight_le :
      (∑ H : ConnStampedSubgraph G S,
        if selectionBad F A R n W T s v H then
          a (stampedRank F (H : StampedSubgraph G S)) * W H else 0)
        ≤ ∑ g ∈ Finset.range (R + 1), a g * extTerm g :=
    le_trans (le_of_eq hsum_eq) hext
  have hdel0 : ∀ g, ((n : ℝ) + 1) ^ 2 * s g *
      (specifiedRankSumInt F A W ((g : ℤ) - 1) +
        specifiedRankSumInt F A W ((g : ℤ) - 2)) = 0 := by
    intro g
    simp [hs]
  calc
    selectionBadMass F A R n a W T s v
        = (1 / selectionZ F A R a W) *
            (∑ H : ConnStampedSubgraph G S,
              if selectionBad F A R n W T s v H then
                a (stampedRank F (H : StampedSubgraph G S)) * W H else 0) := by
      rw [selectionBadMass_eq_weight_div]
      ring
    _ ≤ (1 / selectionZ F A R a W) *
          (∑ g ∈ Finset.range (R + 1), a g * extTerm g) :=
      mul_le_mul_of_nonneg_left hweight_le hZ_nonneg
    _ = selectionBound F A R n a W T s := by
      rw [selectionBound]
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      have hzero := hdel0 g
      simp [extTerm, hzero]

end Section2
end CoulombR3
