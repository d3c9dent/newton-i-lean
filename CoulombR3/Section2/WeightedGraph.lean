import Mathlib

/-!
# Section 2.7: Abstract weighted graphs

This file sets up the finite stamped-graph framework of Section 2.7 of
*The mean-field limit for the three-dimensional Coulomb system with independent initial data*.

The paper works with a finite simple ambient graph, a finite set of stamps on each edge, and
a distinguished set of ambient edges `F`.  A stamped subgraph is an ordinary subgraph together
with a stamp on every one of its edges; stamps are inherited by subgraphs.  We represent it by
the underlying `SimpleGraph.Subgraph` and a function assigning `Option S` to every ambient edge,
with support exactly the edge set of the underlying subgraph.  This gives a unique representation
and hence a finite type of stamped subgraphs.

Definitions:
- `StampedSubgraph`, `IsConnected`, `ConnStampedSubgraph`,
- `edgeCount`, `vertexCount`, `distinguishedCount`, `stampedRank`,
- `IsExactCover`, `SatisfiesExactCover`, `penalizedWeight`, `rankSum`.

The names `StampedSubgraph`, `stampedRank`, etc. are local to `CoulombR3.Section2`.
-/

open scoped BigOperators
open Set

namespace CoulombR3
namespace Section2

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A finite stamped subgraph of the finite simple ambient graph `G`.

`sub` is the underlying ordinary subgraph, `stamp` assigns either no stamp (`none`) or one
of the finitely many possible stamps to each ambient edge, and `stamp_support` says that
the stamped edges are precisely the edges of `sub`. -/
@[ext]
structure StampedSubgraph {V : Type*} (G : SimpleGraph V) (S : Type*) where
  sub : G.Subgraph
  stamp : Sym2 V → Option S
  stamp_support : ∀ e, stamp e ≠ none ↔ e ∈ sub.edgeSet

namespace StampedSubgraph

variable {V : Type*} {S : Type*} {G : SimpleGraph V} {H J : StampedSubgraph G S}

/-- An edge belongs to the stamped graph iff it has a stamp. -/
lemma stamp_ne_none_iff (H : StampedSubgraph G S) (e : Sym2 V) :
    H.stamp e ≠ none ↔ e ∈ H.sub.edgeSet :=
  H.stamp_support e

lemma stamp_eq_none_of_not_mem (H : StampedSubgraph G S) {e : Sym2 V}
    (he : e ∉ H.sub.edgeSet) : H.stamp e = none := by
  by_contra h
  exact he ((H.stamp_support e).mp h)

lemma mem_edgeSet_of_stamp_eq_some {H : StampedSubgraph G S} {e : Sym2 V} {l : S}
    (h : H.stamp e = some l) : e ∈ H.sub.edgeSet :=
  (H.stamp_support e).mp (by simp [h])

/-- Containment of stamped subgraphs: the underlying subgraph is contained and the stamps on
the edges of the smaller graph are inherited unchanged. -/
def IsSubgraph (H J : StampedSubgraph G S) : Prop :=
  H.sub ≤ J.sub ∧ ∀ e, H.stamp e ≠ none → J.stamp e = H.stamp e

instance : LE (StampedSubgraph G S) where
  le := IsSubgraph

lemma le_def : H ≤ J ↔ H.sub ≤ J.sub ∧ ∀ e, H.stamp e ≠ none → J.stamp e = H.stamp e :=
  Iff.rfl

lemma le_refl : H ≤ H := ⟨le_rfl, fun _ _ => rfl⟩

lemma le_trans {H J K : StampedSubgraph G S} (h₁ : H ≤ J) (h₂ : J ≤ K) : H ≤ K :=
  ⟨h₁.1.trans h₂.1, fun e he => by
    rw [h₂.2 e (by rw [h₁.2 e he]; exact he), h₁.2 e he]⟩

lemma antisymm {H J : StampedSubgraph G S} (h₁ : H ≤ J) (h₂ : J ≤ H) : H = J := by
  apply StampedSubgraph.ext
  · exact le_antisymm h₁.1 h₂.1
  · funext e
    by_cases he : H.stamp e = none
    · have he' : e ∉ H.sub.edgeSet := by
        intro h
        exact (H.stamp_support e).mpr h he
      have hmem : e ∉ J.sub.edgeSet := by
        intro h
        exact he' ((SimpleGraph.Subgraph.edgeSet_mono h₂.1) h)
      rw [he, J.stamp_eq_none_of_not_mem hmem]
    · have hJ : J.stamp e = H.stamp e := h₁.2 e he
      exact hJ.symm

/-- A stamped subgraph is connected when its underlying ordinary subgraph is connected. -/
def IsConnected (H : StampedSubgraph G S) : Prop :=
  H.sub.Connected

lemma isConnected_iff (H : StampedSubgraph G S) :
    H.IsConnected ↔ H.sub.Connected := Iff.rfl

end StampedSubgraph

/-- Connected stamped subgraphs of the ambient graph. -/
abbrev ConnStampedSubgraph (G : SimpleGraph V) (S : Type*) :=
  {H : StampedSubgraph G S // H.IsConnected}

namespace ConnStampedSubgraph

/-- Package a connected stamped subgraph. -/
def mk (H : StampedSubgraph G S) (hH : H.IsConnected) : ConnStampedSubgraph G S := ⟨H, hH⟩

@[simp]
lemma mk_val (H : StampedSubgraph G S) (hH : H.IsConnected) :
    (mk H hH : StampedSubgraph G S) = H := rfl

instance : Coe (ConnStampedSubgraph G S) (StampedSubgraph G S) :=
  ⟨Subtype.val⟩

lemma le_def {H J : ConnStampedSubgraph G S} :
    (H : StampedSubgraph G S) ≤ J ↔
      H.1.sub ≤ J.1.sub ∧ ∀ e, H.1.stamp e ≠ none → J.1.stamp e = H.1.stamp e :=
  Iff.rfl

end ConnStampedSubgraph

/-! ### Finite types of (connected) stamped subgraphs -/

/-- Equivalence between stamped subgraphs and the corresponding subtype of pairs
`(underlying subgraph, stamp function)`. -/
def stampedSubgraphEquiv :
    StampedSubgraph G S ≃
      {p : G.Subgraph × (Sym2 V → Option S) //
        ∀ e, p.2 e ≠ none ↔ e ∈ p.1.edgeSet} where
  toFun H := ⟨(H.sub, H.stamp), H.stamp_support⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv H := by cases H; rfl
  right_inv p := by cases p with
    | mk p hp => cases p; rfl

noncomputable instance instFintypeStampedSubgraph : Fintype (StampedSubgraph G S) := by
  classical
  letI : Fintype
      {p : G.Subgraph × (Sym2 V → Option S) //
        ∀ e, p.2 e ≠ none ↔ e ∈ p.1.edgeSet} := Subtype.fintype _
  exact Fintype.ofEquiv _ (stampedSubgraphEquiv (G := G) (S := S)).symm

noncomputable instance instFintypeConnStampedSubgraph :
    Fintype (ConnStampedSubgraph G S) := by
  classical
  exact Fintype.ofFinite _

/-! ### Edge count, vertex count, and rank -/

/-- Number `k(H)` of edges of a stamped subgraph. -/
noncomputable def edgeCount (H : StampedSubgraph G S) : ℕ :=
  H.sub.edgeSet.ncard

/-- The edge set of a stamped subgraph as a `Finset`. -/
noncomputable def edgeFinset (H : StampedSubgraph G S) : Finset (Sym2 V) :=
  (Set.toFinite H.sub.edgeSet).toFinset

/-- Number `|V(H)|` of vertices of a stamped subgraph. -/
noncomputable def vertexCount (H : StampedSubgraph G S) : ℕ :=
  H.sub.verts.ncard

lemma vertexCount_eq_natCard (H : StampedSubgraph G S) :
    vertexCount H = Nat.card H.sub.verts := by
  rw [vertexCount]
  simp

/-- Number `|E(H) ∩ F|` of distinguished edges of a stamped subgraph. -/
noncomputable def distinguishedCount (F : Finset (Sym2 V)) (H : StampedSubgraph G S) : ℕ :=
  (H.sub.edgeSet ∩ (F : Set (Sym2 V))).ncard

/-- The rank `g(H) = k(H) - |V(H)| + 1 + |E(H) ∩ F|` of a stamped subgraph. -/
noncomputable def stampedRank (F : Finset (Sym2 V)) (H : StampedSubgraph G S) : ℕ :=
  edgeCount H + 1 + distinguishedCount F H - vertexCount H

lemma edgeCount_eq_ncard (H : StampedSubgraph G S) :
    edgeCount H = H.sub.edgeSet.ncard := rfl

@[simp]
lemma mem_edgeFinset {H : StampedSubgraph G S} {e : Sym2 V} :
    e ∈ edgeFinset H ↔ e ∈ H.sub.edgeSet := by
  simp [edgeFinset]

lemma edgeCount_eq_card_edgeFinset (H : StampedSubgraph G S) :
    edgeCount H = (edgeFinset H).card := by
  rw [edgeCount, edgeFinset]
  exact Set.ncard_eq_toFinset_card _ _

lemma vertexCount_eq_ncard (H : StampedSubgraph G S) :
    vertexCount H = H.sub.verts.ncard := rfl

lemma stampedRank_eq (F : Finset (Sym2 V)) (H : StampedSubgraph G S) :
    stampedRank F H =
      edgeCount H + 1 + distinguishedCount F H - vertexCount H := rfl

/-- The rank does not see the stamps, only the underlying edge set and `F`. -/
lemma stampedRank_congr_sub {F : Finset (Sym2 V)} {H J : StampedSubgraph G S}
    (h : H.sub = J.sub) : stampedRank F H = stampedRank F J := by
  simp only [stampedRank, edgeCount, vertexCount, distinguishedCount, h]

/-! ### Basic cardinality lemmas -/

/-- The cardinality of the edge set of a subgraph is the same whether it is computed on the
subgraph's own vertex set or in the ambient graph. -/
lemma coe_edgeSet_ncard (H : G.Subgraph) :
    H.coe.edgeSet.ncard = H.edgeSet.ncard := by
  have hinj : Function.Injective (Sym2.map (fun x : H.verts => (x : V))) :=
    Sym2.map.injective Subtype.val_injective
  calc
    H.coe.edgeSet.ncard = (H.coe.edgeSet.encard).toNat := Set.ncard_def _
    _ = ((Sym2.map (fun x : H.verts => (x : V)) '' H.coe.edgeSet).encard).toNat := by
      rw [hinj.encard_image]
    _ = (Sym2.map (fun x : H.verts => (x : V)) '' H.coe.edgeSet).ncard :=
      (Set.ncard_def _).symm
    _ = H.edgeSet.ncard := by rw [H.image_coe_edgeSet_coe]

lemma edgeCount_le_of_le {H J : StampedSubgraph G S} (h : H ≤ J) :
    edgeCount H ≤ edgeCount J := by
  exact Set.ncard_le_ncard (SimpleGraph.Subgraph.edgeSet_mono h.1) (Set.toFinite _)

lemma edgeFinset_subset_of_le {H J : StampedSubgraph G S} (h : H ≤ J) :
    edgeFinset H ⊆ edgeFinset J := by
  intro e he
  rw [mem_edgeFinset] at he ⊢
  exact SimpleGraph.Subgraph.edgeSet_mono h.1 he

lemma coe_edgeSet_natCard (H : G.Subgraph) :
    Nat.card H.coe.edgeSet = Nat.card H.edgeSet := by
  rw [← Set.ncard_ofPred (fun e : Sym2 H.verts => e ∈ H.coe.edgeSet),
    ← Set.ncard_ofPred (fun e : Sym2 V => e ∈ H.edgeSet)]
  exact coe_edgeSet_ncard H

/-- For a connected stamped subgraph, `|V(H)| ≤ k(H) + 1`. -/
lemma vertexCount_le_edgeCount_add_one (H : ConnStampedSubgraph G S) :
    vertexCount (H : StampedSubgraph G S) ≤ edgeCount (H : StampedSubgraph G S) + 1 := by
  have hc : H.1.sub.coe.Connected := H.2.coe
  have h := hc.card_vert_le_card_edgeSet_add_one
  have hv : vertexCount (H : StampedSubgraph G S) = Nat.card H.1.sub.verts := by
    rw [vertexCount]
    simp
  have he : edgeCount (H : StampedSubgraph G S) = Nat.card H.1.sub.edgeSet := by
    rw [edgeCount]
    simp
  rw [hv, he]
  calc
    Nat.card H.1.sub.verts ≤ Nat.card H.1.sub.coe.edgeSet + 1 := h
    _ = Nat.card H.1.sub.edgeSet + 1 := by rw [coe_edgeSet_natCard]

lemma verts_eq_support_of_connected_of_edgeSet_nonempty (H : StampedSubgraph G S)
    (hc : H.IsConnected) (he : H.sub.edgeSet.Nonempty) :
    H.sub.verts = H.sub.support := by
  refine Set.Subset.antisymm ?_ H.sub.support_subset_verts
  haveI : Nontrivial H.sub.verts := by
    rcases he with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.sub.Adj a b := by simpa using he
      refine ⟨⟨a, H.sub.edge_vert hab⟩, ⟨b, H.sub.edge_vert hab.symm⟩, ?_⟩
      intro h
      have hval : a = b := congrArg Subtype.val h
      exact G.irrefl (hval ▸ H.sub.adj_sub hab)
  intro v hv
  have hsupp : H.sub.coe.support = Set.univ := hc.coe.preconnected.support_eq_univ
  have hmem : (⟨v, hv⟩ : H.sub.verts) ∈ H.sub.coe.support := by
    rw [hsupp]
    exact Set.mem_univ _
  rw [SimpleGraph.mem_support] at hmem
  rcases hmem with ⟨w, hvw⟩
  exact ⟨w.1, hvw⟩

/-- A connected subgraph with at least one edge is determined by its underlying edge set:
the vertex set is the support of the edge set, and the stamps are inherited. -/
lemma eq_of_le_of_edgeFinset_eq_of_nonempty {H J : StampedSubgraph G S}
    (hle : H ≤ J) (hcH : H.IsConnected) (hcJ : J.IsConnected)
    (heq : edgeFinset H = edgeFinset J) (hne : H.sub.edgeSet.Nonempty) :
    H = J := by
  have hEdgeSet : H.sub.edgeSet = J.sub.edgeSet := by
    ext e
    rw [← mem_edgeFinset (H := H), ← mem_edgeFinset (H := J)]
    exact (Finset.ext_iff.mp heq) e
  have hneJ : J.sub.edgeSet.Nonempty := by rwa [← hEdgeSet]
  have hsupport : H.sub.support = J.sub.support := by
    apply Set.Subset.antisymm
    · intro v hv
      rw [SimpleGraph.Subgraph.mem_support] at hv ⊢
      rcases hv with ⟨w, hvw⟩
      refine ⟨w, ?_⟩
      have hmem : s(v, w) ∈ H.sub.edgeSet := by simpa using hvw
      rw [hEdgeSet] at hmem
      simpa using hmem
    · intro v hv
      rw [SimpleGraph.Subgraph.mem_support] at hv ⊢
      rcases hv with ⟨w, hvw⟩
      refine ⟨w, ?_⟩
      have hmem : s(v, w) ∈ J.sub.edgeSet := by simpa using hvw
      rw [← hEdgeSet] at hmem
      simpa using hmem
  have hverts : H.sub.verts = J.sub.verts := by
    rw [verts_eq_support_of_connected_of_edgeSet_nonempty H hcH hne,
      verts_eq_support_of_connected_of_edgeSet_nonempty J hcJ hneJ]
    exact hsupport
  have hsub : H.sub = J.sub := by
    apply SimpleGraph.Subgraph.ext hverts
    funext v w
    apply propext
    constructor
    · intro hvw
      have hmem : s(v, w) ∈ H.sub.edgeSet := by simpa using hvw
      rw [hEdgeSet] at hmem
      simpa using hmem
    · intro hvw
      have hmem : s(v, w) ∈ J.sub.edgeSet := by simpa using hvw
      rw [← hEdgeSet] at hmem
      simpa using hmem
  have hstamp : H.stamp = J.stamp := by
    funext e
    by_cases hH : H.stamp e = none
    · have he : e ∉ H.sub.edgeSet := by
        intro h
        exact (H.stamp_support e).mpr h hH
      have heJ : e ∉ J.sub.edgeSet := by rwa [← hEdgeSet]
      rw [hH, J.stamp_eq_none_of_not_mem heJ]
    · have hJ : J.stamp e = H.stamp e := hle.2 e hH
      exact hJ.symm
  exact StampedSubgraph.ext hsub hstamp

/-- Two connected stamped subgraphs of a common stamped graph, with the same underlying
nonempty edge set, are equal: both inherit the stamps of the common ambient graph and their
vertex sets are determined by the common edge set. -/
lemma eq_of_le_common_of_edgeFinset_eq_of_nonempty {H K J : StampedSubgraph G S}
    (hH : H ≤ J) (hK : K ≤ J) (hcH : H.IsConnected) (hcK : K.IsConnected)
    (heq : edgeFinset H = edgeFinset K) (hne : H.sub.edgeSet.Nonempty) :
    H = K := by
  have hEdgeSet : H.sub.edgeSet = K.sub.edgeSet := by
    ext e
    rw [← mem_edgeFinset (H := H), ← mem_edgeFinset (H := K)]
    exact (Finset.ext_iff.mp heq) e
  have hneK : K.sub.edgeSet.Nonempty := by rwa [← hEdgeSet]
  have hsupport : H.sub.support = K.sub.support := by
    apply Set.Subset.antisymm
    · intro v hv
      rw [SimpleGraph.Subgraph.mem_support] at hv ⊢
      rcases hv with ⟨w, hvw⟩
      refine ⟨w, ?_⟩
      have hmem : s(v, w) ∈ H.sub.edgeSet := by simpa using hvw
      rw [hEdgeSet] at hmem
      simpa using hmem
    · intro v hv
      rw [SimpleGraph.Subgraph.mem_support] at hv ⊢
      rcases hv with ⟨w, hvw⟩
      refine ⟨w, ?_⟩
      have hmem : s(v, w) ∈ K.sub.edgeSet := by simpa using hvw
      rw [← hEdgeSet] at hmem
      simpa using hmem
  have hverts : H.sub.verts = K.sub.verts := by
    rw [verts_eq_support_of_connected_of_edgeSet_nonempty H hcH hne,
      verts_eq_support_of_connected_of_edgeSet_nonempty K hcK hneK]
    exact hsupport
  have hsub : H.sub = K.sub := by
    apply SimpleGraph.Subgraph.ext hverts
    funext v w
    apply propext
    constructor
    · intro hvw
      have hmem : s(v, w) ∈ H.sub.edgeSet := by simpa using hvw
      rw [hEdgeSet] at hmem
      simpa using hmem
    · intro hvw
      have hmem : s(v, w) ∈ K.sub.edgeSet := by simpa using hvw
      rw [← hEdgeSet] at hmem
      simpa using hmem
  have hstamp : H.stamp = K.stamp := by
    funext e
    by_cases hHe : H.stamp e = none
    · have he : e ∉ H.sub.edgeSet := by
        intro h
        exact (H.stamp_support e).mpr h hHe
      have heK : e ∉ K.sub.edgeSet := by rwa [← hEdgeSet]
      rw [hHe, K.stamp_eq_none_of_not_mem heK]
    · have hJ : J.stamp e = H.stamp e := hH.2 e hHe
      have heK : e ∈ K.sub.edgeSet := by
        rw [← hEdgeSet]
        exact (H.stamp_support e).mp hHe
      have hJK : J.stamp e = K.stamp e :=
        hK.2 e ((K.stamp_support e).mpr heK)
      exact hJ.symm.trans hJK
  exact StampedSubgraph.ext hsub hstamp

lemma verts_subsingleton_of_connected_of_edgeSet_eq_empty (H : StampedSubgraph G S)
    (hc : H.IsConnected) (he : H.sub.edgeSet = ∅) : H.sub.verts.Subsingleton := by
  have hcard : H.sub.verts.ncard ≤ 1 := by
    have h := vertexCount_le_edgeCount_add_one (⟨H, hc⟩ : ConnStampedSubgraph G S)
    have hk : edgeCount H = 0 := by
      rw [edgeCount, he]
      simp
    simpa [vertexCount, hk] using h
  exact (Set.ncard_le_one_iff_subsingleton).mp hcard

lemma verts_eq_singleton_of_connected_of_edgeSet_eq_empty (H : StampedSubgraph G S)
    (hc : H.IsConnected) (he : H.sub.edgeSet = ∅) {v : V} (hv : v ∈ H.sub.verts) :
    H.sub.verts = {v} := by
  have hsubsing : H.sub.verts.Subsingleton :=
    verts_subsingleton_of_connected_of_edgeSet_eq_empty H hc he
  ext w
  constructor
  · intro hw
    rw [Set.mem_singleton_iff]
    exact hsubsing hw hv
  · intro hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    exact hv

lemma eq_of_connected_of_edgeSet_eq_empty_of_verts_eq {H J : StampedSubgraph G S}
    (hcH : H.IsConnected) (hcJ : J.IsConnected)
    (heH : H.sub.edgeSet = ∅) (heJ : J.sub.edgeSet = ∅)
    (hv : H.sub.verts = J.sub.verts) : H = J := by
  have hsub : H.sub = J.sub := by
    apply SimpleGraph.Subgraph.ext hv
    funext v w
    apply propext
    constructor
    · intro h
      have hmem : s(v, w) ∈ H.sub.edgeSet := by simpa using h
      rw [heH] at hmem
      exact ((Set.notMem_empty _) hmem).elim
    · intro h
      have hmem : s(v, w) ∈ J.sub.edgeSet := by simpa using h
      rw [heJ] at hmem
      exact ((Set.notMem_empty _) hmem).elim
  have hstamp : H.stamp = J.stamp := by
    funext e
    rw [H.stamp_eq_none_of_not_mem (by rw [heH]; simp),
      J.stamp_eq_none_of_not_mem (by rw [heJ]; simp)]
  exact StampedSubgraph.ext hsub hstamp

/-! ### Exact covers and submultiplicativity -/

/-- An exact `p`-fold cover of `H` by connected stamped subgraphs of `H`, each with at least
one edge, such that every edge of `H` belongs to exactly `p` members. -/
noncomputable def IsExactCover {ι : Type*} [Fintype ι]
    (H : ConnStampedSubgraph G S) (p : ℕ) (J : ι → ConnStampedSubgraph G S) : Prop :=
  (∀ i, (J i : StampedSubgraph G S) ≤ H) ∧
  (∀ i, 1 ≤ edgeCount (J i : StampedSubgraph G S)) ∧
  (∀ e ∈ H.1.sub.edgeSet, Nat.card {i : ι // e ∈ (J i).1.sub.edgeSet} = p)

/-- `Q` satisfies the exact-cover submultiplicativity condition of the paper. -/
def SatisfiesExactCover (Q : ConnStampedSubgraph G S → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι]
    (H : ConnStampedSubgraph G S) (p : ℕ) (J : ι → ConnStampedSubgraph G S),
      1 ≤ p → IsExactCover H p J → Q H ^ p ≤ ∏ i, Q (J i)

/-- The penalized weight `Q(H) = exp(λ₀ k(H)²) W(H)`. -/
noncomputable def penalizedWeight (lam0 : ℝ) (W : ConnStampedSubgraph G S → ℝ)
    (H : ConnStampedSubgraph G S) : ℝ :=
  Real.exp (lam0 * (edgeCount (H : StampedSubgraph G S) : ℝ) ^ 2) * W H

/-- The rank-`j` sum `Z_j = ∑_{g(H)=j} W(H)` over connected stamped subgraphs. -/
noncomputable def rankSum (F : Finset (Sym2 V))
    (W : ConnStampedSubgraph G S → ℝ) (j : ℕ) : ℝ :=
  ∑ H : ConnStampedSubgraph G S,
    if stampedRank F (H : StampedSubgraph G S) = j then W H else 0

lemma rankSum_def (F : Finset (Sym2 V)) (W : ConnStampedSubgraph G S → ℝ) (j : ℕ) :
    rankSum F W j =
      ∑ H : ConnStampedSubgraph G S,
        if stampedRank F (H : StampedSubgraph G S) = j then W H else 0 := rfl

end Section2
end CoulombR3
