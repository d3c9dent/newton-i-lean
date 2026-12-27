import CoulombR3.Section2.WeightedGraph

/-!
# Section 2.7: Counting subgraphs of a connected stamped graph

The elementary counting lemma used in the proof of Theorem "Selection by extension and
deletion": a connected graph with `k` edges has at most `(k + 1) * 2^k` connected stamped
subgraphs (counting each edge set and each singleton separately).
-/

open scoped BigOperators
open Set

namespace CoulombR3
namespace Section2

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A connected stamped subgraph of a connected stamped subgraph `J` is determined either by
its edge set (when it has an edge) or by its single vertex (when it has no edge).  Hence the
number of connected stamped subgraphs of `J` is at most `2^{k(J)} + |V(J)|`. -/
lemma natCard_connSubgraphs_le (J : ConnStampedSubgraph G S) :
    Nat.card {H : ConnStampedSubgraph G S //
        (H : StampedSubgraph G S) ≤ (J : StampedSubgraph G S)}
      ≤ 2 ^ edgeCount (J : StampedSubgraph G S) +
          (edgeCount (J : StampedSubgraph G S) + 1) := by
  classical
  let X := {H : ConnStampedSubgraph G S //
    (H : StampedSubgraph G S) ≤ (J : StampedSubgraph G S)}
  let code : X → (edgeFinset J.1 → Bool) ⊕ J.1.sub.verts := fun H =>
    if h : H.1.1.sub.edgeSet.Nonempty then
      Sum.inl (fun e : edgeFinset J.1 => decide (e.1 ∈ edgeFinset H.1.1))
    else
      let v : V := Classical.choose H.1.2.nonempty
      Sum.inr ⟨v, H.2.1.1 (Classical.choose_spec H.1.2.nonempty)⟩
  have hcode : Function.Injective code := by
    intro H1 H2 hEq
    by_cases h1 : H1.1.1.sub.edgeSet.Nonempty
    · by_cases h2 : H2.1.1.sub.edgeSet.Nonempty
      · have hfun :
            (fun e : edgeFinset J.1 => decide (e.1 ∈ edgeFinset H1.1.1)) =
              (fun e : edgeFinset J.1 => decide (e.1 ∈ edgeFinset H2.1.1)) := by
          simpa [code, h1, h2] using hEq
        have heqFs : edgeFinset H1.1.1 = edgeFinset H2.1.1 := by
          apply Finset.ext
          intro e
          by_cases heJ : e ∈ edgeFinset J.1
          · have hmem :
                decide (e ∈ edgeFinset H1.1.1) = decide (e ∈ edgeFinset H2.1.1) := by
              simpa using congrFun hfun ⟨e, heJ⟩
            exact decide_eq_decide.mp hmem
          · have he1 : e ∉ edgeFinset H1.1.1 :=
              fun h => heJ (edgeFinset_subset_of_le (H := H1.1.1) (J := J.1) H1.2 h)
            have he2 : e ∉ edgeFinset H2.1.1 :=
              fun h => heJ (edgeFinset_subset_of_le (H := H2.1.1) (J := J.1) H2.2 h)
            simp [he1, he2]
        have hstamped : H1.1.1 = H2.1.1 :=
          eq_of_le_common_of_edgeFinset_eq_of_nonempty H1.2 H2.2 H1.1.2 H2.1.2 heqFs h1
        have hconn : H1.1 = H2.1 := Subtype.ext hstamped
        exact Subtype.ext hconn
      · have hFalse : False := by simpa [code, h1, h2] using hEq
        exact hFalse.elim
    · by_cases h2 : H2.1.1.sub.edgeSet.Nonempty
      · have hFalse : False := by simpa [code, h1, h2] using hEq
        exact hFalse.elim
      · have hvertex :
            Classical.choose H1.1.2.nonempty = Classical.choose H2.1.2.nonempty :=
          by simpa [code, h1, h2] using hEq
        have he1 : H1.1.1.sub.edgeSet = ∅ := Set.not_nonempty_iff_eq_empty.mp h1
        have he2 : H2.1.1.sub.edgeSet = ∅ := Set.not_nonempty_iff_eq_empty.mp h2
        have hv1 : H1.1.1.sub.verts = {Classical.choose H1.1.2.nonempty} :=
          verts_eq_singleton_of_connected_of_edgeSet_eq_empty H1.1.1 H1.1.2 he1
            (Classical.choose_spec H1.1.2.nonempty)
        have hv2 : H2.1.1.sub.verts = {Classical.choose H2.1.2.nonempty} :=
          verts_eq_singleton_of_connected_of_edgeSet_eq_empty H2.1.1 H2.1.2 he2
            (Classical.choose_spec H2.1.2.nonempty)
        have hverts : H1.1.1.sub.verts = H2.1.1.sub.verts := by
          rw [hv1, hv2, hvertex]
        have hstamped : H1.1.1 = H2.1.1 :=
          eq_of_connected_of_edgeSet_eq_empty_of_verts_eq H1.1.2 H2.1.2 he1 he2 hverts
        have hconn : H1.1 = H2.1 := Subtype.ext hstamped
        exact Subtype.ext hconn
  calc
    Nat.card X ≤ Nat.card ((edgeFinset J.1 → Bool) ⊕ J.1.sub.verts) :=
      Nat.card_le_card_of_injective (f := code) hcode
    _ = Nat.card (edgeFinset J.1 → Bool) + Nat.card J.1.sub.verts := by
      rw [Nat.card_sum]
    _ = 2 ^ (edgeFinset J.1).card + Nat.card J.1.sub.verts := by
      congr 1
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe]
      simp
    _ ≤ 2 ^ edgeCount (J : StampedSubgraph G S) +
          (edgeCount (J : StampedSubgraph G S) + 1) := by
      have hk : (edgeFinset J.1).card = edgeCount (J : StampedSubgraph G S) :=
        (edgeCount_eq_card_edgeFinset (G := G) (S := S) J.1).symm
      have hvc : Nat.card J.1.sub.verts = vertexCount (J : StampedSubgraph G S) := by
        rw [vertexCount]
        exact (Set.ncard_ofPred (fun v : V => v ∈ J.1.sub.verts)).symm
      have hvle := vertexCount_le_edgeCount_add_one J
      rw [hk, hvc]
      exact Nat.add_le_add_left hvle _

/-- The counting bound with an edge cutoff `n`: if `k(J) ≤ n`, then the number of connected
stamped subgraphs of `J` is at most `(n + 1) * 2^n`. -/
lemma natCard_connSubgraphs_le_of_edgeCount_le {J : ConnStampedSubgraph G S} {n : ℕ}
    (hn : 1 ≤ n) (hk : edgeCount (J : StampedSubgraph G S) ≤ n) :
    Nat.card {H : ConnStampedSubgraph G S //
        (H : StampedSubgraph G S) ≤ (J : StampedSubgraph G S)}
      ≤ (n + 1) * 2 ^ n := by
  have h0 := natCard_connSubgraphs_le J
  have hk' : 2 ^ edgeCount (J : StampedSubgraph G S) ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by norm_num) hk
  have hsum : 2 ^ edgeCount (J : StampedSubgraph G S) +
        (edgeCount (J : StampedSubgraph G S) + 1) ≤ 2 ^ n + (n + 1) := by
    have h1 : edgeCount (J : StampedSubgraph G S) + 1 ≤ n + 1 := by omega
    exact Nat.add_le_add hk' h1
  have hpow_all : ∀ m : ℕ, m + 1 ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
        calc
          m + 1 + 1 ≤ 2 * (m + 1) := by omega
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (m + 1) := by ring
  have hpow : n + 1 ≤ 2 ^ n := hpow_all n
  have hbasic : 2 ^ n + (n + 1) ≤ (n + 1) * 2 ^ n := by
    calc
      2 ^ n + (n + 1) ≤ 2 ^ n + 2 ^ n := Nat.add_le_add_left hpow _
      _ = 2 * 2 ^ n := by ring
      _ ≤ (n + 1) * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) (by omega)
  exact h0.trans (hsum.trans hbasic)

end Section2
end CoulombR3
