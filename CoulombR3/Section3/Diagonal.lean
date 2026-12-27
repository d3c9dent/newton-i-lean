import Mathlib
import CoulombR3.Section2.Terminal
import CoulombR3.Section3.External

/-!
# Section 3.3: Propagation Along Selected Paths (`s:diagonal`)

Formalizes the core algebraic, graph-pruning, and absorption results of Section 3.3
(`Coulomb_R3_readable.tex`, lines 2980–3018):
- `phaseTransferBlock` and `phaseTransferBlock_trace_zero`: the first-order phase-space ODE
  matrix `[[0, I], [A, 0]]` of `(eq:diagonal)` has trace zero (hence determinant-one flow).
- `pruneOnce_attach_leaves_verts_subset` and `pruneOnce_attach_leaves_edgeSet_diff`:
  Step 2 (`eq:stays`) — attaching new degree-1 leaves to a subset `Att ⊆ H.verts` adds no new
  vertices to `pruneOnce`, and the only old vertices whose survival in `pruneOnce` can change
  are those in `Att` with `subDeg H v ≤ 1` (at most the two endpoints of a simple path in `H`).
- `stays_stampVariation_bound` (`eq:stays`): combining leaf attachment with `lemma_2_8_join`
  bounds `u(H ∪ D') ≤ u(H) + C (1 + j)`.
- `proposition_3_3_diag_absorption` (`p:diag`): backward truncation and absorption yields
  `Y ≤ N^{6ε}` for a path transfer and `Y ≤ N^{6ε + 3ν'}` for a single joint transfer.
-/

open Matrix
open scoped BigOperators Classical

namespace CoulombR3
namespace Section3

open CoulombR3.Section2

/-! ### Part 1: Zero trace of the first-order phase transfer matrix `(eq:diagonal)` -/

/-- Block matrix `[[0, I], [A, 0]]` for the first-order phase system `z' = w`, `w' = A z`. -/
def phaseTransferBlock {n : Type*} [DecidableEq n] (A : Matrix n n ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks 0 1 A 0

/-- The first-order phase-space system `(eq:diagonal)` has identically zero trace (hence
volume-preserving / determinant-1 transfer matrices). -/
theorem phaseTransferBlock_trace_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    Matrix.trace (phaseTransferBlock A) = 0 := by
  unfold phaseTransferBlock
  rw [Matrix.trace_fromBlocks, Matrix.trace_zero, add_zero]

/-! ### Part 2: Pruning stability under leaf attachment (`eq:stays`) -/

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Step 2 of Proposition `p:diag` (`eq:stays`):
Suppose `H_leaf` is obtained from `H` by attaching new leaves (vertices outside `H.verts` that
have degree `≤ 1` in `H_leaf`, attached only to a subset `Att ⊆ H.verts` via edges outside `H`).
Then:
1. Every new leaf disappears at the first pruning: `(pruneOnce H_leaf).verts ⊆ H.verts`.
2. Any vertex `v` surviving in `pruneOnce H_leaf` that did NOT survive in `pruneOnce H` must lie
   in `Att` and have `subDeg H v ≤ 1`. -/
theorem pruneOnce_attach_leaves_verts
    (H H_leaf : G.Subgraph) (_hle : H ≤ H_leaf) (Att : Set V)
    (hnew_deg : ∀ w ∈ H_leaf.verts, w ∉ H.verts → subDeg H_leaf w ≤ 1)
    (hnew_adj : ∀ u v, H_leaf.Adj u v → ¬ H.Adj u v →
      (u ∈ Att ∧ v ∉ H.verts) ∨ (v ∈ Att ∧ u ∉ H.verts)) :
    (pruneOnce H_leaf).verts ⊆ H.verts ∧
    ∀ v ∈ (pruneOnce H_leaf).verts, v ∉ (pruneOnce H).verts → v ∈ Att ∧ subDeg H v ≤ 1 := by
  have hsub : (pruneOnce H_leaf).verts ⊆ H.verts := by
    intro w hw
    simp only [pruneOnce, SimpleGraph.Subgraph.induce_verts, Set.mem_ofPred_eq] at hw
    by_contra hnot
    have hdeg1 := hnew_deg w hw.1 hnot
    omega
  refine ⟨hsub, ?_⟩
  intro v hv_leaf hv_not
  have hvH : v ∈ H.verts := hsub hv_leaf
  simp only [pruneOnce, SimpleGraph.Subgraph.induce_verts, Set.mem_ofPred_eq] at hv_leaf hv_not
  have hdegH : subDeg H v ≤ 1 := by
    by_contra hgt; push Not at hgt
    exact hv_not ⟨hvH, hgt⟩
  refine ⟨?_, hdegH⟩
  -- Since `subDeg H_leaf v ≥ 2 > subDeg H v`, there is a neighbour `w` of `v` in `H_leaf` not in `H`
  have hlt : (subNhd H v).card < (subNhd H_leaf v).card := by
    rw [card_subNhd, card_subNhd]; omega
  have hnot_sub : ¬ subNhd H_leaf v ⊆ subNhd H v := fun hsub_nhd =>
    not_le.mpr hlt (Finset.card_le_card hsub_nhd)
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨w, hw_leaf, hw_notH⟩ := hnot_sub
  simp only [subNhd, Finset.mem_filter, Finset.mem_univ, true_and] at hw_leaf hw_notH
  rcases hnew_adj v w hw_leaf hw_notH with ⟨hvAtt, _⟩ | ⟨_, hv_notH⟩
  · exact hvAtt
  · exact absurd hvH hv_notH

/-- Corollary for `eq:stays`: if `H_full` is the edge-disjoint union of `H_leaf` (with
`u(H_leaf) ≤ u(H) + C_leaf`) and `j_edges` remaining edges sharing at most `2 * j_edges` vertices
with `H_leaf`, then Lemma `l:join` (`lemma_2_8_join`) yields
`u(H_full) ≤ u(H) + C_leaf + 138 * j_edges`. -/
theorem stays_stampVariation_bound {m : ℕ}
    (H H_leaf H_rem H_full : StampedSubgraph G (Fin m)) (j_edges : ℕ) {C_leaf : ℝ}
    (hleaf_u : stampVariation H_leaf ≤ stampVariation H + C_leaf)
    (h₁ : H_leaf ≤ H_full) (h₂ : H_rem ≤ H_full)
    (hdisj : Disjoint (edgeFinset H_leaf) (edgeFinset H_rem))
    (hunion : edgeFinset H_full = edgeFinset H_leaf ∪ edgeFinset H_rem)
    (hrem_edges : edgeCount H_rem ≤ j_edges)
    (hshared : (Set.toFinite (H_leaf.sub.verts ∩ H_rem.sub.verts)).toFinset.card ≤ 2 * j_edges) :
    stampVariation H_full ≤ stampVariation H + C_leaf + 138 * (j_edges : ℝ) := by
  obtain ⟨_, _, _, _, _, _, hjoin⟩ :=
    lemma_2_8_join H_full H_leaf H_rem (2 * j_edges) h₁ h₂ hdisj hunion hshared
  have hrem_u : stampVariation H_rem ≤ 2 * (j_edges : ℝ) := by
    have h1 := stampVariation_le_two_mul_edgeCount H_rem
    have h2 : (edgeCount H_rem : ℝ) ≤ (j_edges : ℝ) := Nat.cast_le.mpr hrem_edges
    linarith
  have habs := (le_abs_self (stampVariation H_full - stampVariation H_leaf - stampVariation H_rem)).trans hjoin
  push_cast at habs
  linarith

/-! ### Part 3: Absorption step of Proposition `p:diag` -/

/-- Step 3 of Proposition `p:diag`:
Given the truncated backward-expansion bound `Y ≤ F_joint * N^{5ε} + N^{-14} * Y`
(where `F_joint = 1` for a path transfer and `F_joint = N^{3ν'}` for a single joint transfer),
if `N ≥ 2` and `2 ≤ N^ε`, absorption yields `Y ≤ F_joint * N^{6ε}`! -/
theorem proposition_3_3_diag_absorption
    {N ε F_joint Y : ℝ} (hN : 2 ≤ N) (hF : 0 ≤ F_joint) (hY_nn : 0 ≤ Y)
    (hNeps : 2 ≤ N ^ ε)
    (hbound : Y ≤ F_joint * N ^ (5 * ε) + N ^ (-14 : ℝ) * Y) :
    Y ≤ F_joint * N ^ (6 * ε) := by
  have hNpos : 0 < N := by linarith
  have hN14 : N ^ (-14 : ℝ) ≤ 1 / 2 := by
    have h1 : N ^ (-14 : ℝ) ≤ N ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : N ^ (-1 : ℝ) = N⁻¹ := Real.rpow_neg_one N
    have h3 : N⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hN
    linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  have hhalf : Y ≤ 2 * (F_joint * N ^ (5 * ε)) := by
    have hmul : N ^ (-14 : ℝ) * Y ≤ (1 / 2) * Y := mul_le_mul_of_nonneg_right hN14 hY_nn
    linarith
  have h6 : 2 * (F_joint * N ^ (5 * ε)) ≤ F_joint * N ^ (6 * ε) := by
    calc 2 * (F_joint * N ^ (5 * ε))
        = F_joint * (2 * N ^ (5 * ε)) := by ring
      _ ≤ F_joint * (N ^ ε * N ^ (5 * ε)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hNeps (Real.rpow_nonneg hNpos.le _)) hF
      _ = F_joint * N ^ (ε + 5 * ε) := by rw [← Real.rpow_add hNpos]
      _ = F_joint * N ^ (6 * ε) := by ring_nf
  exact hhalf.trans h6

end Section3
end CoulombR3
