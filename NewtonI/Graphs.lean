import CoulombR3.Section2.RankPaper
import CoulombR3.Section2.DominantLaw
import CoulombR3.Section2.TerminalPaper
import CoulombR3.Section2.StampPath
import CoulombR3.Section2.Allocation

/-!
# Newton-I §4.1–4.3

The graph arguments do not use an equation of motion. We use the ATG proof
with each edge's actual set of permitted stamps. Equivalently one works in
the common finite stamp universe with weight zero on illegal graphs.
All constants in Theorem B are chosen before the graph and the stamp sets.
-/
open CoulombR3.Section2
open scoped Classical Sym2
namespace NewtonI.Graphs
universe u v

/-- Theorem B (thm:rank), including edge-dependent stamp sets. -/
theorem theorem_B (R : ℕ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
    ∀ {V : Type u} {S : Type v} [Fintype V] [Fintype S] {G : SimpleGraph V}
      (F : Finset (Sym2 V)) (L : Sym2 V → Finset S)
      (W : ConnStampedSubgraph G S → ℝ), (∀ H, EdgeLabels.Legal L H → 0 ≤ W H) →
    ∀ K : ℕ, 1 ≤ K → 5 * K ≤ R →
    ∀ D lam₀ : ℝ, 1 ≤ D → 0 ≤ lam₀ →
      (∀ {ι : Type} [Fintype ι] (H : ConnStampedSubgraph G S) (p : ℕ)
        (J : ι → ConnStampedSubgraph G S), EdgeLabels.Legal L H → 1 ≤ edgeCount H.1 →
          1 ≤ p → IsExactCover H p J →
          penalizedWeight lam₀ W H ^ p ≤ ∏ i, penalizedWeight lam₀ W (J i)) →
      (1 / D ≤ lam₀ ∨ ∀ H : ConnStampedSubgraph G S, EdgeLabels.Legal L H →
        D < (edgeCount H.1 : ℝ) → W H = 0) →
    ∀ φ : ℕ → ℝ, (∀ j, K ≤ j → j ≤ R → 0 < φ j) →
      (∀ j k, K ≤ j → j ≤ k → k ≤ R → φ j ≤ φ k) →
      (∀ j k, K ≤ j → j ≤ k → k ≤ R →
        φ k / (k : ℝ) ^ (1/3 : ℝ) ≤ φ j / (j : ℝ) ^ (1/3 : ℝ)) →
      C * Real.log (2+D) ≤ φ K →
      (∀ j, K ≤ j → j < 5*K → rankSum F (EdgeLabels.weight L W) j ≤ Real.exp (-φ j)) →
      ∀ g, 5*K ≤ g → g ≤ R →
        rankSum F (EdgeLabels.weight L W) g ≤ Real.exp (-(1+η)*φ g) := by
  obtain ⟨C,η,hC,hη,h⟩ := rank_propagation_uniform_paper.{u,v} R
  refine ⟨C,η,hC,hη,?_⟩
  intro V S _ _ G F L W hw K hk hr D l hd hl hc cut
  refine h F _ (EdgeLabels.nonneg L W hw) K hk hr D l hd hl
    (EdgeLabels.cover L W hw l hc) (cut.imp_right ?_)
  intro hcut H hsize
  unfold EdgeLabels.weight
  split
  · exact hcut H (by assumption) hsize
  · rfl

/-- Theorem C (thm:extract). In the all-zero deletion case, the left
disjunct completely removes the deletion assumption. -/
theorem theorem_C {V : Type u} {S : Type v} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] {G : SimpleGraph V} [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) (hF : (F : Set (Sym2 V)) ⊆ G.edgeSet)
    (A : G.Subgraph) (R n : ℕ) (hn : 1 ≤ n)
    (a : ℕ → ℝ) (ha : ∀ g, 0 ≤ a g)
    (L : Sym2 V → Finset S) (W : ConnStampedSubgraph G S → ℝ)
    (hw : ∀ H, EdgeLabels.Legal L H → 0 ≤ W H)
    (hZ : 0 < selectionZ F A R a (EdgeLabels.weight L W))
    (T : ℕ → ℕ → ℝ) (hT : ∀ g j, 0 < T g j)
    (s : ℕ → ℝ) (hs : ∀ g, 0 ≤ s g)
    (v : Sym2 V → ℝ) (hv : ∀ e, 0 < v e)
    (hdel : (∀ g, s g = 0) ∨
      ∀ (J : ConnStampedSubgraph G S) (u w : V) (huv : G.Adj u w)
        (hu : u ∈ J.1.sub.verts) (hw' : w ∈ J.1.sub.verts),
        EdgeLabels.Legal L J → s(u,w) ∉ J.1.sub.edgeSet →
        (∑ l ∈ L s(u,w), W (J.addEdge u w hu hw' huv l)) ≤ v s(u,w) * W J) :
    selectionBadMass F A R n a (EdgeLabels.weight L W) T s v ≤
      selectionBound F A R n a (EdgeLabels.weight L W) T s := by
  rcases hdel with hzero | hdel
  · exact selection_by_extension_when_thresholds_vanish F hF A R n hn a ha _
      (EdgeLabels.nonneg L W hw) hZ T hT s hzero v hv
  · exact selection_by_extension_and_deletion F hF A R n hn a ha _
      (EdgeLabels.nonneg L W hw) hZ T hT s hs v hv (EdgeLabels.deletion L W v hdel)

/- References to the shared sign-free theorems, without duplicating proofs. -/
alias cube_rank := CoulombR3.Section2.rank_cube_uniform_paper
alias stamp_allocation := CoulombR3.Section2.stampVariation_edge_allocation
alias stamp_mono := CoulombR3.Section2.stampVariation_mono
alias lemma_join := CoulombR3.Section2.lemma_2_8_join
alias stamp_times := CoulombR3.Section2.path_times
alias cap_allocation := CoulombR3.Section2.negLogCap_allocation
alias cap_deletion := CoulombR3.Section2.cap_deletion_union
alias singleton_count := CoulombR3.Section2.singleton_mass
alias lemma_tails := CoulombR3.Section2.tails_eventually
alias proposition_terminal := CoulombR3.Section2.section_2_8
alias proposition_selection := CoulombR3.Section2.proposition_2_9_selection_paper
end NewtonI.Graphs
