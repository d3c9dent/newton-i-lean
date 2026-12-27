import CoulombR3.Section3.Plain
import CoulombR3.Section3.StartTheorem
import CoulombR3.Section3.CoordinatesCircuit
import CoulombR3.Section2.RankCore
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}


/-- The edges retained above the threshold span each component of the upper level set. -/
def High (G D : SimpleGraph V) (w : Sym2 V → ℝ) (M : ℝ) :=
  ∀ ⦃x : ℝ⦄, M < x → ∀ ⦃u v⦄, G.Adj u v → x < w s(u,v) →
    ¬D.Adj u v → (above D w x).Reachable u v

lemma High.count (s : D ≤ G) (a : D.IsAcyclic) (h : High G D w M) (l : M < x) :
    graphNullity (above G w x) =
      ((above G w x).edgeSet \ D.edgeSet).ncard := by
  have sub : above D w x ≤ above G w x :=
    fun _ _ b => ⟨s b.1,b.2⟩
  have sub' : above D w x ≤ D := fun _ _ b => b.1
  have ac : (above D w x).IsAcyclic :=
    fun _ p hp => a (p.mapLe sub') (hp.mapLe _)
  have re := reachable_eq_of_le_of_adj_reachable sub (by
    intro u v b
    by_cases c : D.Adj u v
    · exact (show (above D w x).Adj u v from ⟨c,b.2⟩).reachable
    exact h l b.1 b.2 c)
  have cc := card_connectedComponent_eq_of_reachable_iff
    (K₁ := above D w x) (K₂ := above G w x) (fun _ _ => by rw [re])
  have eq : (above G w x).edgeSet \ D.edgeSet =
      (above G w x).edgeSet \ (above D w x).edgeSet := by
    ext e; simp only [Set.mem_sdiff,mem_above]; tauto
  have z := ac.ncard_edgeSet_add_card_connectedComponent
  unfold graphNullity
  rw [eq,Set.ncard_sdiff (edgeSet_mono sub) (Set.toFinite _),← cc]
  omega

open Reduction Reduction.Blocks
variable {H : G.Subgraph}
def retained (H : G.Subgraph) (D : SimpleGraph H.verts) :=
  D.edgeFinset.image (embedEdge H)

lemma High.card {D : SimpleGraph H.verts} (s : D ≤ H.coe) (a : D.IsAcyclic)
    (h : High H.coe D (w ∘ embedEdge H) M) (l : M < x) :
    cycleRankAbove w H x = ((edges H \ retained H D).filter fun e => x < w e).card := by
  change graphNullity (above H.coe (w ∘ embedEdge H) x) = _
  rw [h.count s a l, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  let U := (Set.toFinite ((above H.coe (w ∘ embedEdge H) x).edgeSet \ D.edgeSet)).toFinset
  change U.card = _
  rw [← Finset.card_image_of_injective U (embed_inj H)]
  congr 1
  ext e
  simp only [U,Finset.mem_image,Set.Finite.mem_toFinset,Set.mem_sdiff,mem_above,comp_apply,
    Finset.mem_filter,Finset.mem_sdiff,retained,edges,SimpleGraph.mem_edgeFinset]
  rw [← H.image_coe_edgeSet_coe]
  constructor
  · rintro ⟨f,⟨⟨m,b⟩,c⟩,rfl⟩
    exact ⟨⟨⟨f,m,rfl⟩,fun ⟨g,d,t⟩ => c ((embed_inj H t) ▸ d)⟩,b⟩
  · rintro ⟨⟨⟨f,m,rfl⟩,c⟩,b⟩
    exact ⟨f,⟨⟨m,b⟩,fun d => c ⟨f,d,rfl⟩⟩,rfl⟩
end
end CoulombR3.Section3.FirstEquality
