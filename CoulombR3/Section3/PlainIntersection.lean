import CoulombR3.Section3.PlainTransport
import CoulombR3.Section3.PlainCancel
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}


open Reduction Reduction.Blocks
variable {H : G.Subgraph} {T : SimpleGraph H.verts} {J : H.coe.Subgraph}

lemma mapped_cut (J : H.coe.Subgraph) (T : SimpleGraph H.verts) :
    edges (J.map H.hom) \ (retained H T ∩ edges (J.map H.hom)) =
    (edges J \ retained J (part J T)).image (embedEdge H) := by
  rw [mapped_edges,retain_part,Finset.image_sdiff _ _ (embed_inj H),
    Finset.image_inter _ _ (embed_inj H)]
  rfl

lemma High.inside (h : High H.coe T (w ∘ embedEdge H) M)
    (a : T.IsTree) (p : 0 < M) (b : ∀ e ∈ H.edgeSet, 0 ≤ w e)
    (c : ∀ u ∈ J.verts, ∀ v ∈ J.verts, (T ⊓ J.spanningCoe).Reachable u v) :
    capFactor M w (J.map H.hom) *
      (∏ e ∈ edges (J.map H.hom) \ (retained H T ∩ edges (J.map H.hom)), w e) =
      ∏ e ∈ edges (J.map H.hom) \ (retained H T ∩ edges (J.map H.hom)), min (w e) M := by
  rw [mapped_cut,← mapped_cap J p b,Finset.prod_image (embed_inj H).injOn,
    Finset.prod_image (embed_inj H).injOn]
  refine (h.part a c).product inf_le_left (part_acyclic a.isAcyclic J) p ?_
  intro e m
  apply b (embedEdge H e)
  apply Subgraph.edgeSet_mono (mapped_le J)
  rw [Subgraph.edgeSet_map]
  exact ⟨e,m,rfl⟩

theorem High.quotient (h : High H.coe T (w ∘ embedEdge H) (N^ζ))
    (s : T ≤ H.coe) (a : T.IsTree) (p : 0 < N) (b : ∀ e ∈ H.edgeSet, 0 ≤ w e)
    (c : ∀ u ∈ J.verts, ∀ v ∈ J.verts, (T ⊓ J.spanningCoe).Reachable u v)
    (d : ∀ e ∈ (J.map H.hom).edgeSet, 0 < w e) :
    let U := edges (J.map H.hom)
    let S := retained H T
    capFactor (N^ζ) w H * (∏ e ∈ edges H \ S, w e) /
      (capFactor (N^ζ) w (J.map H.hom) * (∏ e ∈ U, w e)) =
      (∏ e ∈ edges H \ (S ∪ U), min (w e) (N^ζ)) * ∏ e ∈ S ∩ U, (w e)⁻¹ :=
  cancel (edges H) (retained H T) (edges (J.map H.hom)) w (ζ:=ζ) p (mono_edges (mapped_le J))
    (fun e m => d e ((Set.Finite.mem_toFinset _).mp m))
    (h.product s a.isAcyclic (Real.rpow_pos_of_pos p _) b)
    (h.inside a (Real.rpow_pos_of_pos p _) b c)
end
end CoulombR3.Section3.FirstEquality
