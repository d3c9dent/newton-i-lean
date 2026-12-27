import CoulombR3.Section3.PlainCore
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
variable {H : G.Subgraph}

def part (H : G.Subgraph) (D : SimpleGraph V) := H.coe ⊓ D.comap Subtype.val

lemma part_acyclic (a : D.IsAcyclic) (H : G.Subgraph) : (part H D).IsAcyclic :=
  a.comap (show part H D →g D from ⟨Subtype.val,fun h => h.2⟩) Subtype.val_injective

lemma meet_reach {u v : V} {D₁ D₂ : SimpleGraph V}
    (a : D.IsTree) (s : D₁ ≤ D) (t : D₂ ≤ D)
    (r₁ : D₁.Reachable u v) (r₂ : D₂.Reachable u v) :
    (D₁ ⊓ D₂).Reachable u v := by
  let p := treePath D a u v
  have sub {K : SimpleGraph V} (l : K ≤ D) (r : K.Reachable u v) :
      ∀ e ∈ p.edges, e ∈ K.edgeSet := by
    let q := r.some
    have b : q.bypass.mapLe l = p := eq_treePath_of_isPath D a (q.bypass_isPath.mapLe l)
    rw [← b, Walk.edges_mapLe_eq_edges]
    exact fun _ m => q.bypass.edges_subset_edgeSet m
  exact ⟨p.transfer (D₁ ⊓ D₂) (fun e he => by
    rw [edgeSet_inf]; exact ⟨sub s r₁ _ he,sub t r₂ _ he⟩)⟩

lemma lift_walk {u v : V} (r : (above D w x ⊓ (D ⊓ H.spanningCoe)).Walk u v)
    (b : u ∈ H.verts) (c : v ∈ H.verts) :
    (above (part H D) (w ∘ embedEdge H) x).Reachable ⟨u,b⟩ ⟨v,c⟩ := by
  induction r with
  | nil => exact .refl _
  | @cons u i v e p ih =>
    have g : H.Adj u i := e.2.2
    have m := H.edge_vert g.symm
    have e' : (above (part H D) (w ∘ embedEdge H) x).Adj ⟨u,b⟩ ⟨i,m⟩ :=
      ⟨⟨g,e.2.1⟩,e.1.2⟩
    exact e'.reachable.trans (ih m c)

lemma High.part (h : High G D w M) (a : D.IsTree)
    (c : ∀ u ∈ H.verts, ∀ v ∈ H.verts, (D ⊓ H.spanningCoe).Reachable u v) :
    High H.coe (FirstEquality.part H D) (w ∘ embedEdge H) M := by
  intro x l u v e b no
  have r := h l (H.adj_sub e) b (fun m => no ⟨e,m⟩)
  exact lift_walk (meet_reach (D₁:=above D w x) (D₂:=D ⊓ H.spanningCoe) a (fun _ _ j => j.1) inf_le_left r (c _ u.2 _ v.2)).some u.2 v.2

lemma retain_part (H : G.Subgraph) (D : SimpleGraph V) :
    retained H (part H D) = D.edgeFinset ∩ edges H := by
  ext e
  simp only [retained,Finset.mem_image,Finset.mem_inter,SimpleGraph.mem_edgeFinset,
    edges,Set.Finite.mem_toFinset,← H.image_coe_edgeSet_coe]
  constructor
  · rintro ⟨f,h,rfl⟩
    induction f using Sym2.inductionOn with | _ u v => exact ⟨h.2,_,h.1,rfl⟩
  · rintro ⟨d,f,h,rfl⟩
    refine ⟨f,?_,rfl⟩
    induction f using Sym2.inductionOn with | _ u v => exact ⟨h,d⟩
end
end CoulombR3.Section3.FirstEquality
