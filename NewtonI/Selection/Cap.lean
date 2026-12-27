import NewtonI.Reduce.Ranks

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Timing
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2 Pair Weights Particles Physical Physical.Prefix
open scoped Classical Sym2
set_option maxRecDepth 3800
variable {A : Cover.Family} {q : Settings} {n : ℕ} {t u p d U C D K N L r b s : ℝ}

open SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V} {M : ℝ}
variable {X : Type} [TopologicalSpace X]

/-- The maximizing forest can jump at tied weights. The cap is still
continuous as a finite maximum over all spanning acyclic subgraphs. -/
lemma continuous_cap (J : G.Subgraph) (hm : 0 < M)
    (w : X → Sym2 V → ℝ) (hw : ∀ x e, 0 < w x e)
    (hc : ∀ e, Continuous fun x => w x e) :
    Continuous fun x => capFactor M (w x) J := by
  let S := Finset.univ.filter (fun D : G.Subgraph => J.verts ⊆ D.verts ∧ D.coe.IsAcyclic)
  have ks (v : Sym2 V → ℝ) : kruskalForest v J ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(kruskalFold_verts _ _).ge,kruskalForest_isAcyclic _ _⟩
  have hn : S.Nonempty := ⟨_,ks (fun _ => 1)⟩
  let f : G.Subgraph → X → ℝ := fun D x =>
    ∏ e ∈ (Set.toFinite (J.edgeSet \ D.edgeSet)).toFinset, min 1 (M / w x e)
  have cf : ∀ D ∈ S, Continuous (f D) := by
    intro D _
    exact continuous_finsetProd _ fun e _ =>
      continuous_const.inf (continuous_const.div (hc e) (fun x => (hw x e).ne'))
  refine (Continuous.finset_sup' hn cf).congr ?_
  intro x
  rw [Finset.sup'_apply]
  apply le_antisymm
  · apply (Finset.sup'_le_iff _ _).mpr
    intro D hD
    obtain ⟨hv,ha⟩ := (Finset.mem_filter.mp hD).2
    exact forest_cap29 hm _ (hw x) _ _ hv ha
  rw [capFactor_eq_prod _ hm _ _ (fun e _ => hw x e)]
  exact Finset.le_sup' (fun D => f D x) (ks (w x))

lemma continuous_P (hm : 0 < M) (c B L : ℝ)
    (w : X → Sym2 V → ℝ) (hw : ∀ x e, 0 < w x e)
    (hc : ∀ e, Continuous fun x => w x e) {m : ℕ}
    (wl : X → Sym2 V → Fin m → ℝ) (hl : ∀ e l, Continuous fun x => wl x e l)
    (H : ConnStampedSubgraph G (Fin m)) :
    Continuous (fun x => weightP M c B L (w x) (wl x) H) := by
  apply (continuous_const.mul (continuous_cap H.1.sub hm w hw hc)).mul
  unfold edgeWeightProd
  refine continuous_finsetProd _ ?_
  intro e _
  cases H.1.stamp e with
  | none => exact continuous_const
  | some l => exact hl e l

end
end NewtonI.Timing
