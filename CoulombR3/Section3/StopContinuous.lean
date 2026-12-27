import CoulombR3.Section3.StopRegular
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Stop
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



lemma cap_cont {s : Set ℝ} (w : ℝ → Sym2 V → ℝ) (H : G.Subgraph) (p : 0 < M)
    (c : ∀ e ∈ H.edgeSet, ContinuousOn (fun t => w t e) s)
    (pos : ∀ t ∈ s, ∀ e, 0 < w t e) :
    ContinuousOn (fun t => capFactor M (w t) H) s := by
  let J := Finset.univ.filter fun D : G.Subgraph => H.verts ⊆ D.verts ∧ D.coe.IsAcyclic
  have mem (v : Sym2 V → ℝ) : kruskalForest v H ∈ J := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,by rw [kruskalForest,kruskalFold_verts],kruskalForest_isAcyclic ..⟩
  have z : J.Nonempty := ⟨_,mem (fun _ => 0)⟩
  let f (D : G.Subgraph) (t : ℝ) :=
    ∏ e ∈ (Set.toFinite (H.edgeSet \ D.edgeSet)).toFinset, min 1 (M / w t e)
  have u : ContinuousOn (fun t => J.sup' z (fun d => f d t)) s := by
    apply ContinuousOn.finset_sup'_apply (f:=f) z
    intro D _
    exact continuousOn_finsetProd _ fun e he =>
      ContinuousOn.inf continuousOn_const (ContinuousOn.div continuousOn_const (c e ((Set.Finite.mem_toFinset _).mp he).1)
        (fun t h => (pos t h e).ne'))
  apply u.congr
  intro t h
  dsimp only
  refine le_antisymm ?_ (Finset.sup'_le z _ ?_)
  · rw [capFactor_eq_prod _ p _ H (fun e _ => pos t h e)]
    exact Finset.le_sup' (fun d => f d t) (mem (w t))
  intro D u
  obtain ⟨a,b⟩ := (Finset.mem_filter.mp u).2
  exact forest_cap29 p _ (pos t h) H D a b

lemma graph_cont {s : Set ℝ} (w : ℝ → Sym2 V → ℝ) (l : ℝ → Sym2 V → Fin m → ℝ)
    (M D Z L : ℝ) (p : 0 < M) (H : ConnStampedSubgraph G (Fin m))
    (c : ∀ e, ContinuousOn (fun t => w t e) s)
    (pos : ∀ t ∈ s, ∀ e, 0 < w t e)
    (mc : ∀ e j, ContinuousOn (fun t => l t e j) s) :
    ContinuousOn (fun t => weightP M D Z L (w t) (l t) H) s := by
  unfold weightP
  refine (continuousOn_const.mul (cap_cont w H.1.sub p (fun e _ => c e) pos)).mul ?_
  unfold edgeWeightProd
  apply continuousOn_finsetProd
  intro e _
  cases H.1.stamp e
  · exact continuousOn_const
  exact mc _ _

lemma rank_cont {s : Set ℝ} (F : Finset (Sym2 V)) (W : ℝ → ConnStampedSubgraph G (Fin m) → ℝ)
    (j : ℕ) (h : ∀ H, ContinuousOn (fun t => W t H) s) :
    ContinuousOn (fun t => rankSum F (W t) j) s := by
  unfold rankSum
  apply continuousOn_finsetSum
  intro H _
  by_cases u : stampedRank F H.1 = j
  · simp only [u,↓reduceIte]; exact h H
  simp only [u,↓reduceIte]; exact continuousOn_const

end
end CoulombR3.Section3.Stop
