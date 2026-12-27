import CoulombR3.Section3.CoordinatesRecord
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync
variable {W : Type} [Fintype W] {D U : SimpleGraph W} {C C' : Finset (Sym2 W)}
  {x y : W} {e : Sym2 W}

lemma around (r : loopSet D C) (m : s(x,y) ∈ C)
    (h : ∀ i j, s(i,j) ∈ C → s(i,j) ≠ s(x,y) → U.Reachable i j) :
    U.Reachable x y := by
  let z (p : W) : ℝ := if U.Reachable x p then 1 else 0
  have b := loop_sum r m z (fun _ => 0) (by simp) (by
    intro p q a
    obtain ⟨ne,l⟩ := Finset.mem_erase.mp a
    have d := h p q l ne
    have eq : U.Reachable x p ↔ U.Reachable x q :=
      ⟨fun u => u.trans d,fun u => u.trans d.symm⟩
    simp [z,eq])
  by_contra v
  norm_num [z,v] at b

theorem circuit_sub (ac : U.IsAcyclic)
    (m : e ∈ C) (r : loopSet D C) (h : ∀ f ∈ C, f ≠ e → f ∈ U.edgeSet)
    (m' : e ∈ C') (r' : loopSet D C') (h' : ∀ f ∈ C', f ≠ e → f ∈ U.edgeSet) :
    C ⊆ C' := by
  intro f k
  by_contra no
  have ne : f ≠ e := by rintro rfl; contradiction
  induction f using Sym2.inductionOn with
  | _ x y =>
    have a : U.Adj x y := h _ k ne
    have s := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ac a)
    apply s
    apply around r k
    intro i j l t
    by_cases v : s(i,j) = e
    · subst e
      apply around r' m'
      intro p q p' n
      exact Adj.reachable (deleteEdges_adj.mpr ⟨h' _ p' n,fun b =>
        no ((show s(p,q) = s(x,y) from b) ▸ p')⟩)
    exact Adj.reachable (deleteEdges_adj.mpr ⟨h _ l v,t⟩)

theorem circuit_unique (ac : U.IsAcyclic)
    (m : e ∈ C) (r : loopSet D C) (h : ∀ f ∈ C, f ≠ e → f ∈ U.edgeSet)
    (m' : e ∈ C') (r' : loopSet D C') (h' : ∀ f ∈ C', f ≠ e → f ∈ U.edgeSet) :
    C = C' :=
  Finset.Subset.antisymm (circuit_sub ac m r h m' r' h') (circuit_sub ac m' r' h' m r h)

end
end CoulombR3.Section3.Coordinates
