import NewtonI.Start.Heavy
import CoulombR3.Section2.ReduceChord

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Sym2
namespace NewtonI.Start
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start Reduction
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 1200
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}
  {b σ ζ ν ξ α κ c δ : ℝ} {x : V → Pt} {w : Sym2 V → ℝ}
  {J : Finset (Sym2 V)} {e : Sym2 V}

/-- A large isolated edge must survive maximum spanning tree extraction. -/
lemma compulsory (hg : Good F N A b σ x) (H : G.Subgraph)
    (he : e ∈ H.edgeSet) (h : N^b ≤ W F N A x e) :
    e ∈ edges (kruskalForest (W F N A x) H) := by
  induction e using Sym2.ind with
  | _ i j =>
    have a : H.Adj i j := he
    have ne := (H.adj_sub a).ne
    obtain ⟨p,_,w⟩ := chord_path (W F N A x) a
    have h₀ : s(i,j) ∈ (kruskalForest (W F N A x) H).edgeSet := by
      cases p with
      | nil => exact absurd rfl ne
      | @cons _ z _ d u =>
        have k := w s(j,z) (by simp)
        have l : i = z := by
          by_contra no
          exact hg.1 ⟨j,i,z,no,⟨ne.symm,by rwa [Sym2.eq_swap]⟩,d.ne,h.trans k.2⟩
        rw [l,Sym2.eq_swap]
        exact k.1
    exact (Set.Finite.mem_toFinset _).mpr h₀

end
end NewtonI.Start

