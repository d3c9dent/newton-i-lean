import NewtonI.Selection.Binary
import NewtonI.Selection.Fibre

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D K r ρ a b ζ : ℝ}

open Branches
variable (P : Ranks) (c B α : ℝ)

lemma paper_nn (H : Chart A) : 0 ≤ R.paperWeight P c B H :=
  weightP_nonneg _ _ _ _ _ _ R.part_nn H

lemma specified_nn (D : (Complete A.n).Subgraph) (k : ℕ) :
    0 ≤ specifiedRankSum (R.marked P.ν) D (R.paperWeight P c B) k := by
  apply Finset.sum_nonneg
  intro H _
  split
  · exact R.paper_nn P c B H
  exact le_rfl

lemma part_le_star (e : Edge A.n) :
    specifiedRankSum (R.marked P.ν) (dimer e) (R.paperWeight P c B) 1 ≤
      R.starZ P c B α e := by
  let f := fun g => tilt29 R.N α 1 g *
    specifiedRankSum (R.marked P.ν) (dimer e) (R.paperWeight P c B) g
  have hs : 1 ∈ Finset.range (P.r+1) := Finset.mem_range.mpr (by have := P.range.2.1;omega)
  have hp (g : ℕ) (_ : g ∈ Finset.range (P.r+1)) : 0 ≤ f g :=
    mul_nonneg (Real.rpow_pos_of_pos R.nn _).le (R.specified_nn P c B _ _)
  have t := Finset.single_le_sum hp hs
  have h : tilt29 R.N α 1 1 = 1 := by simp [tilt29]
  change _ ≤ ∑ g ∈ Finset.range (P.r+1), f g
  apply le_trans _ t
  unfold f
  rw [h,one_mul]

lemma fibres_le {ι : Type} [Fintype ι] (g : ι → (Complete A.n).Subgraph) (hg : Injective g)
    (hd : ∀ x, dimer e ≤ g x) (hr : ∀ x, R.markRank P (g x) = 1) :
    (∑ x, ∑ H : Chart A with H.1.sub = g x, R.paperWeight P c B H) ≤ R.starZ P c B α e := by
  refine le_trans ?_ (R.part_le_star P c B α e)
  let f := fun x => Finset.univ.filter (fun H : Chart A => H.1.sub = g x)
  have dp : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint f := by
    intro x _ y _ ne
    exact Finset.disjoint_left.mpr (fun _ hx hy =>
      ne (hg ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)))
  refine (Finset.sum_biUnion (f:=fun H : Chart A => R.paperWeight P c B H) dp).symm.le.trans ?_
  unfold specifiedRankSum
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro H hh
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hh
    have eq := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ hd x,?_⟩
    exact (R.rank_eq P H).trans (eq.symm ▸ hr x)
  exact fun H _ _ => R.paper_nn P c B H

end
end NewtonI.Physical.Trial
