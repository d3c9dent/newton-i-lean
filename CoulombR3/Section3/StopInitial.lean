import CoulombR3.Section3.StopNoLocal
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Stop
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Orbit Diagonal
variable {P : GroupSystem n} {r : Coordinates.Range} {B : ExtendedBackground}
  {A D₀ Z : ℝ} {H : Full n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
  {f : Sym2 (Fin n) → LocalEdge P} {M₀ : ℕ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat
variable {p : LocalTestParams} {y : State n}

open PrefixMass
variable {s t : ℝ} {e : LocalEdge P}

namespace Track
variable (l : Track B A P) (m : s ∈ Icc 0 P.t₁)

variable (z : P.t₁ = 0) (reg : Start.Regular B (Start.snap P))
include l z reg

lemma initialW {j : Sym2 (Fin n)} (h : ¬ j.IsDiag) :
    Section3.total B A (labels l.size3 l.one) j = Start.W B n A (Start.snap P) j := by
  unfold Section3.total weight
  rw [Start.physical_weight z l.three reg,labels_spec _ _ _ h,l.size]

lemma initialS {j : Sym2 (Fin n)} (h : ¬ j.IsDiag) (i : Fin (blockCount n)) :
    stamps B A (labels l.size3 l.one) j i =
      Start.initialStamps (Start.W B n A (Start.snap P)) j i := by
  unfold stamps blockList
  rw [Start.zero_block z]
  unfold Start.initialStamps
  have u := Start.weight_eq reg A (labels l.size3 l.one j).left (labels l.size3 l.one j).right
  rw [labels_spec _ _ _ h,l.size] at u
  rw [u]

omit z reg in
lemma initialF (ν : ℕ → ℝ) :
    Pins.actualF (labels l.size3 l.one) ν = Start.special n (ν 0) (Start.snap P) := by
  ext j
  simp only [Pins.actualF,Start.special,Finset.mem_filter,Finset.mem_univ,true_and,
    SimpleGraph.mem_edgeFinset,show j ∈ (⊤ : SimpleGraph (Fin n)).edgeSet ↔ ¬j.IsDiag by simp]
  refine and_congr_right fun h => ?_
  have v := Start.scale_eq P (labels l.size3 l.one j).left (labels l.size3 l.one j).right
  rw [labels_spec _ _ _ h,l.size] at v
  rw [v,Pins.upper,l.size]
  simp only [neg_div]
  rfl

lemma initialZ (r : Coordinates.Range) (D Z : ℝ) :
    FirstEquality.mass r B A D Z (labels l.size3 l.one) =
    Start.Z ⊤ (blockCount n) ((n:ℝ)^r.ζ) D Z (Real.log n) (Start.W B n A (Start.snap P))
      (Start.special n (r.ν 0) (Start.snap P)) := by
  unfold FirstEquality.mass graphWeight Start.Z
  rw [l.initialF]
  apply congrArg
  have np := zero_lt_one.trans_le l.old
  exact Pins.costs_same (by positivity) _ _ _ (fun _ _ => l.total_nonneg _ _)
    (fun _ h => l.initialW z reg (not_isDiag_of_mem_edgeSet ⊤ h))
    (fun _ h => l.initialS z reg (not_isDiag_of_mem_edgeSet ⊤ h))

end Track

end
end CoulombR3.Section3.Stop
