import NewtonI.Outside.Kernel
import NewtonI.Linear.Second
import CoulombR3.Section3.DiagonalTheorem

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open Linear
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {i : Fin A.n} {H : (Complete A.n).Subgraph} {t : ℝ}

/-- Diagonal coefficient of `(eq:diagonal)` at a measured label. -/
def diagCoeff (H : (Complete A.n).Subgraph) (i : Fin A.n) (t : ℝ) : Endo R3 :=
  ∑ j : Fin A.n, if i = j ∨ j ∈ H.verts then 0 else R.signed S (R.label s(i,j)) t

lemma c_diagCoeff (H : (Complete A.n).Subgraph) (i : Fin A.n) :
    ContinuousOn (R.diagCoeff S H i) (R.commonSet S) := by
  unfold diagCoeff
  refine continuousOn_finsetSum _ fun j _ => ?_
  split_ifs
  · exact continuousOn_const
  · exact R.c_signed S _

/-- The singleton diagonal system of `p:diag`. -/
def diagSystem (H : (Complete A.n).Subgraph) (i : Fin A.n) :
    Linear.System 0 (R.commonTime S) R3 :=
  ⟨R.common_zero S,R.diagCoeff S H i,R.c_diagCoeff S H i⟩

lemma diag_bound (ht : t ∈ R.commonSet S) :
    ‖R.diagCoeff S H i t‖ ≤
      ∑ j : Fin A.n, if i = j ∨ j ∈ H.verts then 0 else
        R.kernel S (R.label s(i,j)) (R.label s(i,j)) t := by
  unfold diagCoeff
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  split_ifs
  · simp
  · exact R.signed_bound S _ ht

end
end NewtonI.Physical.Trial
