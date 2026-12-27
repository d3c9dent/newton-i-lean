import NewtonI.Dressed.Proposition
import NewtonI.Dressed.Size

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical Sym2
open Dress Linear Series
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {e : Edge A.n} {C c B α ξ : ℝ} {P : Ranks}

/-- Joint binary transfer of `p:diag`, from `l:dressed`. -/
theorem joint_binary
    (a : R.DiagReady P c B α ξ (diagCost A))
    (b : S.DiagReady P c B α ξ (diagCost A))
    (h : R.SameCell S e) (hn : Allowance R.N c ξ)
    (hp : A.b^diagPower A ≤ R.N^(ξ/8))
    (J : Finset (Outside e.l e.r)) (K : Finset (Outside e.r e.l)) :
    Uniform (R.pairSystem S e J K) (R.N^(6*ξ)) :=
  R.lemma_dressed S a b h hn hp J K

lemma joint_binary_bound
    (a : R.DiagReady P c B α ξ (diagCost A))
    (b : S.DiagReady P c B α ξ (diagCost A))
    (h : R.SameCell S e) (hn : Allowance R.N c ξ)
    (hp : A.b^diagPower A ≤ R.N^(ξ/8))
    (J : Finset (Outside e.l e.r)) (K : Finset (Outside e.r e.l))
    {s t : ℝ} (hs : s ∈ R.commonSet S) (ht : t ∈ R.commonSet S) :
    ‖(R.pairSystem S e J K).transfer t s‖ ≤ R.N^(6*ξ) ∧
      ‖(R.pairSystem S e J K).response t s‖ ≤ R.N^(6*ξ)*|t-s| :=
  R.joint_binary S a b h hn hp J K s hs t ht

end
end NewtonI.Physical.Trial
