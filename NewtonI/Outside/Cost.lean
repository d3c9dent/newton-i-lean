import NewtonI.Outside.Mass

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 1600000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing Sync SimpleGraph
open scoped Classical Sym2
open NewtonI.Outside NewtonI.Outside.Scheme NewtonI.Words
open CoulombR3.Section3 CoulombR3.Section3.Exterior
set_option maxRecDepth 4000
variable {A : Cover.Family} (R : Trial A)
variable {P : Ranks} {C : ℝ}

lemma eventF_nn (H : Support (Fin A.n)) :
    0 ≤ R.eventF H (R.N^P.ζ) C :=
  supportF_nonneg (one_le_blockCount R.P.sample) H
    (capFactor_pos (R.N^P.ζ) R.eventW H).le R.partW R.part_nn C

lemma eventF_sum {Sch : Scheme (Fin A.n)} {c B α ε : ℝ}
    (hw : Weights Sch P.r R.N (R.N^P.ζ) c B C α ε R.eventW R.partW)
    (hm : 0 < blockCount R.N)
    {ret : Bool} {n : ℕ} {cut : Bool} {l : ℕ} {S : Finset (Support (Fin A.n))}
    (Lyr : Layer Sch ret P.r n cut l S) :
    ∑ H ∈ S, R.eventF H (R.N^P.ζ) C ≤
      Append.bound n R.N c (exponent ret cut l α ε) :=
  hw.summed hm Lyr

end
end NewtonI.Physical.Trial
