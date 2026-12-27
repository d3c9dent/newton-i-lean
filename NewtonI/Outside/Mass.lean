import NewtonI.Outside.Walk
import NewtonI.Outside.Deep
import NewtonI.Estimate.Weights
import NewtonI.Selection.Boundary

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open NewtonI.Outside NewtonI.Outside.Scheme CoulombR3.Section3.Exterior
set_option maxRecDepth 3800
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {P : Ranks} {c B C α ε : ℝ}

lemma prices (hε : ε ≤ 1) (hn : 1 ≤ R.N) :
    Append.Prices (R.N^P.ζ) (R.N^(1-ε)) R.eventW R.partW := by
  refine ⟨Real.rpow_pos_of_pos R.nn _,Real.one_le_rpow hn (sub_nonneg.mpr hε),
    R.part_nn,R.part_sum⟩

lemma rank_budget (h : R.rankControl P c B) :
    Append.rankBudget P.K P.r P.δ R.N (R.N^P.ζ) c B (R.marked P.ν) R.eventW R.partW :=
  h

lemma limits_scheme {H : (Complete A.n).Subgraph} {d : ℝ} {M : ℕ}
    {ξ : ℝ} {deep : Bool} (hd : 0 < d) (hM : 0 < M)
    (hlog : 0 < Real.log R.N)
    (hs : deep = false → CoulombR3.Section3.exteriorRank (R.marked P.ν) H < P.g) :
    (R.scheme S P H d M ξ deep).Limits P.r := by
  refine ⟨Nat.ceil_pos.mpr (mul_pos hd hlog),hM,P.hk,P.hd,P.hu,rfl,rfl,?_,?_⟩
  · intro hdeep
    simpa [scheme,rules] using hs hdeep
  · exact min_le_left _ _

variable {P : Ranks} {H : (Complete A.n).Subgraph} {d ξ : ℝ} {M : ℕ} {deep : Bool}

lemma weights_of (hval : (R.scheme S P H d M ξ deep).Valid)
    (hlim : (R.scheme S P H d M ξ deep).Limits P.r)
    (hsc : Append.Scale P.K P.r (⌈d*Real.log R.N⌉₊) P.δ R.N c B C α ε)
    (ha : 0 < α) (hε : ε ≤ 1) (hn : 1 ≤ R.N)
    (hr : R.rankControl P c B)
    (hw : deep = false → Append.Witness P.K P.r P.δ R.N (R.N^P.ζ) c B α ε H
      (R.marked P.ν) R.eventW R.partW)
    (hp : deep = true → Append.Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε)) R.eventW) :
    Weights (R.scheme S P H d M ξ deep) P.r R.N (R.N^P.ζ) c B C α ε
      R.eventW R.partW :=
  ⟨hlim,hval,by simpa [scheme,rules] using hsc,ha,R.prices hε hn,R.rank_budget hr,
    fun h => hw (by simpa [scheme] using h),
    fun h => hp (by simpa [scheme] using h)⟩

lemma pairs_of_deep
    (s : R.Stopped) (tr : R.traceSize) (hc : R.q.c ≤ 1/10)
    (hν : P.ν = R.L.nu) (htree : R.smallTrees 2 R.L.deltaStar)
    {ε : ℝ} (hε : 2*R.q.c ≤ ε)
    (hboost : boostC A * Real.log R.N ≤ R.N^(ε - 2*R.q.c))
    (hζ : boostC A * Real.log R.N ≤ R.N^(P.ζ - R.L.deltaStar - 2*R.q.c))
    (h : R.DeepSet H) :
    Append.Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε)) R.eventW :=
  R.deep_pairs s tr hc hν htree hε hboost hζ h

end
end NewtonI.Physical.Trial

