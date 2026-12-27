import NewtonI.Start.Stamp
import NewtonI.Start.Safe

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

open NewtonI.Particles Physical Physical.Trial Weights Timing
variable {U : Cover.Family} {P : Trial U} {e₀ f₀ : Edge U.n}
  {i j : Fin U.n} {l : PairId U.n} {S : Ranks}
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable (h : P.P.s = 0) (r₀ : Regular F P.P.x)
include h r₀

lemma cap_at_start (H : (Complete U.n).Subgraph) (v : ℝ) (hv : 0 < v) :
    capFactor v P.eventW H = capFactor v (W F P.N P.P.a.A₀ P.P.x) H := by
  have ng : ∀ e ∈ H.edgeSet, ¬Sym2.IsDiag e := fun _ he =>
    (Complete _).not_isDiag_of_mem_edgeSet (H.edgeSet_subset he)
  have eq (z : ℝ) : subgraphAbove P.eventW H z =
      subgraphAbove (W F P.N P.P.a.A₀ P.P.x) H z := by
    refine Subgraph.ext rfl ?_
    funext i j
    exact propext (and_congr_right (fun m => by rw [event_eq h r₀ (ng s(i,j) m)]))
  rw [capFactor,capFactor,negLogCap_eq_integral v hv _ _ (fun i _ => (P.event_pos i).le),
    negLogCap_eq_integral v hv _ _ (fun i _ => W_nn P.one P.P.a.cost F P.P.x i)]
  have zz : cycleRankAbove P.eventW H = cycleRankAbove (W F P.N P.P.a.A₀ P.P.x) H :=
    funext fun z => congrArg (fun a : (Complete U.n).Subgraph => graphNullity a.coe) (eq z)
  rw [zz]

lemma price_at_start (S : Ranks) (c B : ℝ) :
    P.paperWeight S c B = fun H => initialP (P.N^S.ζ) c B (Real.log P.N)
      (W F P.N P.P.a.A₀ P.P.x) H := by
  funext H
  have m := (Real.rpow_pos_of_pos P.nn S.ζ)
  rw [paperWeight,stamp_at_start h,initialP,weightP,weightP,cap_at_start h r₀ _ _ m]
  congr 1
  unfold edgeWeightProd
  apply Finset.prod_congr rfl
  intro e he
  have u := (Complete _).not_isDiag_of_mem_edgeSet
    (H.1.sub.edgeSet_subset (CoulombR3.Section2.mem_edgeFinset.mp he))
  simp only [initialStamps,event_eq h r₀ u]


end
end NewtonI.Start

