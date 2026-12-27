import NewtonI.Reduce.Seed
import CoulombR3.Section2.ReduceAll
import CoulombR3.Section2.DominantArms

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open CoulombR3.Section2.Reduction
open scoped Classical Sym2
set_option maxRecDepth 3500

/-- Fixed parameters of the integer rank cutoffs and the physical cap. -/
structure Ranks where
  K : ℕ
  hk : 10 ≤ K
  δ : ℝ
  hd : 0 < δ
  hu : δ < 1/10
  ζ : ℝ
  hz : 0 ≤ ζ
  ν : ℝ

namespace Ranks
variable (p : Ranks)
abbrev g := firstRank (K:=p.K) (by have := p.hk; omega) p.δ (-30)
abbrev r := firstRank (K:=p.K) (by have := p.hk; omega) p.δ (-64)
lemma range : p.K < p.g ∧ 100 ≤ p.r ∧ 4*p.g ≤ p.r := rank_range29 p.hk p.hd p.hu
end Ranks

abbrev Complete (n : ℕ) := (⊤ : SimpleGraph (Fin n))
abbrev stamped (n m : ℕ) := ConnStampedSubgraph (Complete n) (Fin m)

variable {A : Cover.Family} (R : Trial A) {d : ℝ}
variable (P : Ranks) {B c η α : ℝ}

abbrev paperWeight (c B : ℝ) :=
  weightP (G:=Complete A.n) (R.N^P.ζ) c B (Real.log R.N) R.eventW R.partW

def rankControl (c B : ℝ) :=
  ∀ j ≤ P.r, rankSum (R.marked P.ν) (R.paperWeight P c B) j ≤
    R.N ^ rankThreshold P.K P.δ j

lemma cap_ge : 1 ≤ R.N^P.ζ := Real.one_le_rpow R.one P.hz

def shortArms (c : ℝ) :=
  ∀ s : Finset (Complete A.n).Subgraph, (∀ D ∈ s, D.Connected ∧ D.coe.IsAcyclic ∧
    (∃ z, ∀ v, D.coe.dist z v ≤ 2) ∧ (D.edgeSet.ncard:ℝ) ≤ 2*Real.log R.N) →
    (∑ D ∈ s, ∏ e ∈ (Set.toFinite D.edgeSet).toFinset, R.eventW e) ≤ R.N ^ (5 + 4/c^2)

abbrev bounded (k : ℕ) :=
  Stops (R.marked P.ν) (Complete A.n) R.N R.eventW P.g k

/-- One choice of cutoffs gives all three bounds, uniformly over all physical
trials, including trials just reaching a stop. -/
theorem graphs_eventual (hd : P.δ < d) (hu : d < 1/10) (k m : ℕ) :
    ∀ᶠ B : ℝ in atTop, ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
    ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A, R.rankControl P c B →
      R.smallTrees k d ∧ R.shortArms c ∧ R.bounded P m := by
  filter_upwards [small_tree29 P.hk P.hd P.hu hd k,
    stops_of_control P.hk P.hd hd hu m] with B tree stop
  intro c hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (tree c hc),
    tendsto_natCast_atTop_atTop.eventually (stop c hc),
    tendsto_natCast_atTop_atTop.eventually (arms29 P.hk P.hd P.hu)] with n tr st ar
  intro A he R h
  subst n
  have hm := R.cap_ge P
  have hp := zero_lt_one.trans_le hm
  have h₀ := fun e => (R.event_pos e).le
  exact ⟨tr _ hp _ h₀ _ R.part_nn R.part_sum h,
    ar _ hp hc _ h₀ _ R.part_nn R.part_sum h,
    st _ hm _ h₀ _ R.part_nn R.part_sum h⟩

end
end NewtonI.Physical.Trial
