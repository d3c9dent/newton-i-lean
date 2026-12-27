import NewtonI.Reduce.Ranks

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
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D K r ρ a b ζ : ℝ}

variable (P : Ranks) {η α : ℝ}
open SimpleGraph

theorem lemma_grow (ha : 0 < α) (hb : 0 < b) (ht : 0 < η)
    (small : α < 1/10^7*((P.g:ℝ)+1)^(-4:ℤ))
    (st : R.bounded P (lim P.g k η)) {I : (Complete A.n).Subgraph}
    (seed : Seed R.N R.eventW k I) :
    let w := R.eventW
    let F := R.marked P.ν
    let move := Move R.N η α b w P.g k
    (∃ J, Ended R.N η α b w P.g k I J ∧ seedRank29 F J < P.g ∧
      R.N^(-(2:ℝ)) ≤ capFactor (R.N^P.ζ) w J * ∏ e ∈ edges J, w e) ∧
    (∀ J, Relation.ReflTransGen move I J →
      I ≤ J ∧ J.Connected ∧ J.edgeSet.ncard ≤ lim P.g k η ∧ seedRank29 F J < P.g ∧
      loss R.N w J ≤ loss R.N w I + 400*((P.g:ℝ)+1)^3*α ∧
      R.N^(-(2:ℝ)) ≤ capFactor (R.N^P.ζ) w J * ∏ e ∈ edges J, w e ∧
      ∀ L, move J L → J.edgeSet.ncard < L.edgeSet.ncard) ∧
    (∀ X : ℕ → (Complete A.n).Subgraph, X 0 = I →
      ∃ i ≤ lim P.g k η, ¬ move (X i) (X (i+1))) :=
  ⟨lemma_2_11_grow R.G.N_one (R.cap_ge P) ha hb ht small st
      seed.1 seed.2.1 seed.2.2.1 seed.2.2.2,
    fun _ h => every_prefix R.G.N_one (R.cap_ge P) ha hb ht small st seed h,
    terminates R.G.N_one ha hb ht small st seed⟩

end
end NewtonI.Physical.Trial
