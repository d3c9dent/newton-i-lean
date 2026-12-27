import NewtonI.Selection.Terminal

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

variable (P : Ranks) (c B α ε : ℝ)

def Ranks.Tilt (P : Ranks) (α : ℝ) :=
  0 < α ∧ α*(P.r:ℝ) < 1 ∧ ∀ j < P.r, α < rankThreshold P.K P.δ j - rankThreshold P.K P.δ (j+1)

abbrev markRank (D : (Complete A.n).Subgraph) := seedRank29 (R.marked P.ν) D
abbrev rk (H : Chart A) := stampedRank (R.marked P.ν) H.1
abbrev sizeD (H : Chart A) := graphSizeD c B (Real.log R.N) H.1
abbrev extSum (H : Chart A) (j : ℕ) :=
  extensionWeight (R.marked P.ν) (R.paperWeight P c B) ⌊300*c*Real.log R.N⌋₊ H j

def Cases (k : ℕ) (D : (Complete A.n).Subgraph) (a s : ℕ → ℝ) :=
    (∃ i ≤ P.r, D = ⊥ ∧ R.rankTight P c B i ∧
      a = plain29 i ∧ s = fun _ => R.N^(-4/(P.K:ℝ))) ∨
    (D.Connected ∧ D.edgeSet.ncard ≤ k ∧ R.markRank P D ≤ P.r ∧
      R.N^(-2:ℝ) ≤ capFactor (R.N^P.ζ) R.eventW D *
        ∏ e ∈ (Set.toFinite D.edgeSet).toFinset, R.eventW e ∧
      a = tilt29 R.N α (R.markRank P D) ∧ s = fun _ => R.N^(-4*α))

def Chosen (D : (Complete A.n).Subgraph) (s : ℕ → ℝ) (H : Chart A) :=
  D ≤ H.1.sub ∧ R.rk P H < P.g ∧ R.sizeD c B H ≤ 100 ∧
    (∀ j ≤ P.r - R.rk P H,
      R.extSum P c B H j ≤ cutoff29 R.N α ε (rankThreshold P.K P.δ) (R.rk P H) j) ∧
    (∀ e ∈ cyclicEdgesOutside D H, s (R.rk P H) ≤ R.eventW e)

abbrev assigned (E : PairId A.n → Set ℝ) (H : Chart A) :=
  assigned29 R.eventμ R.timeTag E H

def Retains (k : ℕ) (d : ℝ) :=
  ∀ E : PairId A.n → Set ℝ, (∀ e, MeasurableSet (E e)) →
    (∀ e, (R.eventμ e).real (E e) ≤ R.N^(-d) * R.eventW e) →
  ∀ (D : (Complete A.n).Subgraph) (a s : ℕ → ℝ), R.Cases P c B α k D a s →
    1/2 ≤ ∑ H : Chart A, if R.Chosen P c B α ε D s H then
      selectionMass (R.marked P.ν) D P.r a (R.paperWeight P c B) H * R.assigned E H else 0

lemma bad_total (E : PairId A.n → Set ℝ) (he : ∀ e, MeasurableSet (E e)) (e : PairId A.n) :
    ∑ l, R.partW e l * timeBad29 R.eventμ R.timeTag E e l = (R.eventμ e).real (E e) := by
  simp_rw [← R.part_measure]
  exact time_total29 R.eventμ R.timeTag R.time_meas E he e

end
end NewtonI.Physical.Trial
