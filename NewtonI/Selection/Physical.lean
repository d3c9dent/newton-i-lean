import NewtonI.Selection.Stamp
import NewtonI.Selection.Cap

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

abbrev eventμ (e : PairId A.n) := R.G.μ (R.label e)
abbrev timeTag (_ : PairId A.n) := tag A.D.B.hT R.P.sample
instance event_finite (e : PairId A.n) : IsFiniteMeasure (R.eventμ e) :=
  (R.G.extra _).ω.finite

lemma marked_sub (ν : ℝ) : (↑(R.marked ν) : Set _) ⊆ (Complete A.n).edgeSet := by
  rw [Complete,edgeSet_top]
  exact fun e he => (Finset.mem_filter.mp he).2.1

lemma time_meas (e : PairId A.n) (l : Fin (blockCount R.N)) :
    MeasurableSet {t | R.timeTag e t = l} := tag_meas A.D.B.hT R.P.sample l
lemma part_measure (e : PairId A.n) (l : Fin (blockCount R.N)) :
    (R.eventμ e).real {t | R.timeTag e t = l} = R.partW e l :=
  stamp_mass A.D.B.hT R.P.sample l (R.G.extra _).ω (R.G.path _).dd R.P.duration

lemma c_part (e : PairId A.n) (l : Fin (blockCount R.N)) :
    Continuous (fun t => (R.earlier t).partW e l) := by
  apply (R.c_omega (R.label e) (R.time_meas e l)).congr
  exact fun t => (R.earlier t).part_measure e l

variable (P : Ranks) (c B : ℝ)
abbrev Chart (A : Cover.Family) := stamped A.n (blockCount (A.n:ℝ))
lemma c_paper (H : Chart A) :
    Continuous (fun t => (R.earlier t).paperWeight P c B H) :=
  continuous_P (G:=Complete A.n) (m:=blockCount R.N) (zero_lt_one.trans_le (R.cap_ge P)) c B (Real.log R.N)
    (fun t => (R.earlier t).eventW) (fun t => (R.earlier t).event_pos)
    (fun e => R.c_weight (R.label e)) (fun t => (R.earlier t).partW) R.c_part H

abbrev rankZ (j : ℕ) := rankSum (R.marked P.ν) (R.paperWeight P c B) j

lemma c_rankZ (j : ℕ) : Continuous (fun t => (R.earlier t).rankZ P c B j) := by
  change Continuous (fun t => rankSum (R.marked P.ν) ((R.earlier t).paperWeight P c B) j)
  unfold rankSum
  refine continuous_finsetSum (f:=fun (H : Chart A) (t : ℝ) =>
    if stampedRank (R.marked P.ν) H.1 = j then (R.earlier t).paperWeight P c B H else 0)
    Finset.univ ?_
  intro H _
  by_cases hj : stampedRank (R.marked P.ν) H.1 = j
  · simp only [hj,↓reduceIte]
    exact R.c_paper P c B H
  simp only [hj,↓reduceIte]
  exact continuous_const

lemma c_selection (D : (Complete A.n).Subgraph) (a : ℕ → ℝ) :
    Continuous (fun t => selectionZ (R.marked P.ν) D P.r a ((R.earlier t).paperWeight P c B)) := by
  unfold selectionZ specifiedRankSum
  apply continuous_finsetSum
  intro j _
  apply Continuous.mul continuous_const
  refine continuous_finsetSum (f:=fun (H : Chart A) (t : ℝ) =>
    if D ≤ H.1.sub ∧ stampedRank (R.marked P.ν) H.1 = j then (R.earlier t).paperWeight P c B H else 0)
    Finset.univ ?_
  intro H _
  by_cases hj : D ≤ H.1.sub ∧ stampedRank (R.marked P.ν) H.1 = j
  · simp only [hj]
    exact R.c_paper P c B H
  simp only [hj,↓reduceIte]
  exact continuous_const

end
end NewtonI.Physical.Trial
