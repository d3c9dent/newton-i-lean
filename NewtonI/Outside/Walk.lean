import NewtonI.Outside.Setup

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 1200000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing Sync SimpleGraph
open scoped Classical Sym2
open NewtonI.Outside NewtonI.Words CoulombR3.Section3 CoulombR3.Section3.Exterior
set_option maxRecDepth 3800
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {k Cdagger d₀ ξ C s : ℝ} {M : ℕ}
variable {D : (Complete A.n).Subgraph}

lemma word_eq_kernel {l : PairId A.n} (hd : ¬ l.IsDiag) :
    R.word S k l = R.extKernel S k l :=
  (R.extKernel_eq S hd).symm

lemma edgeWord_kernel {l : ℕ} {E : Fin l → PairId A.n}
    (hE : ∀ j, E j ∈ support D) :
    edgeWordWeight (R.word S k) s E = edgeWordWeight (R.extKernel S k) s E := by
  unfold edgeWordWeight
  refine lintegral_congr fun t => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hd : ¬ (E j).IsDiag :=
    (Complete A.n).not_isDiag_of_mem_edgeSet
      (D.edgeSet_subset ((Set.Finite.mem_toFinset _).mp (hE j)))
  exact congrFun (R.word_eq_kernel S hd) _

lemma value_kernel (H : (Complete A.n).Subgraph) (r M m : ℕ) :
    value D H (R.regularSet S) R.binarySet r M m (R.word S k) (R.commonTime S) =
      value D H (R.regularSet S) R.binarySet r M m (R.word S k) (R.commonTime S) :=
  rfl

lemma gain_pow (n : ℕ) :
    (ENNReal.ofReal (R.N^(6*ξ)))^n = ENNReal.ofReal ((R.N^(6*ξ))^n) :=
  (ENNReal.ofReal_pow (Real.rpow_nonneg R.nn.le _) n).symm

lemma gain_visit (r M : ℕ) :
    (ENNReal.ofReal (R.N^(6*ξ)))^(2*r+M) =
      ENNReal.ofReal (R.N^visitPower ξ r M) := by
  rw [R.gain_pow,visitPower,← Real.rpow_natCast,← Real.rpow_mul R.nn.le]

variable {P : Ranks} {H₀ : (Complete A.n).Subgraph} {d a b ε δtree : ℝ} {deep : Bool}

lemma priced_paid (H : Support (Fin A.n)) (r m : ℕ) :
    (R.scheme S P H₀ d M ξ deep).priced H r m (R.word S k) (R.commonTime S) =
      R.paidWords S k ξ (realPart H R.binarySet) H r M m := by
  unfold Scheme.priced paidWords priceWords scheme rules
  dsimp
  rw [R.gain_visit]

lemma take_frame (H : Support (Fin A.n)) :
    Frame (realPart H R.binarySet) H R.binarySet :=
  Outside.frame H R.binarySet

lemma take_rank_null (h : (R.scheme S P H₀ d M ξ deep).Valid)
    {Rnk : ℕ} {ret : Bool} {H : Support (Fin A.n)}
    (ht : H ∈ (R.scheme S P H₀ d M ξ deep).takes ret Rnk) :
    graphNullity H.spanningCoe ≤ Rnk :=
  (null_le (R.marked P.ν) H (Finset.mem_filter.mp ht).2.1).trans
    ((R.scheme S P H₀ d M ξ deep).take_rank h ht)

lemma walk_bound (w : R.WordData S k Cdagger d₀)
    (t : R.CycleData P.g P.ζ δtree a b) (u : S.CycleData P.g P.ζ δtree a b)
    (hagree : ∀ e, ¬ e.IsDiag → e ∉ H₀.edgeSet →
      (e ∈ R.binarySet ↔ e ∈ S.binarySet))
    (hval : (R.scheme S P H₀ d M ξ deep).Valid)
    {Rnk : ℕ} {ret : Bool} {H : Support (Fin A.n)}
    (ht : H ∈ (R.scheme S P H₀ d M ξ deep).takes ret Rnk)
    (hsz : (support H).card ≤ 200*blockCount R.N)
    (hc : extraConst k ≤ A.b)
    (hf : priceFits R.q (profilePower A) k d₀ ξ ε Rnk M (Sync.size P.g b))
    (hC : complexity Rnk M (Sync.size P.g b) ≤ C) (m : ℕ) :
    (R.scheme S P H₀ d M ξ deep).priced H Rnk m (R.word S k) (R.commonTime S) ≤
      ENNReal.ofReal (
        R.N^(ε-(m:ℝ)*(R.L.chi/5)) *
          (R.wordC S k Cdagger*R.P.a.A₀*Real.log R.N)^(support (realPart H R.binarySet)).card *
          walkLn Rnk (support (realPart H R.binarySet)).card A.T *
          Real.sqrt (R.eventF H (R.N^P.ζ) C * S.eventF H (R.N^P.ζ) C)) := by
  rw [R.priced_paid S]
  have hdis : Disjoint H₀.edgeSet H.edgeSet :=
    (Finset.mem_filter.mp ht).2.2.2.2.2.1
  have hsup : ∀ e ∈ support H, e ∈ R.binarySet ↔ e ∈ S.binarySet := by
    intro e he
    have heE : e ∈ H.edgeSet := (Set.Finite.mem_toFinset _).mp he
    have hnot : e ∉ H₀.edgeSet := Set.disjoint_right.mp hdis heE
    have hd : ¬ e.IsDiag :=
      (Complete A.n).not_isDiag_of_mem_edgeSet (H.edgeSet_subset heE)
    exact hagree e hd hnot
  exact R.lemma_walkintegral S w t u hsup (R.take_frame H)
    (R.take_rank_null S hval ht) hsz hc hf hC m

end
end NewtonI.Physical.Trial
