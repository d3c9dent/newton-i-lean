import NewtonI.Focus.Exponent
import NewtonI.Dressed.Proposition
import NewtonI.Words.Integral

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing Focus
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R S : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}
variable {k c d Z : ℝ} {l : PairId A.n}

abbrev bare (l : PairId A.n) := R.kernel S (R.label l) (S.label l)
abbrev m₀ (l : PairId A.n) := R.repetition S (R.label l) (S.label l)
def regularSet := {l | R.m₀ S l ≤ R.repeatLimit ∧ ¬ R.P.tiny (R.label l)}
def τ₀ (l : PairId A.n) := (R.minimum S (R.label l) (S.label l)).choose

lemma bare_cont (l : PairId A.n) : ContinuousOn (R.bare S l) (R.commonSet S) :=
  R.kernel_cont S _ _ (R.common_left S) (R.common_right S)
lemma bare_nn (l : PairId A.n) (t : ℝ) : 0 ≤ R.bare S l t := R.kernel_nonneg S _ _ _
lemma m₀_nn (l : PairId A.n) : 0 ≤ R.m₀ S l := R.rep_nn S _ _
lemma chosen_center (l : PairId A.n) :
    (∫ t in R.commonSet S, |t-R.τ₀ S l| * R.bare S l t) = R.m₀ S l :=
  (R.minimum S (R.label l) (S.label l)).choose_spec.2

def wordCenters : Words.Centers (PairId A.n) where
  τ := R.τ₀ S
  a l := if l ∈ R.regularSet S then R.τ₀ S l else R.eventT l
  b l := if l ∈ R.regularSet S then R.τ₀ S l else S.eventT l
  U l := if l ∈ R.regularSet S then 1 else 1+R.m₀ S l
  one l := by split; exact le_rfl; exact le_add_of_nonneg_right (R.m₀_nn S _)

def word (k : ℝ) (l : PairId A.n) :=
  (R.commonSet S).piecewise (fun t => ENNReal.ofReal (k*R.bare S l t)) 0

lemma word_meas (k : ℝ) (l : PairId A.n) : Measurable (R.word S k l) :=
  (ENNReal.continuous_ofReal.comp_continuousOn
    ((continuousOn_const (c:=k)).mul (R.bare_cont S l))).measurable_piecewise
    continuous_zero.continuousOn measurableSet_Icc

lemma word_eval (k : ℝ) (l : PairId A.n) (ht : t ∈ R.commonSet S) :
    R.word S k l t = ENNReal.ofReal (k*R.bare S l t) := piecewise_eq_of_mem _ _ _ ht

abbrev meanCost (l : PairId A.n) :=
  ∫ t in R.commonSet S, (R.wordCenters S).d l t * R.bare S l t

lemma mean_nn (l : PairId A.n) : 0 ≤ R.meanCost S l :=
  setIntegral_nonneg measurableSet_Icc (fun _ _ =>
    mul_nonneg ((R.wordCenters S).dn _ _) (R.bare_nn S _ _))

lemma moment_real (hk : 0 ≤ k) (l : PairId A.n) :
    Words.moment (R.word S k) (R.wordCenters S) (R.commonTime S) l =
      ENNReal.ofReal (k*R.meanCost S l) := by
  have hi : IntegrableOn (fun t => (R.wordCenters S).d l t * R.bare S l t) (R.commonSet S) volume := (((R.wordCenters S).cd l).continuousOn.mul (R.bare_cont S l)).integrableOn_Icc (μ:=volume)
  unfold meanCost
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (hi.const_mul k)]
  · apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only
    rw [R.word_eval S k l ht,← ENNReal.ofReal_mul ((R.wordCenters S).dn _ _),mul_left_comm]
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=R.commonTime S))]
    with t _
  exact mul_nonneg hk (mul_nonneg ((R.wordCenters S).dn _ _) (R.bare_nn S _ _))

end
end NewtonI.Physical.Trial
