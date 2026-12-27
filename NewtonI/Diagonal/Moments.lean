import NewtonI.Focus.Physical
import NewtonI.Cycles.Matching
import NewtonI.Diagonal.Regular
import NewtonI.Outside.Walk
import CoulombR3.Section3.WordsMoment
import CoulombR3.Section3.DiagonalTransfer

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 2000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open CoulombR3.Section3 CoulombR3.Section3.Exterior CoulombR3.Section3.Diagonal
set_option maxRecDepth 3600
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {k Cdagger d ε : ℝ} {l : PairId A.n}

/-- Diagonal kernels of the two histories, including the step multiplier. -/
def diagKernel (k : ℝ) : Kernel (Fin A.n) := fun l =>
  if l.IsDiag then 0 else R.word S k l

lemma diagKernel_meas (k : ℝ) (l : PairId A.n) : Measurable (R.diagKernel S k l) := by
  unfold diagKernel
  split
  · exact measurable_const
  · exact R.word_meas S k l

lemma diagKernel_limited (hk : 0 ≤ k) :
    Limited (R.diagKernel S k) (R.commonTime S) := by
  obtain ⟨L,hL,hb⟩ := R.extKernel_bounded S hk
  refine ⟨L,hL,?_⟩
  intro e t ht
  by_cases hd : e.IsDiag
  · simp [diagKernel, hd]
  · simp [diagKernel, hd, R.word_eq_kernel S hd]
    exact hb e t ht

lemma moment_word (hk : 0 ≤ k) {l : PairId A.n} (hd : ¬ l.IsDiag) :
    edgeMoment (R.diagKernel S k) (R.τ₀ S) (R.commonTime S) l =
      ENNReal.ofReal (k * R.m₀ S l) := by
  have hc : ContinuousOn (fun t => |t - R.τ₀ S l| * R.bare S l t) (R.commonSet S) :=
    ((continuousOn_id.sub continuousOn_const).abs).mul (R.bare_cont S l)
  have hi : IntegrableOn (fun t => |t - R.τ₀ S l| * R.bare S l t) (R.commonSet S) volume :=
    hc.integrableOn_Icc (μ := volume)
  unfold edgeMoment
  have heq :
      (∫⁻ t in Icc (0:ℝ) (R.commonTime S),
          ENNReal.ofReal |t - R.τ₀ S l| * R.diagKernel S k l t) =
        ENNReal.ofReal (∫ t in R.commonSet S, k * (|t - R.τ₀ S l| * R.bare S l t)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hi.const_mul k)]
    · refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      simp [diagKernel, hd, R.word_eval S k l ht]
      rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      congr 1
      ring
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
      exact mul_nonneg hk (mul_nonneg (abs_nonneg _) (R.bare_nn S l t))
  rw [heq, integral_const_mul, R.chosen_center S l]

lemma moments_bdd :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l, R.m₀ S l ≤ C := by
  refine ⟨∑ l, R.m₀ S l, Finset.sum_nonneg fun l _ => R.m₀_nn S l, ?_⟩
  intro l
  exact Finset.single_le_sum (fun l _ => R.m₀_nn S l) (Finset.mem_univ l)

lemma word_moments (w : R.WordData S k Cdagger d) (he : R.binarySet = S.binarySet)
    (hk : 0 ≤ k) :
    WordMoments (⊤ : SimpleGraph (Fin A.n)) (R.regularSet S) R.N (R.L.chi/5)
      (R.commonTime S) (k * (1 + ∑ l, R.m₀ S l)) (R.diagKernel S k) := by
  have hmatch := w.matching he (⊤ : (Complete A.n).Subgraph)
  refine ⟨?_, R.diagKernel_meas S k, R.τ₀ S, ?_⟩
  · intro e he' f hf' ha
    exact hmatch e he' f hf' ha
  · intro e he'
    have hd : ¬ e.IsDiag := (⊤ : SimpleGraph (Fin A.n)).not_isDiag_of_mem_edgeSet he'
    have hτ : R.τ₀ S e ∈ R.commonSet S :=
      (R.minimum S (R.label e) (S.label e)).choose_spec.1
    refine ⟨hτ, ?_, ?_⟩
    · intro hr
      have hm : R.m₀ S e ≤ R.repeatLimit := hr.1
      rw [R.moment_word S hk hd]
      have hpow : R.N^(R.L.chi/5) * R.repeatLimit = 1 := by
        unfold repeatLimit
        rw [← Real.rpow_add R.nn]
        ring_nf
        exact Real.rpow_zero _
      have hmul : R.N^(R.L.chi/5) * (k * R.m₀ S e) ≤ k := by
        have h1 := mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg R.nn.le (R.L.chi/5))
        have h2 := mul_le_mul_of_nonneg_left h1 hk
        have h3 : k * (R.N^(R.L.chi/5) * R.m₀ S e) ≤ k * (R.N^(R.L.chi/5) * R.repeatLimit) := h2
        rw [hpow, mul_one] at h3
        convert h3 using 1
        ring
      have hsum : k ≤ k * (1 + ∑ l, R.m₀ S l) :=
        le_mul_of_one_le_right hk (by
          have := Finset.sum_nonneg (s := Finset.univ) (fun l _ => R.m₀_nn S l)
          linarith)
      have hnn : 0 ≤ R.N^(R.L.chi/5) := Real.rpow_nonneg R.nn.le _
      rw [← ENNReal.ofReal_mul hnn]
      exact ENNReal.ofReal_le_ofReal (hmul.trans hsum)
    · rw [R.moment_word S hk hd]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb : R.m₀ S e ≤ ∑ l, R.m₀ S l :=
        Finset.single_le_sum (fun l _ => R.m₀_nn S l) (Finset.mem_univ e)
      have := mul_le_mul_of_nonneg_left hb hk
      refine this.trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith) hk

lemma diag_mass (s : R.Stopped) (s' : S.Stopped) (a : R.traceSize) (a' : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀) (hk : 0 ≤ k) (l : PairId A.n) (_hd : ¬ l.IsDiag)
    (hb : ¬ R.P.tiny (R.label l)) (hb' : ¬ S.P.tiny (S.label l))
    (hw : R.eventW l ≤ R.N^(2*ε)) (hv : S.eventW l ≤ S.N^(2*ε))
    (hC : 2 ≤ Cdagger)
    (hdR : 2 * R.q.df ≤ R.q.D) (hdS : 2 * S.q.df ≤ S.q.D)
    (hexp : 2*ε + R.L.chi + 2*R.q.c ≤ 1)
    (hexp' : 2*ε + S.L.chi + 2*S.q.c ≤ 1)
    (hN : R.N = S.N) :
    (∫⁻ t in R.commonSet S, R.diagKernel S k l t) ≤
      ENNReal.ofReal (k * (R.secantC S * (1+Cdagger) * R.Z *
        Real.sqrt (R.eventW l * S.eventW l))) := by
  have hc := R.bare_cont S l
  have hi : IntegrableOn (R.bare S l) (R.commonSet S) volume :=
    hc.integrableOn_Icc (μ := volume)
  have heq :
      (∫⁻ t in R.commonSet S, R.diagKernel S k l t) =
        ENNReal.ofReal (k * ∫ t in R.commonSet S, R.bare S l t) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul k)]
    · refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      simp [diagKernel, _hd, R.word_eval S k l ht]
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
      exact mul_nonneg hk (R.bare_nn S l t)
  rw [heq]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hk)
  have hsec := R.regular_secant S (Cdagger := Cdagger) (ε := ε) s s' a a' hz
    hb hb' (by simpa [eventW] using hw) (by simpa [eventW] using hv)
    hC hdR hdS hexp hexp' hN measurableSet_Icc
    (subset_inter (R.common_left S) (R.common_right S))
  simpa [bare, eventW] using hsec

end
end NewtonI.Physical.Trial
