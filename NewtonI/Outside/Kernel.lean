import NewtonI.Focus.Physical
import NewtonI.Dressed.Mutual
import NewtonI.Cycles.Integral
import NewtonI.Outside.Series
import CoulombR3.Section3.External
import CoulombR3.Section3.ExternalBounds

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open scoped Classical Sym2
open NewtonI.Outside CoulombR3.Section3.Exterior
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}
variable (S : Trial A) {k : ℝ}

/-- Exterior kernels of the two histories, including the step multiplier. -/
def extKernel (k : ℝ) : Kernel (Fin A.n) := fun l =>
  if l.IsDiag then 0 else R.word S k l

lemma extKernel_diag {l : PairId A.n} (h : l.IsDiag) : R.extKernel S k l = 0 := by
  simp [extKernel,h]

lemma extKernel_eq {l : PairId A.n} (h : ¬ l.IsDiag) :
    R.extKernel S k l = R.word S k l := by
  simp [extKernel,h]

lemma extKernel_meas (k : ℝ) (l : PairId A.n) : Measurable (R.extKernel S k l) := by
  unfold extKernel
  split
  · exact measurable_const
  · exact R.word_meas S k l

lemma extKernel_eval (hk : 0 ≤ k) {l : PairId A.n} (h : ¬ l.IsDiag)
    (ht : t ∈ R.commonSet S) :
    R.extKernel S k l t = ENNReal.ofReal (k * R.bare S l t) := by
  rw [R.extKernel_eq S h,R.word_eval S k l ht]

lemma kernel_bdd (e : Edge A.n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ R.commonSet S, R.kernel S e e t ≤ M := by
  have hc := R.kernel_cont S e e (R.common_left S) (R.common_right S)
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro t ht
  exact (hM (mem_image_of_mem _ ht)).trans (le_max_right _ _)

lemma extKernel_bounded (hk : 0 ≤ k) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ l t, t ∈ R.commonSet S →
      R.extKernel S k l t ≤ ENNReal.ofReal L := by
  choose M hM hb using fun e : Edge A.n => R.kernel_bdd S e
  refine ⟨k * ∑ e, M e,mul_nonneg hk (Finset.sum_nonneg fun e _ => hM e),?_⟩
  intro l t ht
  by_cases hd : l.IsDiag
  · simp [R.extKernel_diag S hd]
  · rw [R.extKernel_eval S hk hd ht]
    apply ENNReal.ofReal_le_ofReal
    have he : R.bare S l t = R.kernel S (R.label l) (R.label l) t := rfl
    rw [he]
    refine mul_le_mul_of_nonneg_left ((hb _ t ht).trans ?_) hk
    exact Finset.single_le_sum (fun e _ => hM e) (Finset.mem_univ _)

lemma signed_enorm (ht : t ∈ R.commonSet S) (e : Edge A.n) :
    ‖R.signed S e t‖ₑ ≤ ENNReal.ofReal (R.kernel S e e t) := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (R.signed_bound S e ht)

lemma signed_kernel (hk : 1 ≤ k) (ht : t ∈ R.commonSet S) {l : PairId A.n}
    (hd : ¬ l.IsDiag) :
    ‖R.signed S (R.label l) t‖ₑ ≤ R.extKernel S k l t := by
  rw [R.extKernel_eval S (zero_le_one.trans hk) hd ht]
  refine (R.signed_enorm S ht (R.label l)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hb : R.bare S l t = R.kernel S (R.label l) (R.label l) t := rfl
  rw [← hb]
  exact le_mul_of_one_le_left (R.bare_nn S l t) hk

end
end NewtonI.Physical.Trial
