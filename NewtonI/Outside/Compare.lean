import NewtonI.Outside.Cost
import NewtonI.Linear.Second
import NewtonI.Mild.Motion
import NewtonI.Dressed.Proposition

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 1600000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open NewtonI.Outside NewtonI.Linear
set_option maxRecDepth 4000
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {k t : ℝ}

/-- Position signals on the common prefix, with values in `ℝ≥0∞`. -/
abbrev SignalR := Fin A.n → ℝ → ℝ≥0∞

lemma word_ge_kernel (hk : 1 ≤ k) (ht : t ∈ R.commonSet S) (l : PairId A.n) :
    ENNReal.ofReal (R.bare S l t) ≤ R.word S k l t := by
  by_cases ht' : t ∈ R.commonSet S
  · rw [R.word_eval S k l ht']
    exact ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left (R.bare_nn S l t) hk)
  · exact (ht' ht).elim

lemma signed_word (hk : 1 ≤ k) (ht : t ∈ R.commonSet S) (e : Edge A.n) :
    ‖R.signed S e t‖ₑ ≤ R.word S k (key e) t := by
  have hd : ¬ (key e).IsDiag := key_ne e
  rw [R.word_eval S k _ ht]
  refine (R.signed_enorm S ht e).trans (ENNReal.ofReal_le_ofReal ?_)
  have hb : R.bare S (key e) t = R.kernel S e e t := by
    unfold bare
    rw [label,edge_key]
  rw [← hb]
  exact le_mul_of_one_le_left (R.bare_nn S _ t) hk

/-- Exterior solution driven by bounded measurable signals on `V`.
Measured positions need only be measurable; exterior particles solve the
second-order equation in integral form. -/
structure Exterior (H : (Complete A.n).Subgraph) where
  z : Fin A.n → ℝ → R3
  v : Fin A.n → ℝ → R3
  inside : ∀ i ∈ H.verts, ∀ t ∈ R.commonSet S, ‖z i t‖ ≤ 1
  meas : ∀ i ∈ H.verts, Measurable (z i)
  motion : ∀ i, i ∉ H.verts →
    Motion (R.commonTime S) (z i) (v i)
      (fun t => ∑ j : Fin A.n, if i = j then 0 else
        R.signed S (R.label s(i,j)) t (z i t - z j t))

namespace Exterior
variable {H : (Complete A.n).Subgraph} (U : R.Exterior S H)

lemma rest (i : Fin A.n) (hi : i ∉ H.verts) :
    U.z i 0 = 0 ∧ U.v i 0 = 0 :=
  (U.motion i hi).zero (R.common_zero S)

lemma cz_ext {i : Fin A.n} (hi : i ∉ H.verts) :
    ContinuousOn (U.z i) (R.commonSet S) :=
  (U.motion i hi).cx

lemma cv_ext {i : Fin A.n} (hi : i ∉ H.verts) :
    ContinuousOn (U.v i) (R.commonSet S) :=
  (U.motion i hi).cv

lemma aemeas_z (i : Fin A.n) :
    AEMeasurable (U.z i) (volume.restrict (R.commonSet S)) := by
  by_cases hi : i ∈ H.verts
  · exact (U.meas i hi).aemeasurable
  · exact (Exterior.cz_ext (R := R) (S := S) U hi).aemeasurable measurableSet_Icc

lemma force_bound (hk : 1 ≤ k) (ht : t ∈ R.commonSet S) {i : Fin A.n} :
    ‖∑ j : Fin A.n, if i = j then 0 else
        R.signed S (R.label s(i,j)) t (U.z i t - U.z j t)‖ₑ ≤
      ∑ j : Fin A.n, if i = j then 0 else
        R.word S k s(i,j) t * (‖U.z i t‖ₑ + ‖U.z j t‖ₑ) := by
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  split_ifs with hij
  · simp
  · have hd : i ≠ j := hij
    have hs := R.signed_word S hk ht (Edge.make hd)
    have hn : ‖R.signed S (R.label s(i,j)) t (U.z i t - U.z j t)‖ₑ ≤
        ‖R.signed S (R.label s(i,j)) t‖ₑ * ‖U.z i t - U.z j t‖ₑ := by
      simp only [eNorm_eq_nnNorm]
      exact_mod_cast ContinuousLinearMap.le_opNNNorm
        (R.signed S (R.label s(i,j)) t) (U.z i t - U.z j t)
    refine hn.trans (mul_le_mul' ?_ ?_)
    · have he : R.label s(i,j) = Edge.make hd := edge_pair R.thre hd
      have hk' : key (Edge.make hd) = s(i,j) := key_make hd
      rw [he,← hk']
      exact hs
    · exact eNorm_sub_le

end Exterior

end
end NewtonI.Physical.Trial
