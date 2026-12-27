import NewtonI.Outside.Payoff
import NewtonI.Outside.Compare
import NewtonI.Mild.Motion
import NewtonI.Diagonal.Binary
import NewtonI.Outside.Limit
import NewtonI.Dress.Basis

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 2000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open NewtonI.Outside NewtonI.Outside.Scheme NewtonI.Outside.Network
open NewtonI.Linear NewtonI.Linear.System NewtonI.Dress
open CoulombR3.Section3 CoulombR3.Section3.Exterior
set_option maxRecDepth 4000
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {k t s : ℝ} {i : Fin A.n}
variable {H : (Complete A.n).Subgraph}

lemma common_uIcc (ht : t ∈ R.commonSet S) : uIcc 0 t ⊆ R.commonSet S :=
  uIcc_subset_Icc ⟨le_rfl,R.common_zero S⟩ ht

/-- Free second-order motion on the common prefix. -/
def freeMotion : System 0 (R.commonTime S) R3 :=
  ⟨R.common_zero S,fun _ => 0,continuousOn_const⟩

lemma free_path (hs : s ∈ R.commonSet S) (z : R3 × R3) :
    ∀ t ∈ R.commonSet S,
      HasDerivWithinAt (fun t => z.1+(t-s)•z.2) z.2 (R.commonSet S) t ∧
      HasDerivWithinAt (fun _ : ℝ => z.2) (0:R3) (R.commonSet S) t := by
  intro t ht
  refine ⟨?_,hasDerivWithinAt_const _ _ _⟩
  have hd : HasDerivWithinAt (fun t : ℝ => t-s) 1 (R.commonSet S) t :=
    (hasDerivWithinAt_id t _).sub_const s
  simpa using hd.smul_const z.2 |>.const_add z.1

lemma free_transfer (hs : s ∈ R.commonSet S) (ht : t ∈ R.commonSet S) (z : R3 × R3) :
    (R.freeMotion S).transfer t s z = (z.1+(t-s)•z.2,z.2) := by
  have hsub : uIcc s t ⊆ R.commonSet S := uIcc_subset_Icc hs ht
  have hu := (R.freeMotion S).unique hs ht
    (x:=fun t => z.1+(t-s)•z.2) (v:=fun _ => z.2)
    (fun u hu => ((R.free_path S hs z u (hsub hu)).1).mono hsub)
    (fun u hu => by
      have := ((R.free_path S hs z u (hsub hu)).2).mono hsub
      simpa [freeMotion] using this)
  have hstart : (z.1+(s-s)•z.2,z.2) = z := by simp
  calc ((R.freeMotion S).transfer t s) z
      = ((R.freeMotion S).transfer t s) (z.1+(s-s)•z.2,z.2) := by rw [hstart]
    _ = (z.1+(t-s)•z.2,z.2) := hu.symm

lemma free_response (hs : s ∈ R.commonSet S) (ht : t ∈ R.commonSet S) (g : R3) :
    (R.freeMotion S).response t s g = (t-s)•g := by
  rw [response_apply,Linear.System.X,R.free_transfer S hs ht]
  simp

/-- Double integration from rest for an integral solution. -/
lemma rest_bound {z v g : ℝ → R3}
    (hm : Motion (R.commonTime S) z v g)
    (ht : t ∈ R.commonSet S) :
    ‖z t‖ₑ ≤ ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) * ‖g u‖ₑ := by
  rw [hm.position ht]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
  rw [eNorm_smul, Real.eNorm_eq_ofReal (sub_nonneg.mpr hu.2)]

namespace Exterior
variable {H : (Complete A.n).Subgraph} (U : R.Exterior S H)

lemma singleton_sub (hk : 1 ≤ k) (hi : i ∉ H.verts)
    (ht : t ∈ R.commonSet S) :
    ‖U.z i t‖ₑ ≤
      ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) *
        ∑ j : Fin A.n, if i = j then 0 else
          R.word S k s(i,j) u * (‖U.z i u‖ₑ + ‖U.z j u‖ₑ) := by
  have hr := R.rest_bound S (U.motion i hi) ht
  refine hr.trans (setLIntegral_mono' measurableSet_Icc fun u hu => ?_)
  have hu' : u ∈ R.commonSet S := ⟨hu.1,hu.2.trans ht.2⟩
  exact mul_le_mul_right (Exterior.force_bound R S U hk hu') _

end Exterior

lemma word_bdd (hk : 0 ≤ k) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ e u, u ∈ R.commonSet S →
      R.word S k e u ≤ ENNReal.ofReal L := by
  choose M hM hb using fun e : Edge A.n => R.kernel_bdd S e
  refine ⟨k * ∑ e, M e,mul_nonneg hk (Finset.sum_nonneg fun e _ => hM e),?_⟩
  intro e u hu
  rw [R.word_eval S k e hu]
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_left ?_ hk
  have he : R.bare S e u = R.kernel S (R.label e) (R.label e) u := rfl
  rw [he]
  exact (hb _ u hu).trans
    (Finset.single_le_sum (fun e _ => hM e) (Finset.mem_univ _))

end
end NewtonI.Physical.Trial
