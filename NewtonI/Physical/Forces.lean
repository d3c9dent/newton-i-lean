import NewtonI.Physical.Passage

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles
open scoped Classical
set_option maxRecDepth 3200

namespace Prefix
variable {A : Cover.Family} (P : Prefix A) {t : ℝ} {i j k : Fin A.n}

def push (i j : Fin A.n) (t : ℝ) := ∫ u in (0:ℝ)..t, P.force i j u
def smooth (i : Fin A.n) (ξ : Fin A.n → ℝ) (t : ℝ) :=
  ∫ u in (0:ℝ)..t, (∑ k, (1-ξ k) • P.force i k u) - P.E i u

lemma push_self (i : Fin A.n) (t : ℝ) : P.push i i t = 0 := by
  unfold push
  simp [force,pairForce_self]

lemma push_bound (h : i ≠ j) (ht : t ∈ P.J) : ‖P.push i j t‖ ≤ P.I i j := by
  have he : (fun u => ‖P.force i j u‖) = impulseDensity (A.n:ℝ)⁻¹ (P.y i j) := by
    funext u
    rw [force,pairForce,norm_smul,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ (A.n:ℝ)⁻¹),
      norm_coulombK]; rfl
  apply (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
  rw [he]
  exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun _ => mul_nonneg (by positivity) (by positivity))
    ((P.orbit h).ci.intervalIntegrable_of_Icc P.origin)

lemma integrated (i : Fin A.n) (α : Fin A.n → ℝ) (ht : t ∈ P.J) :
    (∫ u in (0:ℝ)..t, ∑ k, α k • P.force i k u) = ∑ k, α k • P.push i k t := by
  rw [intervalIntegral.integral_finsetSum (f:=fun k u => α k • P.force i k u)
    (fun k _ => (((P.cforce i k).mono (uIcc_subset_Icc P.zero ht)).intervalIntegrable).smul (α k))]
  simp_rw [intervalIntegral.integral_smul,push]

lemma vel_eq (i : Fin A.n) (ht : t ∈ P.J) :
    P.V i t - (P.x i).2 = ∑ k, P.push i k t := by
  have hc : ContinuousOn (fun u => acc (P.z u) i) P.J := by
    simp_rw [acc_eq_sum]
    exact continuousOn_finsetSum _ (fun k _ => P.cforce i k)
  have hd : ∀ u ∈ P.J, HasDerivWithinAt (P.V i) (acc (P.z u) i) P.J u :=
    fun _ hu => (P.regular.dv hu i).hasDerivWithinAt
  have h₀ : P.V i 0 = (P.x i).2 := by rw [V,P.regular.initial]
  rw [← h₀,← increment hd hc ht]
  simp_rw [acc_eq_sum]
  simpa only [one_smul] using (P.integrated i (fun _ => 1) ht)

lemma smooth_eq (i : Fin A.n) (ξ : Fin A.n → ℝ) (ht : t ∈ P.J) :
    P.smooth i ξ t = (∑ k, P.push i k t) - (∑ k, ξ k • P.push i k t) -
      (∫ u in (0:ℝ)..t, P.E i u) := by
  have hc : ContinuousOn (fun u => ∑ k, (1-ξ k) • P.force i k u) P.J :=
    continuousOn_finsetSum _ (fun k _ => (P.cforce i k).const_smul (1-ξ k))
  rw [smooth,intervalIntegral.integral_sub ((hc.mono (uIcc_subset_Icc P.zero ht)).intervalIntegrable)
    (((P.cE i).mono (uIcc_subset_Icc P.zero ht)).intervalIntegrable),
    P.integrated i (fun k => 1-ξ k) ht]
  simp_rw [sub_smul,one_smul,Finset.sum_sub_distrib]

/-- Exact removal of the mutual edge and restoration of all other
retained neighbours, with the mask frozen at the prefix endpoint. -/
theorem restore (h : i ≠ j) (ξ : Fin A.n → ℝ) (ht : t ∈ P.J) :
    P.prim i j t = P.smooth i ξ t - (1-ξ j) • P.push i j t +
      ∑ k ∈ others i j, ξ k • P.push i k t := by
  rw [P.smooth_eq i ξ ht,others,Finset.sum_erase_eq_sub
    (Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩),
    Finset.sum_erase_eq_sub (Finset.mem_univ _),P.push_self,smul_zero,sub_smul,one_smul,
    ← P.vel_eq i ht,prim,U,intervalIntegral.integral_add
      (((P.cforce i j).mono (uIcc_subset_Icc P.zero ht)).intervalIntegrable)
      (((P.cE i).mono (uIcc_subset_Icc P.zero ht)).intervalIntegrable),push]
  abel

end Prefix

end
end NewtonI.Physical
