import NewtonI.Transfer.Tide

/-! Direct sum with a free centre in the Euclidean norm, and arbitrary
continuous bounded position couplings in the acceleration equations. -/
open MeasureTheory Set Function Filter
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI
open Linear Binary Pair
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8192

namespace Linear.System
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
def perturb (S : System a b E) (L : ℝ → Endo E) (h : ContinuousOn L (Icc a b)) :
    System a b E := ⟨S.span,fun t => S.L t + L t,S.cont.add h⟩

def injX : R3 →L[ℝ] Phase := euclidean.toContinuousLinearMap.comp
  (ContinuousLinearMap.inl ℝ R3 R3)
def injY : R3 →L[ℝ] Phase := euclidean.toContinuousLinearMap.comp
  (ContinuousLinearMap.inr ℝ R3 R3)
def outX : Phase →L[ℝ] R3 := (ContinuousLinearMap.fst ℝ R3 R3).comp
  euclidean.symm.toContinuousLinearMap
def outY : Phase →L[ℝ] R3 := (ContinuousLinearMap.snd ℝ R3 R3).comp
  euclidean.symm.toContinuousLinearMap

lemma phase_norm_sq (z : Phase) : ‖z‖^2 = ‖outX z‖^2 + ‖outY z‖^2 := by
  have h := norm_euclidean_sq (euclidean.symm z)
  rw [euclidean.apply_symm_apply] at h
  exact h
lemma outX_norm (z : Phase) : ‖outX z‖ ≤ ‖z‖ :=
  le_of_sq_le_sq (by rw [phase_norm_sq]; linarith [sq_nonneg ‖outY z‖]) (norm_nonneg _)
lemma outY_norm (z : Phase) : ‖outY z‖ ≤ ‖z‖ :=
  le_of_sq_le_sq (by rw [phase_norm_sq]; linarith [sq_nonneg ‖outX z‖]) (norm_nonneg _)
@[simp] lemma injX_norm (z : R3) : ‖injX z‖ = ‖z‖ := by
  have h : ‖injX z‖^2 = ‖z‖^2 := by
    change ‖euclidean (z,0)‖^2 = _
    simp [norm_euclidean_sq]
  exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _)) (le_of_sq_le_sq h.ge (norm_nonneg _))
@[simp] lemma injY_norm (z : R3) : ‖injY z‖ = ‖z‖ := by
  have h : ‖injY z‖^2 = ‖z‖^2 := by
    change ‖euclidean (0,z)‖^2 = _
    simp [norm_euclidean_sq]
  exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _)) (le_of_sq_le_sq h.ge (norm_nonneg _))
lemma split (z : Phase) : injX (outX z)+injY (outY z) = z := by
  change euclidean ((euclidean.symm z).1,0) + euclidean (0,(euclidean.symm z).2) = _
  rw [← map_add,Prod.mk_add_mk,zero_add,add_zero,Prod.mk.eta,euclidean.apply_symm_apply]
lemma phase_le (z : Phase) : ‖z‖ ≤ ‖outX z‖ + ‖outY z‖ :=
  (congrArg norm (split z).symm).le.trans ((norm_add_le _ _).trans_eq (by simp))

def withCentre (S : System a b R3) : System a b Phase where
  span := S.span
  L t := injX.comp ((S.L t).comp outX)
  cont := continuousOn_const.clm_comp (S.cont.clm_comp continuousOn_const)

lemma centre_le (S : System a b R3) (t : ℝ) : ‖S.withCentre.L t‖ ≤ ‖S.L t‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  change ‖injX (S.L t (outX z))‖ ≤ _
  rw [injX_norm]
  exact ((S.L t).le_opNorm _).trans (mul_le_mul_of_nonneg_left (outX_norm z) (norm_nonneg _))

end Linear.System

namespace Transfer
variable {T b τ H B : ℝ} {y : ℝ → R3}

structure Augmented (P : Profile T b B (exponent H+1)) (S : Linear.System 0 T R3) : Prop where
  relative : Controls P S
  joint : Controls P S.withCentre

theorem Envelope.augmented (e : Envelope T b τ y) (S : Linear.System 0 T R3)
    (hH : 0 ≤ H) (hS : ∀ t ∈ Icc 0 T, ‖S.L t‖ ≤ H+4/‖y t‖^3) :
    Augmented (e.profile H) S :=
  ⟨e.controls S hH hS,e.controls S.withCentre hH (fun t ht => (S.centre_le t).trans (hS t ht))⟩

theorem Envelope.perturb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] (e : Envelope T b τ y)
    (S : Linear.System 0 T E) (hH : 0 ≤ H) (hS : ∀ t ∈ Icc 0 T, ‖S.L t‖ ≤ H+4/‖y t‖^3)
    (hB : 0 ≤ B) (L : ℝ → Endo E) (hc : ContinuousOn L (Icc 0 T))
    (hL : ∀ t ∈ Icc 0 T, ‖L t‖ ≤ B) :
    Controls (e.profile (H+B)) (S.perturb L hc) := by
  apply e.controls _ (add_nonneg hH hB)
  intro t ht
  apply (norm_add_le (S.L t) (L t)).trans
  linarith [hS t ht,hL t ht]

end Transfer
end
end NewtonI
