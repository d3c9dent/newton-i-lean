import NewtonI.Dress.Basis

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Dress
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical Interval
set_option maxRecDepth 3500
variable {a b t u v r M B p c d ξ : ℝ} {ι : Type} [Fintype ι]

open Linear Linear.System
set_option synthInstance.maxSize 8192

def conjugate (L : Endo Phase) := Q.comp (L.comp U)
lemma conjugate_eq (L : Endo Phase) (z : Phase) : conjugate L (Q z) = Q (L z) := by
  change Q (L (U (Q z))) = _
  rw [UQ]
lemma conjugate_le (L : Endo Phase) : ‖conjugate L‖ ≤ ‖L‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  obtain ⟨w,rfl⟩ : ∃ w, Q w = z := ⟨U z,QU z⟩
  rw [conjugate_eq,norm_Q,norm_Q,mul_left_comm ‖L‖]
  exact mul_le_mul_of_nonneg_left (L.le_opNorm _) (Real.sqrt_nonneg _)

def rotate (S : Linear.System 0 b Phase) : Linear.System 0 b Phase :=
  ⟨S.span,fun u => conjugate (S.L u),continuousOn_const.clm_comp
    (S.cont.clm_comp continuousOn_const)⟩

theorem intertwine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] (S J : Linear.System 0 b E)
    (L : Endo E) (hL : ∀ v, ∀ w, J.L v (L w) = L (S.L v w))
    (hu : u ∈ Icc 0 b) (ht : t ∈ Icc 0 b) (z : E × E) :
    (L (S.X u z t), L (S.V u z t)) = J.transfer t u (L z.1,L z.2) := by
  let x (v : ℝ) := L (S.X u z v)
  let y (v : ℝ) := L (S.V u z v)
  have sub := uIcc_subset_Icc hu ht
  have dx (v : ℝ) (h : v ∈ uIcc u t) : HasDerivWithinAt x (y v) (uIcc u t) v :=
    (L.hasFDerivAt.comp_hasDerivWithinAt v (S.DX u z (sub h))).mono sub
  have dy (v : ℝ) (h : v ∈ uIcc u t) :
      HasDerivWithinAt y (J.L v (x v)) (uIcc u t) v := by
    rw [show J.L v (x v) = _ from hL v (S.X u z v)]
    exact (L.hasFDerivAt.comp_hasDerivWithinAt v (S.DV u z (sub h))).mono sub
  have hh := J.unique hu ht dx dy
  simp only [x,y,S.pos_start hu,S.vel_start hu] at hh
  exact hh

lemma rotate_transfer (S : Linear.System 0 b Phase) (hu : u ∈ Icc 0 b) (ht : t ∈ Icc 0 b)
    (z : Phase × Phase) :
    bothQ (S.transfer t u z) = (rotate S).transfer t u (bothQ z) :=
  intertwine S (rotate S) Q (fun v => conjugate_eq (S.L v)) hu ht z

theorem unrotate {S : Linear.System 0 b Phase} (hn : 0 ≤ M) (h : Uniform (rotate S) M) :
    Uniform S M := by
  apply uniform hn
  intro u hu t ht
  apply ContinuousLinearMap.opNorm_le_bound _ hn
  intro z
  have hh := ((rotate S).transfer t u).le_of_opNorm_le (h u hu t ht).1 (bothQ z)
  rw [← rotate_transfer S hu ht,norm_bothQ,norm_bothQ,mul_left_comm M] at hh
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < Real.sqrt 2)).mp hh

end
end NewtonI.Dress
