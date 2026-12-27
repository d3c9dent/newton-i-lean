import NewtonI.Predict.Flight
import NewtonI.Predict.Potential
import NewtonI.Transfer.Convex

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical RealInnerProductSpace
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Predict
open Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 85000
variable {m ρ R S T a b c d s t u v w k r q p N X Y Z D W M : ℝ} {x y : R3}

namespace Flight
variable (L : Flight m R T)

def E (t : ℝ) := ‖L.v t‖^2/2 - 2*m*potential R (L.x t)
def J (t : ℝ) := ⟪L.x t,L.v t⟫
def dJ (t : ℝ) := 2*m * ⟪L.x t,core R (L.x t)⟫ + ‖L.v t‖^2

lemma energy_real (h : R ≤ ‖L.x t‖) : L.E t = Pair.energy m (L.x t) (L.v t) := by
  rw [E,soft_out L.radius h];rfl

lemma dE (ht : t ∈ Icc 0 T) : HasDerivWithinAt L.E 0 (Icc 0 T) t := by
  refine (((L.dv _ ht).norm_sq.div_const 2).sub
    ((potential_deriv L.radius (L.dx _ ht)).const_mul (2*m))).congr_deriv ?_
  rw [real_inner_smul_right]
  ring

lemma conserve (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T) : L.E t = L.E a := by
  have h := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=L.E) (f':=fun _ => 0) (fun _ hx => L.dE hx)
    (C:=0) (fun _ _ => le_of_eq (norm_zero)) ha ht
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

lemma dX (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => ‖L.x r‖^2) (2*L.J t) (Icc 0 T) t :=
  (L.dx _ ht).norm_sq

lemma virial (ht : t ∈ Icc 0 T) : HasDerivWithinAt L.J (L.dJ t) (Icc 0 T) t := by
  refine ((L.dx _ ht).inner ℝ (L.dv _ ht)).congr_deriv ?_
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,dJ]

lemma lower (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    2*L.E a ≤ L.dJ t ∧ 2*L.E a ≤ ‖L.v t‖^2 := by
  rw [←L.conserve ha ht,dJ,E]
  constructor
  · linarith only [mul_nonneg L.mass.le (potential_virial L.radius (L.x t))]
  linarith only [mul_nonneg L.mass.le (potential_nn L.radius (L.x t))]

lemma velocity (ha : a ∈ Icc 0 T) (e : q^2 ≤ L.E a) (ht : t ∈ Icc 0 T) :
    q ≤ ‖L.v t‖ :=
  le_of_sq_le_sq (by linarith only [e,(L.lower ha ht).2,sq_nonneg q]) (norm_nonneg _)

theorem escape (ha : a ∈ Icc 0 T) (e : q^2 ≤ L.E a) :
    ∃ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T, q * |t-u| ≤ ‖L.x t‖ := by
  have h : ContinuousOn L.J (Icc 0 T) := L.cx.inner L.cv
  obtain ⟨u,hu,hu'⟩ := Transfer.zero_or_end (ha.1.trans ha.2) h
  refine ⟨u,hu,fun t ht => le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  have b := Transfer.tangent (g:=L.J) (h:=L.dJ)
    (fun _ h => L.dX h) (fun _ h => L.virial h) (fun _ h => (L.lower ha h).1) hu ht
  rw [mul_pow,sq_abs]
  linarith only [b,hu' t ht,sq_nonneg ‖L.x u‖,
    mul_le_mul_of_nonneg_right (show q^2 ≤ 2*L.E a by linarith [sq_nonneg q]) (sq_nonneg (t-u))]

end Flight

end
end NewtonI.Predict
