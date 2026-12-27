import NewtonI.Predict.Core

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


def potential (R : ℝ) (x : R3) :=
  if ‖x‖ ≤ R then (3*R^2-‖x‖^2)/(2*R^3) else ‖x‖⁻¹

lemma soft_in (h : ‖x‖ ≤ R) : potential R x = (3*R^2-‖x‖^2)/(2*R^3) :=
  ite_eq_left h

lemma soft_out (hr : 0 < R) (h : R ≤ ‖x‖) : potential R x = ‖x‖⁻¹ := by
  unfold potential
  split
  next k => rw [le_antisymm k h];field_simp;ring
  rfl

lemma potential_nn (hr : 0 < R) (x : R3) : 0 ≤ potential R x := by
  rcases le_total R ‖x‖ with h|h
  · rw [soft_out hr h]; positivity
  rw [soft_in h]
  exact div_nonneg (by nlinarith [norm_nonneg x]) (by positivity)

lemma potential_virial (hr : 0 < R) (x : R3) : 0 ≤ 2*potential R x + ⟪x,core R x⟫ := by
  rcases le_total R ‖x‖ with h|h
  · rw [soft_out hr h,exterior h,gravity,inner_neg_right,Pair.K_inner (hr.trans_le h)]
    linarith [show 0 ≤ ‖x‖⁻¹ by positivity]
  rw [soft_in h,interior h,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  field_simp
  nlinarith [norm_nonneg x]

lemma potential_deriv {J : Set ℝ} {f : ℝ → R3} (hr : 0 < R)
    (h : HasDerivWithinAt f y J t) :
    HasDerivWithinAt (fun u => potential R (f u)) ⟪y,core R (f t)⟫ J t := by
  have inside (a : ‖f t‖ ≤ R) :
      HasDerivWithinAt (fun u => (3*R^2-‖f u‖^2)/(2*R^3)) ⟪y,core R (f t)⟫ J t := by
    refine ((h.norm_sq.const_sub (3*R^2)).div_const (2*R^3)).congr_deriv ?_
    rw [interior a,inner_neg_right,real_inner_smul_right,real_inner_comm y]
    field_simp
  have outside (a : R ≤ ‖f t‖) :
      HasDerivWithinAt (fun u => ‖f u‖⁻¹) ⟪y,core R (f t)⟫ J t := by
    rw [exterior a,gravity,inner_neg_right]
    exact Pair.reciprocal h (hr.trans_le a)
  rcases lt_trichotomy ‖f t‖ R with a|a|a
  · exact (inside a.le).congr_of_eventuallyEq
      ((h.continuousWithinAt.norm.eventually (gt_mem_nhds a)).mono fun _ e => soft_in (le_of_lt e))
      (soft_in a.le)
  · have l := (inside a.le).mono (show J ∩ {u | ‖f u‖ ≤ R} ⊆ J from inter_subset_left)
    have r := (outside a.ge).mono (show J ∩ {u | R ≤ ‖f u‖} ⊆ J from inter_subset_left)
    refine ((l.congr (f₁:=fun u => potential R (f u)) (fun u h => soft_in h.2) (soft_in a.le)).union
      (r.congr (fun u h => soft_out hr h.2) (soft_out hr a.ge))).mono ?_
    intro u hu
    exact (le_total ‖f u‖ R).imp (fun q => ⟨hu,q⟩) (fun q => ⟨hu,q⟩)
  exact (outside a.le).congr_of_eventuallyEq
    ((h.continuousWithinAt.norm.eventually (lt_mem_nhds a)).mono fun _ e => soft_out hr (le_of_lt e))
    (soft_out hr a.le)

end
end NewtonI.Predict
