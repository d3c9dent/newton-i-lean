import NewtonI.Moment.Integral

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Moment
noncomputable section
set_option maxHeartbeats 950000

open scoped Interval
variable {a b c t u E m : ℝ}

/-- Two-force statement with measurable driving force. No continuity of g
is used and the velocity law may therefore have jumps. -/
structure Trajectory (L H : Load a b) (E z : ℝ) (x v g F : ℝ → R3) : Prop where
  start : z ∈ Icc a b
  origin : x z = 0
  seed : ∀ t ∈ Icc a b, ‖v z‖+‖g t-g z‖ ≤ E
  ac : AbsolutelyContinuousOnInterval x a b
  dx : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (v t) t
  meas : AEStronglyMeasurable F (volume.restrict (Icc a b))
  eqn : ∀ t ∈ Icc a b, v t = v z + (g t-g z) + ∫ u in z..t, F u
  bound : ∀ t ∈ Icc a b, ‖F t‖ ≤ (L.f t+H.f t)*‖x t‖

namespace Trajectory
variable {L H : Load a b} {x v g F : ℝ → R3} {z : ℝ}
variable (d : Trajectory L H E z x v g F)
include d
lemma seed_nn : 0 ≤ E := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (d.seed _ d.start)
lemma intF : IntervalIntegrable (fun t => ‖F t‖) volume a b :=
  (force_int L.order d.ac d.meas (L.integrable.add H.integrable) d.bound).norm
lemma intV : IntervalIntegrable (fun t => ‖v t‖) volume a b :=
  (ac_increment L.order d.ac d.dx ⟨le_rfl,L.order⟩ ⟨L.order,le_rfl⟩).1.norm
lemma norm_cont : ContinuousOn (fun t => ‖x t‖) (Icc a b) := by
  rw [← uIcc_of_le L.order]; exact d.ac.continuousOn.norm
lemma speed (ht : t ∈ Icc a b) : ‖v t‖ ≤ E + ‖∫ u in z..t, F u‖ := by
  rw [d.eqn t ht]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (d.seed t ht)) le_rfl)
lemma displacement (ht : t ∈ Icc a b) : ‖x t‖ = ‖∫ u in z..t, v u‖ := by
  rw [← (ac_increment L.order d.ac d.dx d.start ht).2,d.origin,sub_zero]

omit d in
theorem forward (h : Trajectory L H E a x v g F) (ht : t ∈ Icc a b) :
    ‖v t‖ + (∫ u in a..b, ‖F u‖) ≤
      3*((1+L.M a)*(1+H.M a))*E*Real.exp (2*(2+L.M L.c+H.M H.c)) := by
  have h₁ : Motion L H E (fun t => ‖x t‖) (fun t => ‖v t‖) (fun t => ‖F t‖) := by
    refine ⟨h.seed_nn,h.intF,h.intV,h.norm_cont,fun _ _ => norm_nonneg _,
      fun _ _ => norm_nonneg _,h.bound,?_,?_⟩
    · exact fun _ hu => (h.displacement hu).le.trans
        (intervalIntegral.norm_integral_le_integral_norm hu.1)
    · exact fun _ hu => (h.speed hu).trans
        (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hu.1))
  exact h₁.estimate ht
end Trajectory

end
end NewtonI.Moment
