import NewtonI.Moment.Trajectory

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Moment
noncomputable section
set_option maxHeartbeats 950000

open scoped Interval
variable {a b c t u E m : ℝ}

def reflect (a b t : ℝ) := a+b-t
lemma back (ht : t ∈ Icc a b) : reflect a b t ∈ Icc a b :=
  ⟨by unfold reflect; linarith [ht.2], by unfold reflect; linarith [ht.1]⟩
lemma reflect_twice (a b t : ℝ) : reflect a b (reflect a b t) = t := by unfold reflect; ring

lemma reflect_int {F : ℝ → ℝ} (hi : IntervalIntegrable F volume a b) :
    IntervalIntegrable (fun t => F (reflect a b t)) volume a b := by
  have h := (hi.comp_sub_left (a+b)).symm
  rw [show a+b-b = a by ring,show a+b-a = b by ring] at h
  exact h
lemma reflect_eq (F : ℝ → ℝ) (a b t : ℝ) :
    (∫ u in a..t, F (reflect a b u)) = (∫ u in reflect a b t..b, F u) := by
  unfold reflect
  rw [intervalIntegral.integral_comp_sub_left,show a+b-a = b by ring]

namespace Load
variable (L : Load a b)
def reverse : Load a b where
  c := reflect a b L.c
  f t := L.f (reflect a b t)
  order := L.order
  integrable := reflect_int L.integrable
  nn _ ht := L.nn _ (back ht)

lemma reverse_moment (z : ℝ) : L.reverse.M (reflect a b z) = L.M z := by
  have h := reflect_eq (fun t => |t-z| * L.f t) a b b
  rw [show reflect a b b = a by unfold reflect; ring] at h
  exact (intervalIntegral.integral_congr (fun t _ => by
    change |t-reflect a b z| * L.f (reflect a b t) = |reflect a b t-z| * L.f (reflect a b t)
    rw [show t-reflect a b z = -(reflect a b t-z) by unfold reflect; ring,abs_neg])).trans h
lemma reverse_initial : L.reverse.M a = L.M b := by
  simpa [show reflect a b b = a by unfold reflect; ring] using L.reverse_moment b
lemma reverse_c : L.reverse.M L.reverse.c = L.M L.c := L.reverse_moment _
end Load

namespace Trajectory
variable {L H : Load a b} {x v g F : ℝ → R3}
theorem backward (h : Trajectory L H E b x v g F) (ht : t ∈ Icc a b) :
    ‖v t‖ + (∫ u in a..b, ‖F u‖) ≤
      3*((1+L.M b)*(1+H.M b))*E*Real.exp (2*(2+L.M L.c+H.M H.c)) := by
  have d : Motion L.reverse H.reverse E (fun t => ‖x (reflect a b t)‖)
      (fun t => ‖v (reflect a b t)‖) (fun t => ‖F (reflect a b t)‖) := by
    refine ⟨h.seed_nn,reflect_int h.intF,reflect_int h.intV,
      h.norm_cont.comp (show ContinuousOn (reflect a b) (Icc a b) by unfold reflect; fun_prop)
        (fun _ => back),fun _ _ => norm_nonneg _,fun _ _ => norm_nonneg _,
      fun _ hu => h.bound _ (back hu),?_,?_⟩
    · intro u hu
      have ha := back hu
      rw [h.displacement ha,intervalIntegral.integral_symm,norm_neg,
        reflect_eq (fun z => ‖v z‖) a b u]
      exact intervalIntegral.norm_integral_le_integral_norm ha.2
    · intro u hu
      apply (h.speed (back hu)).trans
      rw [intervalIntegral.integral_symm,norm_neg,reflect_eq (fun z => ‖F z‖) a b u]
      exact add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm (back hu).2)
  have hh := d.estimate (back ht)
  rw [reflect_twice,reflect_eq (fun z => ‖F z‖) a b b,
    show reflect a b b = a by unfold reflect; ring,Load.loss,Load.P,Load.size,Load.size,
    L.reverse_initial,H.reverse_initial,L.reverse_c,H.reverse_c] at hh
  exact hh
end Trajectory

end
end NewtonI.Moment
