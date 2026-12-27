import NewtonI.Single.Depth
import NewtonI.Slow.Paper

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 Interval
open CoulombR3.Section1
namespace NewtonI.Slow
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 1600
set_option synthInstance.maxHeartbeats 90000

variable {N m q M a b c K B d : ℝ}
variable {J z u t E : ℝ} {X V F : ℝ → ℝ}
open Particles Physical Physical.Trial Physical.Prefix
variable {A : Cover.Family} {R S : Trial A} {bg : Background} {e : Edge A.n}
  {s v Z Y : ℝ} {i j : Fin A.n}
open Binary Linear

structure Feedback (R S : Trial A) (e : Edge A.n) (s t L Y Z : ℝ) : Prop where
  first : s ∈ R.commonSet S
  last : t ∈ R.commonSet S
  position : x R S e s = 0
  velocity : w R S e s = 0
  radius : ∀ u ∈ uIcc s t, ‖R.P.y e.l e.r u‖ ≤ L
  positions : ∀ u ∈ uIcc s t, ‖R.P.X e.r u - S.P.X e.r u‖ ≤ Y
  error : ∀ u ∈ uIcc s t, ‖err R S e s u‖ ≤ Z

namespace Feedback
variable {L : ℝ} (D : Feedback R S e s t L Y Z)
include D

lemma domain : uIcc s t ⊆ R.commonSet S := uIcc_subset_Icc D.first D.last
lemma cost : 0 ≤ A.R*L*Y :=
  mul_nonneg (mul_nonneg A.field.pos ((norm_nonneg _).trans (D.radius _ left_mem_uIcc)))
    ((norm_nonneg _).trans (D.positions _ left_mem_uIcc))
lemma nn : 0 ≤ Z := (norm_nonneg _).trans (D.error _ left_mem_uIcc)

lemma drift (hu : u ∈ uIcc s t) :
    ‖field R S e u-shift R S e u‖ ≤ A.R*L*Y :=
  (curved (D.domain hu)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (D.radius _ hu) A.field.pos)
    (D.positions _ hu) (norm_nonneg _) (mul_nonneg A.field.pos ((norm_nonneg _).trans (D.radius _ hu))))

lemma bound (hu : u ∈ uIcc s t) :
    ‖w R S e u - ∫ r in s..u, source R S e r‖ ≤ (Z + A.R*L*Y) := by
  have sub := uIcc_subset_uIcc_left hu
  have a := sub.trans D.domain
  have c := (csec R S e).mono a
  have l := (cfield R S e).mono a
  have k := (cshift R S e).mono a
  have hx := Linear.segment_ftc
    (x:=fun r => w R S e r - err R S e s r)
    (g:=fun r => sec R S e r + field R S e r)
    (fun r hr => (dw R S e s (a hr)).mono a) (c.add l)
  rw [show err R S e s s = 0 by simp [err],sub_zero] at hx
  have hd : ‖∫ r in s..u, field R S e r - shift R S e r‖ ≤ (A.R*L*Y) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=(A.R*L*Y))
      (fun r hr => D.drift (sub (uIoc_subset_uIcc hr)))).trans ?_
    exact mul_le_of_le_one_right D.cost (dist_unit
      (unit R (R.common_left S (D.domain hu))) (unit R (R.common_left S D.first)))
  have h : w R S e u - (∫ r in s..u, source R S e r) = w R S e s + err R S e s u +
      ∫ r in s..u, field R S e r - shift R S e r := by
    rw [intervalIntegral.integral_add c.intervalIntegrable l.intervalIntegrable] at hx
    unfold source
    rw [intervalIntegral.integral_add c.intervalIntegrable k.intervalIntegrable,
      intervalIntegral.integral_sub l.intervalIntegrable k.intervalIntegrable]
    rw [show w R S e u = ((∫ r in s..u, sec R S e r)+(∫ r in s..u, field R S e r))+
      w R S e s+err R S e s u by rw [hx]; abel]
    abel
  rw [h,D.velocity,zero_add]
  apply (norm_add_le _ _).trans
  exact add_le_add (D.error _ hu) hd

lemma input : Input s t (x R S e) (w R S e) (source R S e) ((Z + A.R*L*Y)) := by
  refine ⟨add_nonneg D.nn D.cost,(cx R S e).mono D.domain,(cw R S e).mono D.domain,
    ((csec R S e).add (cshift R S e)).mono D.domain,?_,?_,fun _ => D.bound⟩
  · rw [D.position,norm_zero]
    exact add_nonneg D.nn D.cost
  intro u hu
  have a := (uIcc_subset_uIcc_left hu).trans D.domain
  exact (Linear.segment_ftc (fun _ hr => (dx R S e (a hr)).hasDerivWithinAt)
    ((cw R S e).mono a)).symm

theorem deep (hc : charge bg A)
    (p : R.Stopped) (p' : S.Stopped) (h : R.deep e) (h' : S.deep e)
    (pin : s ∈ R.traverse p h) (pin' : s ∈ S.traverse p' h') :
    ‖x R S e t‖ ≤ A.b^basePower bg*(Z + A.R*L*Y) := by
  have hm : profilePower A = bg.p := by rw [profilePower,hc.2.2.2.2.1,hc.2.2.2.2.2.1]; rfl
  exact (depth_response hm hc.1 hc.2.1 p p' h h' pin pin' D.first D.last D.input D.position
    (fun _ hu => source_bound R S e (D.domain hu))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ A.b1 (by unfold basePower; omega))
        (add_nonneg D.nn D.cost))

end Feedback

end
end NewtonI.Slow
