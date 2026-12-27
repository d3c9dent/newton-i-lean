import NewtonI.Slow.Motion

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Slow
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q M a b c K B d : ℝ}

open Particles Physical Physical.Trial Physical.Prefix
open scoped Interval
variable {A : Cover.Family} {R S : Trial A} {bg : Background} {e : Edge A.n}
  {s t u v Z Y : ℝ} {i j : Fin A.n}
open Binary Linear

def diffCost (R : Trial A) (v Y : ℝ) :=
  A.R * (A.b^widthPower (profilePower A)*scale R.N v) * Y
def phase (R S : Trial A) (e : Edge A.n) (t : ℝ) := ‖x R S e t‖ + ‖w R S e t‖
def bill (R S : Trial A) (e : Edge A.n) (s v Y Z : ℝ) :=
  phase R S e s + Z + diffCost R v Y

structure Data (R S : Trial A) (e : Edge A.n) (s t v Y Z : ℝ) : Prop where
  p : Small R e v
  q : Small S e v
  first : s ∈ R.commonSet S
  last : t ∈ R.commonSet S
  positions : ∀ u ∈ uIcc s t, ‖R.P.X e.r u - S.P.X e.r u‖ ≤ Y
  error : ∀ u ∈ uIcc s t, ‖err R S e s u‖ ≤ Z

namespace Data
variable (D : Data R S e s t v Y Z)
include D

lemma domain : uIcc s t ⊆ R.commonSet S := uIcc_subset_Icc D.first D.last
lemma cost : 0 ≤ diffCost R v Y := by
  have hy := (norm_nonneg _).trans (D.positions _ left_mem_uIcc)
  have hR := A.field.pos
  have hb := A.bp
  have := R.nn
  unfold diffCost scale
  positivity

lemma nn : 0 ≤ Z := (norm_nonneg _).trans (D.error _ left_mem_uIcc)
lemma positive : 0 ≤ bill R S e s v Y Z :=
  add_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) D.nn) D.cost

lemma drift (hu : u ∈ uIcc s t) :
    ‖field R S e u-shift R S e u‖ ≤ diffCost R v Y :=
  (curved (D.domain hu)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (gap_le D.p (R.common_left S (D.domain hu))) A.field.pos)
    (D.positions _ hu) (norm_nonneg _) (by
      have := R.nn
      have hb := A.bp
      have hR := A.field.pos
      unfold scale
      positivity))

lemma bound (hu : u ∈ uIcc s t) :
    ‖w R S e u - ∫ r in s..u, source R S e r‖ ≤ bill R S e s v Y Z := by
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
  have hd : ‖∫ r in s..u, field R S e r - shift R S e r‖ ≤ diffCost R v Y := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=diffCost R v Y)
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
  rw [h]
  apply (norm_add_le _ _).trans
  exact add_le_add ((norm_add_le _ _).trans
    (add_le_add (le_add_of_nonneg_left (norm_nonneg _)) (D.error _ hu))) hd

lemma input : Input s t (x R S e) (w R S e) (source R S e) (bill R S e s v Y Z) := by
  refine ⟨D.positive,(cx R S e).mono D.domain,(cw R S e).mono D.domain,
    ((csec R S e).add (cshift R S e)).mono D.domain,?_,?_,fun _ => D.bound⟩
  · unfold bill phase
    linarith [D.nn,D.cost,norm_nonneg (w R S e s)]
  intro u hu
  have a := (uIcc_subset_uIcc_left hu).trans D.domain
  exact (Linear.segment_ftc (fun _ hr => (dx R S e (a hr)).hasDerivWithinAt)
    ((cw R S e).mono a)).symm
end Data

end
end NewtonI.Slow
