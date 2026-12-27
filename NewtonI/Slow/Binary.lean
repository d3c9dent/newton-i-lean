import NewtonI.Slow.Primitive
import NewtonI.Dressed.Weights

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

def binaryPower (A : Cover.Family) := responsePower A.T A.H (2*A.H+2)

lemma binary (D : Data R S e s t v Y Z) (h : R.SameCell S e) :
    phase R S e t ≤ 4*A.b^binaryPower A*bill R S e s v Y Z := by
  have ht := R.P.full (R.common_left S D.last)
  have hs := R.P.full (R.common_left S D.first)
  have hr := A.field.nn
  have pos : 0 < 2*A.H+2 := by linarith
  have good := R.P.valid R.init h.left
  obtain ⟨P,_,_,stable⟩ := A.profile good pos.le
  let L := (A.model (R.seed e) good).system
  let g (u : ℝ) := (R.mutualSystem S e).L u (x R S e u) - L.L u (x R S e u) + field R S e u
  have ig : ContinuousOn g (uIcc s t) :=
    (((csec R S e).mono D.domain).sub ((L.cont.mono (uIcc_subset_Icc hs ht)).clm_apply
      ((cx R S e).mono D.domain))).add ((cfield R S e).mono D.domain)
  have d : Tube.Driven L s t (x R S e) (w R S e) (err R S e s) g
      (2*A.H+2) (diffCost R v Y) Z := by
    refine ⟨fun _ hu => (dx R S e (D.domain hu)).hasDerivWithinAt,?_,
      ((cr R S e).mono D.domain).sub continuousOn_const,ig,by simp [err],D.error,?_⟩
    · intro u hu
      apply ((dw R S e s (D.domain hu)).mono D.domain).congr_deriv
      unfold g sec
      abel
    intro u hu
    have l := D.domain hu
    have hj : ‖(R.mutualSystem S e).L u - L.L u‖ ≤ A.H+2 :=
      R.mutual_bound S D.p.stop D.q.stop h l
    have hj' : ‖(R.mutualSystem S e).L u (x R S e u) - L.L u (x R S e u)‖ ≤
        (A.H+2)*‖x R S e u‖ :=
      (((R.mutualSystem S e).L u - L.L u).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hj (norm_nonneg _))
    have hk := (norm_le_norm_sub_add (field R S e u) (shift R S e u)).trans
      (add_le_add (D.drift hu) (shift_le l))
    apply (norm_add_le _ _).trans
    linarith only [hj',hk]
  have hb : ‖(x R S e t,w R S e t)‖ ≤
      A.b^binaryPower A * (‖(x R S e s,w R S e s)‖ + Z + diffCost R v Y) + Z :=
    d.bound stable.relative A.large A.D.B.hT_le_one hs ht pos D.cost
  have j : ‖(x R S e s,w R S e s)‖ + Z + diffCost R v Y ≤ bill R S e s v Y Z := by
    unfold bill phase
    rw [Prod.norm_def]
    gcongr
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have k : Z ≤ bill R S e s v Y Z := by
    unfold bill phase
    linarith [norm_nonneg (x R S e s),norm_nonneg (w R S e s),D.cost]
  have n := one_le_pow₀ A.b1 (n:=binaryPower A)
  rw [Prod.norm_def] at hb
  unfold phase
  linarith only [k,(le_max_left _ _).trans hb,(le_max_right _ _).trans hb,
    mul_le_mul_of_nonneg_left j (zero_le_one.trans n),
    le_mul_of_one_le_left D.positive n]

end
end NewtonI.Slow
