import NewtonI.Slow.Fields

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
variable (R S e)

lemma cx : ContinuousOn (x R S e) (R.commonSet S) :=
  ((R.P.cy _ _).mono (R.common_left S)).sub ((S.P.cy _ _).mono (R.common_right S))
lemma cw : ContinuousOn (w R S e) (R.commonSet S) :=
  ((R.P.cv _ _).mono (R.common_left S)).sub ((S.P.cv _ _).mono (R.common_right S))
lemma cr : ContinuousOn (residual R S e) (R.commonSet S) :=
  (((R.P.cprim _ _).sub (R.P.cprim _ _)).mono (R.common_left S)).sub
    (((S.P.cprim _ _).sub (S.P.cprim _ _)).mono (R.common_right S))
lemma cfield : ContinuousOn (field R S e) (R.commonSet S) :=
  (((R.P.cE _).sub (R.P.cE _)).mono (R.common_left S)).sub
    (((S.P.cE _).sub (S.P.cE _)).mono (R.common_right S))
lemma cshift : ContinuousOn (shift R S e) (R.commonSet S) := by
  have hc := ((S.P.cX e.r).mono (R.common_right S)).add ((R.P.cy e.l e.r).mono (R.common_left S))
  exact (A.D.B.hE_cont.comp (continuousOn_id.prodMk hc)
    (fun _ h => ⟨R.P.full (R.common_left S h),trivial⟩)).sub ((S.P.cE _).mono (R.common_right S))
lemma csec : ContinuousOn (sec R S e) (R.commonSet S) :=
  (R.mutualSystem S e).cont.clm_apply (cx R S e)
lemma dx (ht : t ∈ R.commonSet S) : HasDerivAt (x R S e) (w R S e t) t := by
  have hr := R.common_left S ht
  have hq := R.common_right S ht
  exact ((R.P.regular.dx hr e.l).sub (R.P.regular.dx hr e.r)).sub
    ((S.P.regular.dx hq e.l).sub (S.P.regular.dx hq e.r))

lemma secant (ht : t ∈ R.commonSet S) :
    sec R S e t = (2:ℝ) • (R.P.force e.l e.r t - S.P.force e.l e.r t) := by
  have h := Secant.difference R.nn (R.P.rr e.ne (R.common_left S ht)) (S.P.rr e.ne (R.common_right S ht))
  change (2:ℝ) • (Secant.matrix R.N (R.P.y e.l e.r t) (S.P.y e.l e.r t)
    (R.P.y e.l e.r t - S.P.y e.l e.r t)) = _
  rw [← h,smul_sub]
  simp only [Prefix.force,pairForce,neg_smul,gravity,smul_neg]
  rfl

lemma du (ht : t ∈ R.P.J) :
    HasDerivWithinAt (R.P.u e.l e.r)
      ((2:ℝ) • R.P.force e.l e.r t + R.P.F e.l e.r t) R.P.J t := by
  apply ((R.P.dU e.l e.r ht).sub (R.P.dU e.r e.l ht)).congr_deriv
  rw [show R.P.force e.r e.l t = -R.P.force e.l e.r t from pairForce_antisymmetric ..,
    two_smul,Prefix.F]
  abel

lemma dw (s : ℝ) (ht : t ∈ R.commonSet S) :
    HasDerivWithinAt (fun u => w R S e u-err R S e s u)
      (sec R S e t+field R S e t) (R.commonSet S) t := by
  have he : (fun u => w R S e u-err R S e s u) =
      fun u => (R.P.u e.l e.r u-S.P.u e.l e.r u)+residual R S e s := by
    ext1 u
    rw [w,← R.P.ug,← S.P.ug,err,residual]
    abel
  rw [he,secant R S e ht,smul_sub,field,← add_sub_add_comm]
  exact (((du R e (R.common_left S ht)).mono (R.common_left S)).sub
    ((du S e (R.common_right S ht)).mono (R.common_right S))).add_const _

lemma source_bound (ht : t ∈ R.commonSet S) :
    ‖source R S e t‖ ≤ (2*R.kernel S e e t+A.H)*‖x R S e t‖ := by
  have h : ‖(R.mutualSystem S e).L t‖ ≤ 2*R.kernel S e e t := by
    change ‖(2:ℝ) • R.signed S e t‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_left (R.signed_bound S e ht) (by norm_num)
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((((R.mutualSystem S e).L t).le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
    (shift_le ht))

end
end NewtonI.Slow

