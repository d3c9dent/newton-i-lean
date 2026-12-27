import NewtonI.Dressed.Chart

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}
variable {C c B α ξ : ℝ}

open Binary Linear
variable (S : Trial A)

def signed (e : Edge A.n) (t : ℝ) : Endo R3 :=
  Secant.matrix R.N (R.P.y e.l e.r t) (S.P.y e.l e.r t)

lemma c_signed (e : Edge A.n) : ContinuousOn (R.signed S e) (R.commonSet S) :=
  Secant.continuous R.nn ((R.P.cy _ _).mono (R.common_left S))
    ((S.P.cy _ _).mono (R.common_right S))
    (fun _ ht => R.P.rr e.ne (R.common_left S ht)) (fun _ ht => S.P.rr e.ne (R.common_right S ht))

lemma signed_bound (e : Edge A.n) (ht : t ∈ R.commonSet S) :
    ‖R.signed S e t‖ ≤ R.kernel S e e t :=
  Secant.bound R.nn (R.P.rr e.ne (R.common_left S ht)) (S.P.rr e.ne (R.common_right S ht))

lemma signed_lip (s : R.Stopped) (v : S.Stopped) (h : R.SameCell S e)
    (ht : t ∈ R.commonSet S) :
    ‖R.signed S e t - -DK (R.baseline e t)‖ ≤ 1 := by
  have hS : A.S^3 = R.N⁻¹ := (congrArg (fun s : ℝ => s^3) A.scale).trans (scale_cube A.n)
  have ha := Secant.attractive A.D.hs hS (R.close_chart R s h.left h.left rfl (R.common_left S ht))
    (S.close_chart R v h.right h.left h.key.symm (R.common_right S ht))
    (R.close_ref h.left (R.P.full (R.common_left S ht)))
  rw [R.unscale,S.unscale] at ha
  apply ha.trans
  rw [Tube.radius,← div_eq_mul_inv,div_le_iff₀ (pow_pos A.bp _),one_mul,← pow_mul]
  calc
    _ ≤ A.b^20*A.b^(20*4) := by
      apply mul_le_mul_of_nonneg_right _ (pow_pos A.bp _).le
      exact le_trans (by norm_num : (46:ℝ) ≤ 2^20)
        (pow_le_pow_left₀ (by norm_num) A.large 20)
    _ = _ := (pow_add A.b 20 (20*4)).symm

def mutualSystem (e : Edge A.n) : Linear.System 0 (R.commonTime S) R3 :=
  ⟨R.common_zero S,fun t => (2:ℝ) • R.signed S e t,(R.c_signed S e).const_smul (2:ℝ)⟩

lemma mutual_bound (s : R.Stopped) (v : S.Stopped) (h : R.SameCell S e)
    (ht : t ∈ R.commonSet S) :
    ‖(R.mutualSystem S e).L t - A.D.Lrel (R.seed e) t‖ ≤ A.H+2 := by
  have hj : ‖A.D.Jrel (R.seed e) t‖ ≤ A.H :=
    tideY_bound A.field.toGradient (R.P.full (R.common_left S ht)) _ _ _
  have he : (R.mutualSystem S e).L t - A.D.Lrel (R.seed e) t =
      (2:ℝ) • (R.signed S e t - -DK (R.baseline e t)) - A.D.Jrel (R.seed e) t := by
    change (2:ℝ) • R.signed S e t - ((-2:ℝ) • DK (R.baseline e t) + _) = _
    module
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
  linarith only [hj,R.signed_lip S s v h ht]

end
end NewtonI.Physical.Trial
