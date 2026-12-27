import NewtonI.Predict.Radius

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

open Physical Physical.Trial Physical.Prefix Weights
open scoped Interval
open CoulombR3.Section3.TreeVolume (pre)
variable {A : Cover.Family} {P Q : Trial A} {e : Edge A.n} {bg : Background} {err : ℝ}
  {he : 0 < err} {z : RoughPin}

def diffX (P : Trial A) (e : Edge A.n) (t u : ℝ) :=
  P.P.y e.l e.r u - (run P e t).x u
def diffV (P : Trial A) (e : Edge A.n) (t u : ℝ) :=
  P.P.v e.l e.r u - (run P e t).v u
def diffF (P : Trial A) (e : Edge A.n) (t u : ℝ) :=
  (2:ℝ) • (P.P.force e.l e.r u - (run P e t).kick u)

def residual (P : Trial A) (e : Edge A.n) (t u : ℝ) :=
  P.P.u e.l e.r u - (run P e t).v u

lemma cx : ContinuousOn (diffX P e t) P.P.J :=
  (P.P.cy _ _).sub ((run P e t).cx.mono (fun _ h => P.P.full h))
lemma cv : ContinuousOn (diffV P e t) P.P.J :=
  (P.P.cv _ _).sub ((run P e t).cv.mono (fun _ h => P.P.full h))
lemma cf : ContinuousOn (diffF P e t) P.P.J :=
  (continuousOn_const (c:=(2:ℝ))).smul ((P.P.cforce _ _).sub ((run P e t).ck.mono (fun _ h => P.P.full h)))

lemma dx (hu : u ∈ P.P.J) :
    HasDerivWithinAt (diffX P e t) (diffV P e t u) P.P.J u :=
  ((P.P.regular.relative hu e.ne).1.hasDerivWithinAt).sub
    (((run P e t).dx _ (P.P.full hu)).mono (fun _ h => P.P.full h))
lemma dv (hu : u ∈ P.P.J) :
    HasDerivWithinAt (residual P e t) (diffF P e t u + P.P.F e.l e.r u) P.P.J u := by
  refine ((Slow.du P e hu).sub (((run P e t).dv _ (P.P.full hu)).mono (fun _ h => P.P.full h))).congr_deriv ?_
  rw [diffF,Flight.kick,smul_sub,smul_smul]; abel

lemma diffV_eq (u : ℝ) :
    diffV P e t u = residual P e t u + P.P.g e.l e.r u := by
  rw [diffV,←P.P.ug,residual];abel

lemma position (ha : a ∈ P.P.J) (hb : b ∈ P.P.J) :
    diffX P e t b - diffX P e t a = ∫ u in a..b, diffV P e t u :=
  (Linear.segment_ftc (fun _ h => (dx (uIcc_subset_Icc ha hb h)).mono (uIcc_subset_Icc ha hb))
    (cv.mono (uIcc_subset_Icc ha hb))).symm

lemma primitive (ha : a ∈ P.P.J) (hb : b ∈ P.P.J) :
    diffV P e t b - (∫ u in a..b, diffF P e t u) =
      diffV P e t a + (P.P.g e.l e.r b-P.P.g e.l e.r a) + ∫ u in a..b, P.P.F e.l e.r u := by
  have sub := uIcc_subset_Icc ha hb
  have C := (cf (e:=e) (t:=t)).mono sub
  have G := (P.P.orbit e.ne).cF.mono sub
  have q := Linear.segment_ftc (x:=residual P e t)
    (g:=fun r => diffF P e t r + P.P.F e.l e.r r)
    (fun _ h => (dv (sub h)).mono sub) (C.add G)
  rw [intervalIntegral.integral_add C.intervalIntegrable G.intervalIntegrable] at q
  rw [diffV_eq,diffV_eq,show residual P e t b =
    (∫ u in a..b, diffF P e t u) + (∫ u in a..b, P.P.F e.l e.r u) + residual P e t a by rw [q];abel]
  abel

lemma exact_force (P : Trial A) (e : Edge A.n) (u : ℝ) :
    P.P.force e.l e.r u = P.N⁻¹ • gravity (P.P.y e.l e.r u) := by
  rw [Prefix.force,pairForce,gravity,neg_smul,smul_neg]; rfl

lemma kick_eq (hu : u ∈ P.P.J) : guess P e t u = (run P e t).kick u :=
  Set.indicator_of_mem (show u ∈ Icc 0 (model P).T from P.P.full hu) _

lemma field_change (hm : 0 < m) (hx : 0 < ‖x‖) (hs : R ≤ ‖x‖/4)
    (h : ‖x-y‖ ≤ ‖x‖/2) :
    ‖(2:ℝ) • (m • gravity x - m • core R y)‖ ≤
      (16*(m*(‖x‖^3)⁻¹)+16*(m*(‖x‖^3)⁻¹))*‖x-y‖ := by
  have hy : ‖x‖/2 ≤ ‖y‖ := by linarith only [h,norm_sub_norm_le x y]
  have z := change_x (show 0 < ‖x‖/2 by positivity) le_rfl x y
  rw [exterior (by linarith : ‖x‖/2 ≤ ‖x‖),exterior hy] at z
  rw [exterior (by linarith only [hx,hy,hs] : R ≤ ‖y‖),←smul_sub,
    norm_smul,norm_smul,Real.norm_of_nonneg hm.le,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z hm.le)
    (by norm_num : (0:ℝ)≤2)).trans_eq (by field_simp;ring)

end
end NewtonI.Predict

