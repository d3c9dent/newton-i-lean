import NewtonI.Predict.Token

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
namespace Hard
variable (L : Hard P bg e t)
include L

lemma Q_one : P.G.Q e ≤ 1 := (P.G.path e).scale_upper _ (P.G.path e).zero
lemma radial (hu : u ∈ P.P.J) :
    ‖P.P.y e.l e.r u‖ ≤ slack bg A * (P.G.p e + P.G.Q e*|u-P.G.τ e|) :=
  ((P.uniform L.stop L.iso).radial _ hu).trans
    (mul_le_mul_of_nonneg_right L.C (add_nonneg (P.G.pp e).le
      (mul_nonneg (P.G.QQ e).le (abs_nonneg _))))

lemma initial : ‖(pre (token P e t)).2.1‖ ≤ 2*slack bg A^2*P.G.p e := by
  have hp := P.G.pp e
  have hq := P.G.QQ e
  have hw := L.toBudget.unit
  rw [start_pos]
  refine (L.radial L.anchor).trans ?_
  have z := mul_le_mul_of_nonneg_left L.centre hq.le
  rw [show P.G.Q e*(slack bg A*P.G.h e) = slack bg A*P.G.p e by
    unfold Local.Edges.h;field_simp] at z
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_left hp.le hw) z) L.toBudget.wp.le).trans_eq (by ring)

lemma initial_small : ‖(pre (token P e t)).2.1‖ ≤ qK P e t * (width P.N/2) := by
  have hq := P.G.QQ e
  have hw := L.toBudget.wp
  have x : P.G.p e = P.G.Q e * P.G.h e := by unfold Local.Edges.h;field_simp
  refine L.initial.trans ?_
  rw [x]
  have d := mul_le_mul_of_nonneg_left L.scale hq.le
  have h := mul_le_mul_of_nonneg_right L.compare.1 L.toBudget.width_pos.le
  linarith only [d,h,mul_nonneg (mul_nonneg (sq_nonneg (slack bg A)) hq.le) (P.G.hh e).le]

lemma initial_radius : P.G.p e ≤ width P.N/2 := by
  refine (L.min_radius L.anchor).trans ?_
  rw [←start_pos]
  exact L.initial_small.trans (mul_le_of_le_one_left (by have := L.toBudget.width_pos; positivity)
    ((model P).speed_one _))

lemma tiny (hu : u ∈ P.P.J) (hs : |u-max t 0| ≤ width P.N) :
    ‖P.P.y e.l e.r u‖ ≤ 2*slack bg A*width P.N := by
  have r := abs_sub_le u (max t 0) (P.G.τ e)
  have d := mul_le_of_le_one_left (abs_nonneg (u-P.G.τ e)) L.Q_one
  have h : P.G.p e + P.G.Q e * |u-P.G.τ e| ≤ 2*width P.N := by
    linarith only [d,r,L.small_centre,hs,L.initial_radius]
  exact (L.radial hu).trans ((mul_le_mul_of_nonneg_left h L.toBudget.wp.le).trans_eq (by ring))

lemma separation (hu : u ∈ P.P.J) :
    P.G.Q e * |u-max t 0| ≤ 2*slack bg A * ‖P.P.y e.l e.r u‖ := by
  have q := P.G.QQ e
  have hw := L.toBudget.wp
  have r : P.G.Q e * |u-P.G.τ e| ≤ slack bg A * ‖P.P.y e.l e.r u‖ :=
    ((P.uniform L.stop L.iso).linear _ hu).trans (mul_le_mul_of_nonneg_right L.C (norm_nonneg _))
  have z := mul_le_mul_of_nonneg_left L.centre q.le
  rw [show P.G.Q e*(slack bg A*P.G.h e) = slack bg A*P.G.p e by
    unfold Local.Edges.h;field_simp] at z
  rw [abs_sub_comm (max t 0)] at z
  linarith only [mul_le_mul_of_nonneg_left (abs_sub_le u (P.G.τ e) (max t 0)) q.le,
    r,z,mul_le_mul_of_nonneg_left (L.min_radius hu) hw.le]

lemma strict (hu : u ∈ P.P.J) :
    |u-max t 0| * width P.N < ‖P.P.y e.l e.r u‖ / 2 := by
  have hr := lt_of_lt_of_le (P.G.pp e) (L.min_radius hu)
  have hq := P.G.QQ e
  have hn := P.nn
  have hw := L.toBudget.wp
  have x : 8 * slack bg A * width P.N ≤ P.G.Q e := by
    rw [←div_le_one hq,div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left L.Qinv (by have := L.toBudget.width_pos; positivity :
      0 ≤ 8 * slack bg A * width P.N)).trans ?_
    rw [width,mul_assoc,←Real.rpow_add hn]
    have h : 8 * slack bg A ≤ slack bg A ^ 2 := by nlinarith only [L.big]
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans
      ((L.toBudget.absorb (by decide) (b:=0) (by norm_num)).trans_eq (Real.rpow_zero _))
  have z := (mul_le_mul_of_nonneg_right x (abs_nonneg _)).trans (L.separation hu)
  apply lt_of_mul_lt_mul_left _ hw.le
  linarith only [z,mul_pos hw hr]

end Hard

end
end NewtonI.Predict

