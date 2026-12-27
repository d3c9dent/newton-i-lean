import NewtonI.Probe.Pairing

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Probe
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3600

namespace Trace
variable {R : ℝ} {P Q : Trace R} {J G : Set ℝ} {t u : ℝ}

/-- Pointwise comparison, also allowing the clipped time on the grid. -/
structure Compared (P Q : Trace R) (t u : ℝ) : Prop where
  small : R ≤ 1
  dx : ‖(P.X t-P.Y t)-(Q.X u-Q.Y u)‖ ≤ R/5
  dv : ‖(P.V t-P.U t)-(Q.V u-Q.U u)‖ ≤ Real.sqrt R/4

namespace Compared
variable (h : Compared P Q t u)
include h
lemma distance : |P.r t-Q.r u| ≤ R/5 :=
  (abs_norm_sub_norm_le _ _).trans h.dx
lemma thresholds : 4/5*P.d t ≤ Q.d u ∧ Q.d u ≤ 5/4*P.d t := by
  have hv := probeD_same_scale_bounds P.pos h.small
    (by positivity : 0 ≤ Real.sqrt R/4) le_rfl
    (v1:=fun _ => P.V t-P.U t) (v2:=fun _ => Q.V u-Q.U u) (U:=fun _ => 0) 0 h.dv
  simpa only [probeD,probeB,sub_zero] using hv

lemma hit (hp : P.r t ≤ 10*P.d t) : Q.r u ≤ 20*Q.d u := by
  linarith only [hp,(abs_le.mp h.distance).1,h.thresholds.1,P.rad t,P.pos]

lemma widen (hp : P.d t ≤ P.r t) : Q.d u/2 ≤ Q.r u := by
  linarith only [hp,(abs_le.mp h.distance).2,h.thresholds.2,P.rad t,P.pos]

lemma inverse (hp : P.d t ≤ P.r t) (ν : ℕ) (hn : ν ≤ 3) :
    P.B ν t ≤ 8 * Q.B ν u := by
  have ht := P.pos.trans_le ((P.rad t).trans hp)
  have hu : Q.r u ≤ 2*P.r t := by
    linarith only [(abs_le.mp h.distance).1,P.rad t,hp,P.pos]
  have hq : 0 < Q.r u := (half_pos (Q.pos.trans_le (Q.rad _))).trans_le (h.widen hp)
  rw [B,B,← div_eq_mul_inv,le_div_iff₀ (pow_pos hq _),inv_mul_eq_div,
    div_le_iff₀ (pow_pos ht _)]
  apply (pow_le_pow_left₀ hq.le hu ν).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (show (2:ℝ)^ν ≤ 8 by exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn).trans (by norm_num))
    (by positivity)

lemma far (hq : 20*Q.d u < Q.r u) :
    P.d t ≤ P.r t ∧ Q.d u ≤ Q.r u ∧
    ‖P.K t-Q.K u‖ ≤ 32*R*Q.B 3 u := by
  have hd := Q.pos.trans_le (Q.rad u)
  have hq' : 0 < Q.r u/2 := by linarith
  have ht : Q.r u/2 ≤ P.r t := by linarith [(abs_le.mp h.distance).1,Q.rad u]
  refine ⟨by linarith [h.thresholds.1],by linarith,?_⟩
  have he := probe_norm_coulombK_sub_le_of_ge (y:=P.X t-P.Y t) (y':=Q.X u-Q.Y u)
    hq' ht (half_le_self (by linarith : 0 ≤ Q.r u))
  unfold K gravity
  rw [neg_sub_neg,norm_sub_rev]
  apply he.trans
  have hqr : 0 < Q.r u := by linarith
  apply (mul_le_mul_of_nonneg_left (h.dx.trans (show R/5 ≤ R by linarith [P.pos]))
    (by positivity : 0 ≤ 4 / (Q.r u/2)^3)).trans
  unfold B
  field_simp
  exact le_of_eq (by ring)
end Compared

end Trace

end
end NewtonI.Probe
