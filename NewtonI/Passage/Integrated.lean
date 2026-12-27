import NewtonI.Passage.Moment

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

namespace Arc
variable (P : Arc) {t : ℝ}

/-- The two independent impulse estimates in (pheight). -/
theorem impulse_upper :
    P.I ≤ 28802*P.Q*min P.θ (Real.sqrt P.θ) := by
  change (∫ t in (0:ℝ)..P.s, P.i t) ≤ _
  rw [mul_min_of_nonneg _ _ (mul_nonneg (by norm_num) P.QQ.le)]
  exact le_min (by linarith [P.both P.ci (fun J => J.impulse_linear)])
    (by linarith [P.both P.ci (fun J => J.impulse_parab),mul_nonneg P.QQ.le (Real.sqrt_nonneg P.θ)])

/-- The endpoint convention includes a minimizer at time s. -/
theorem pmoment :
    (∫ t in (0:ℝ)..P.s, |t-P.τ| *P.D t) ≤
      3456002 * min P.θ (1 + max 0 (Real.log P.θ)) :=
  (P.both P.cmoment (fun J => J.moment_min)).trans_eq (by ring)

lemma D_upper : (∫ t in (0:ℝ)..P.s, P.D t) ≤ 1728002*P.Q*P.A :=
  (P.both P.cD (fun J => J.mass_D)).trans_eq (by ring)

lemma D_tail {d : ℝ} (hd : 0 < d) : (∫ t in P.tail d, P.D t) ≤
    1728000*P.m/(P.Q^3*d^2) := by
  have hQ := P.QQ
  have hm := P.mm
  have h := P.tails P.cD hd.le (show 0 ≤ (120^3*P.m/P.Q^3)/(2*d^2) by positivity)
    (fun J => J.tail_D hd)
  exact h.trans_eq (by ring)

lemma scaled {d : ℝ} (hd : 0 < d) :
    P.S*d^((-1:ℝ)/3) = ((P.n:ℝ)*d)^((-1:ℝ)/3) :=
  (Real.mul_rpow (Nat.cast_nonneg P.n) hd.le).symm

theorem impulsetail {d : ℝ} (hd : 0 < d) :
    (∫ t in P.tail d, P.i t) ≤
      28800 * min (((P.n:ℝ)*P.Q^2*d)⁻¹) (((P.n:ℝ)*d)^((-1:ℝ)/3)) := by
  have hm := P.mm
  have hq := P.QQ
  have hs := P.SS
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 28800)]
  apply le_min
  · have he := P.tails P.ci hd.le (show 0 ≤ (120^2*P.m/P.Q^2)/d by positivity)
      (fun J => J.tail_linear hd)
    exact he.trans_eq (by simp only [m,mul_inv_rev,div_eq_mul_inv]; ring)
  · rw [← P.scaled hd]
    have h := P.tails P.ci hd.le (show 0 ≤ 675*(P.S*d^((-1:ℝ)/3)) by positivity)
      (fun J => J.tail_parab hd)
    linarith [show 0 ≤ P.S*d^((-1:ℝ)/3) by positivity]

end Arc

end
end NewtonI.Passage
