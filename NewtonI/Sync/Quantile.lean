import NewtonI.Fan.Close
import CoulombR3.Section2.SyncLags

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights.Extra
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2
open scoped Classical
variable {P : Pulse} (E : Extra P) {τ C p r : ℝ}

def quantile (p : ℝ) := Sync.quant E.ω.μ (-P.d) P.s P.s p

lemma law : Sync.Law E.ω.μ (-P.d) P.s := by
  have hi : 0 < E.ω.init := mul_pos E.pos (div_pos P.initial P.ZZ)
  have hf (t : ℝ) (h : t ∈ P.J) : 0 < E.ω.f t := by
    have hd : 0 < P.D t := mul_pos P.mm (inv_pos.mpr (pow_pos (P.rad t h) _))
    exact (mul_pos E.pos (div_pos (hd.trans_le ((P.D_W h).trans (P.W_rate h))) P.ZZ)).trans_le
      (E.lower h)
  have he : ENNReal.ofReal 1 • E.ω.μ = E.ω.μ := by simp
  rw [← he]
  exact Sync.pulse_law P.origin P.dd hi zero_lt_one E.ω.cont hf (by rw [he]; exact E.ω.finite)

lemma quantile_mono : Monotone E.quantile := E.law.mono P.s

lemma quantile_mass (hp : p ∈ Icc (0:ℝ) 1) :
    E.ω.μ.real (Iic (E.quantile p)) = p*E.w := E.law.full hp

lemma quantile_bounds (p : ℝ) : E.quantile p ∈ Icc (-P.d) P.s := (E.law.spec P.s p).1

lemma quantile_width (h : Uniform E τ C) :
    P.width τ ≤ 80*C^10*(E.quantile (3/4)-E.quantile (1/4)) := by
  have hc := h.pos
  rw [show (80:ℝ)*C^10=2*(40*C^10) by ring]
  apply E.law.width (by positivity) h.hh
  apply Measure.le_iff.mpr
  intro S hS
  rw [smul_apply,smul_eq_mul,← mul_div_assoc]
  exact h.density_bound hS

lemma star_le : P.dStar.mass ≤ P.L*E.w := by
  have h := E.dStar_bound MeasurableSet.univ zero_le_one
    (fun t ht => P.scale_upper (max t 0) ⟨le_max_right ..,max_le ht.2.2 P.origin⟩)
  rw [mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
    (zero_le_one.trans P.LL.le) P.cost_one) E.w_pos.le)

end
end NewtonI.Weights.Extra
