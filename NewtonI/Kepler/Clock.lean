import NewtonI.Kepler.Variation

/-! A signed clock correction. Shift the variation only by the pure
Kepler vector field. Its commutator with the tidal force is estimated
directly. Consequently the clock equations contain no time derivative
of the perturbing matrix. -/
open Set Function MeasureTheory
open scoped RealInnerProductSpace Topology
open CoulombR3.Section1
namespace NewtonI.Kepler.Variation
noncomputable section
set_option maxHeartbeats 1500000

variable {P : Arc} (V : Variation P) {t : ℝ}

def θ (t : ℝ) := V.lam t * P.r t
def X (t : ℝ) := V.d t + V.θ t • P.v t
def R (t : ℝ) := V.γ t + V.lam t * P.α t
def W (t : ℝ) := V.w t + V.lam t • P.L t
def B (t : ℝ) := V.β t + V.lam t * P.m t
def Z (t : ℝ) := 2*P.q^2 * V.θ t + V.B t

def ηdot (t : ℝ) := P.r t*(⟪V.e t,P.F t⟫ + ⟪P.v t,V.G t⟫)
def Ddot (t : ℝ) := P.r t •
  ((2*⟪V.e t,P.F t⟫ + 2*⟪P.v t,V.G t⟫) • P.y t + (2*⟪P.v t,P.F t⟫) • V.d t -
   (⟪V.d t,P.F t⟫ + ⟪P.y t,V.G t⟫) • P.v t - ⟪P.y t,P.F t⟫ • V.e t -
   V.β t • P.F t - P.α t • V.G t)
def extraW (t : ℝ) := (2*V.η t) • P.y t + (P.r t*V.γ t) • P.F t + P.r t^2 • V.G t +
  V.θ t • (⟪P.y t,P.F t⟫ • P.v t + P.α t • P.F t)
def extraB (t : ℝ) := 2*V.η t*P.r t + P.r t*(⟪V.d t,P.F t⟫+⟪P.y t,V.G t⟫) +
  2*V.θ t*P.r t*⟪P.v t,P.F t⟫

/-- Exact work defect of the linearized Runge–Lenz vector. -/
theorem dD (ht : t ∈ P.I) : Sigma (P.r t) V.D (V.Ddot t) P.I t := by
  have hr := P.rpos ht
  have d1 := ((V.dη ht).times 2).smul (P.dy ht)
  have d2 := ((P.dh ht).times 2).smul (V.dd ht)
  have d3 := (V.dβ ht).smul (P.dv ht)
  have d4 := (P.dα ht).smul (V.de ht)
  have d5 := ((Sigma.const (2:ℝ)).div (P.dr ht) hr.ne').smul (V.dd ht)
  have d6 := (((V.dγ ht).times 2).div (P.dr ht).sq (pow_ne_zero _ hr.ne')).smul (P.dy ht)
  refine ((d1.add d2).sub (((d3.add d4).sub d5).add d6)).eq ?_
  unfold Ddot Arc.m
  ext i
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp
  ring

lemma dθ (ht : t ∈ P.I) : Sigma (P.r t) V.θ (V.R t) P.I t := by
  refine ((V.dlam ht).mul (P.dr ht)).eq ?_
  rw [div_mul_cancel₀ _ (P.rpos ht).ne',R]

lemma dX (ht : t ∈ P.I) : Sigma (P.r t) V.X (V.W t + (V.θ t*P.r t) • P.F t) P.I t := by
  refine ((V.dd ht).add ((V.dθ ht).smul (P.dv ht))).eq ?_
  have hr := P.rpos ht
  unfold W w R θ Arc.L
  ext i
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp
  ring

lemma dR (ht : t ∈ P.I) : Sigma (P.r t) V.R (V.B t + V.θ t*⟪P.y t,P.F t⟫) P.I t := by
  refine ((V.dγ ht).add ((V.dlam ht).mul (P.dα ht))).eq ?_
  unfold B θ
  ring

lemma dW (ht : t ∈ P.I) :
    Sigma (P.r t) V.W ((2*P.h t) • V.X t - V.D t + V.extraW t) P.I t := by
  refine ((V.dw ht).add ((V.dlam ht).smul (P.dL ht))).eq ?_
  unfold X D extraW θ
  module

lemma dB (ht : t ∈ P.I) :
    Sigma (P.r t) V.B (2*P.h t*V.R t + V.extraB t) P.I t := by
  refine ((V.dβ ht).add ((V.dlam ht).mul (P.dm ht))).eq ?_
  have hr := P.rpos ht
  unfold R extraB θ Arc.m
  field_simp
  ring

lemma dZ (ht : t ∈ P.I) :
    Sigma (P.r t) V.Z (2*(P.h t+P.q^2)*V.R t + V.extraB t) P.I t := by
  refine (((V.dθ ht).times (2*P.q^2)).add (V.dB ht)).eq ?_
  ring

end
end NewtonI.Kepler.Variation
