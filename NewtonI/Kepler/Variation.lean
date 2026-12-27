import NewtonI.Kepler.Arc

/-! Fixed physical-time variations of the Kepler orbit. G may be any
linearized position drive bounded by K times the displacement. -/
open Set Function MeasureTheory
open scoped RealInnerProductSpace Topology
open CoulombR3.Section1
namespace NewtonI.Kepler
open Pair
noncomputable section
set_option maxHeartbeats 1200000

structure Variation (P : Arc) where
  d : ℝ → R3
  e : ℝ → R3
  G : ℝ → R3
  s : ℝ
  start : s ∈ P.I
  drive : ∀ t ∈ P.I, ‖G t‖ ≤ P.K * ‖d t‖
  pos : ∀ t ∈ P.I, HasDerivWithinAt d (e t) P.I t
  vel : ∀ t ∈ P.I, HasDerivWithinAt e ((-2:ℝ) • (DK (P.y t) (d t)) + G t) P.I t

namespace Variation
variable {P : Arc} (V : Variation P) {t : ℝ}
def γ (t : ℝ) := ⟪P.y t,V.d t⟫ / P.r t
def β (t : ℝ) := ⟪V.d t,P.v t⟫ + ⟪P.y t,V.e t⟫
def η (t : ℝ) := ⟪P.v t,V.e t⟫ + 2*V.γ t/(P.r t)^2
def w (t : ℝ) := V.γ t • P.v t + P.r t • V.e t
def δL (t : ℝ) := V.β t • P.v t + P.α t • V.e t -
  (2/P.r t) • V.d t + (2*V.γ t/P.r t^2) • P.y t
def D (t : ℝ) := (2*V.η t) • P.y t + (2*P.h t) • V.d t - V.δL t
def lam (t : ℝ) := ∫ u in V.s..t, V.γ u / (P.r u)^2

lemma cd : ContinuousOn V.d P.I := fun _ h => (V.pos _ h).continuousWithinAt
lemma ce : ContinuousOn V.e P.I := fun _ h => (V.vel _ h).continuousWithinAt
lemma cγ : ContinuousOn V.γ P.I :=
  (P.cy.inner V.cd).div P.cr (fun _ h => (P.rpos h).ne')

lemma dlam (ht : t ∈ P.I) : Sigma (P.r t) V.lam (V.γ t / P.r t) P.I t := by
  have : Fact (t ∈ Icc 0 P.T) := ⟨ht⟩
  have hc : ContinuousOn (fun u => V.γ u / P.r u ^ 2) P.I :=
    V.cγ.div (P.cr.pow 2) (fun _ h => pow_ne_zero _ (P.rpos h).ne')
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (a:=V.s) (s:=Icc 0 P.T)
    (hc.mono (uIcc_subset_Icc V.start ht) |>.intervalIntegrable)
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
  refine hd.congr_deriv ?_
  rw [smul_eq_mul]; ring

lemma dd (ht : t ∈ P.I) : Sigma (P.r t) V.d (P.r t • V.e t) P.I t :=
  Sigma.of_deriv (P.rpos ht) (V.pos _ ht)
lemma de (ht : t ∈ P.I) : Sigma (P.r t) V.e
    ((-2/P.r t^2) • V.d t + (6*V.γ t/P.r t^3) • P.y t + P.r t • V.G t) P.I t := by
  refine (Sigma.of_deriv (P.rpos ht) (V.vel _ ht)).eq ?_
  rw [DK_apply (P.rpos ht)]
  have hr := P.rpos ht
  unfold γ
  ext i
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,show ‖P.y t‖ = P.r t from rfl]
  field_simp
  ring

lemma dγ (ht : t ∈ P.I) :
    Sigma (P.r t) V.γ (V.β t-V.γ t/P.r t*P.α t) P.I t := by
  refine (((P.dy ht).inner (V.dd ht)).div (P.dr ht) (P.rpos ht).ne').eq ?_
  have hr := P.rpos ht
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm (V.d t) (P.v t),β,γ]
  field_simp

lemma dβ (ht : t ∈ P.I) :
    Sigma (P.r t) V.β (2*V.η t*P.r t-2*V.γ t/P.r t +
      P.r t*(⟪V.d t,P.F t⟫+⟪P.y t,V.G t⟫)) P.I t := by
  refine (((V.dd ht).inner (P.dv ht)).add ((P.dy ht).inner (V.de ht))).eq ?_
  have hr := P.rpos ht
  simp only [η,γ,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,show ‖P.y t‖ = P.r t from rfl,real_inner_comm (P.v t) (V.e t),
    real_inner_comm (P.y t) (V.d t)]
  field_simp
  ring

lemma dη (ht : t ∈ P.I) :
    Sigma (P.r t) V.η (P.r t*(⟪V.e t,P.F t⟫ + ⟪P.v t,V.G t⟫)) P.I t := by
  have hr := P.rpos ht
  refine (((P.dv ht).inner (V.de ht)).add
    (((V.dγ ht).times 2).div (P.dr ht).sq (pow_ne_zero _ hr.ne'))).eq ?_
  simp only [β,Arc.α,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (V.e t) (P.F t),real_inner_comm (V.d t) (P.v t),
    real_inner_comm (P.y t) (P.v t)]
  field_simp
  ring

lemma dw (ht : t ∈ P.I) :
    Sigma (P.r t) V.w (V.δL t - (V.γ t/P.r t) • P.L t +
      (P.r t*V.γ t) • P.F t + P.r t^2 • V.G t) P.I t := by
  refine (((V.dγ ht).smul (P.dv ht)).add ((P.dr ht).smul (V.de ht))).eq ?_
  have hr := P.rpos ht
  unfold δL Arc.L
  ext i
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp
  ring

end Variation
end
end NewtonI.Kepler
