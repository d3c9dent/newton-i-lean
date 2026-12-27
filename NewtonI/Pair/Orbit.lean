import NewtonI.Pair.Prefix

/-! A relative orbit on a regular prefix in physical or rescaled units.
The displacement primitive g is not included in the relative energy. -/
open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Pair
noncomputable section
set_option maxHeartbeats 800000

structure Orbit (s m H : ℝ) (y u g F : ℝ → R3) : Prop where
  time : 0 ≤ s
  mass : 0 < m
  strength : 0 ≤ H
  pos : ∀ t ∈ Icc 0 s, 0 < ‖y t‖
  dy : ∀ t ∈ Icc 0 s, HasDerivWithinAt y (u t + g t) (Icc 0 s) t
  du : ∀ t ∈ Icc 0 s, HasDerivWithinAt u (acceleration m (y t) (F t)) (Icc 0 s) t
  cg : ContinuousOn g (Icc 0 s)
  cF : ContinuousOn F (Icc 0 s)
  bound : ∀ t ∈ Icc 0 s, ‖F t‖ ≤ H * ‖y t‖

def en (m : ℝ) (y u : ℝ → R3) (t : ℝ) := energy m (y t) (u t)
def impulseDensity (m : ℝ) (y : ℝ → R3) (t : ℝ) := m * (‖y t‖^2)⁻¹
def power (m : ℝ) (y u g F : ℝ → R3) (t : ℝ) :=
  ⟪u t,F t⟫ + 2*m*⟪g t,coulombK (y t)⟫

namespace Orbit
variable {s m H t a T G : ℝ} {y u g F : ℝ → R3} (o : Orbit s m H y u g F)
include o

lemma zero : (0:ℝ) ∈ Icc 0 s := ⟨le_rfl,o.time⟩
lemma cy : ContinuousOn y (Icc 0 s) := fun _ h => (o.dy _ h).continuousWithinAt
lemma cu : ContinuousOn u (Icc 0 s) := fun _ h => (o.du _ h).continuousWithinAt
lemma de : ∀ t ∈ Icc 0 s, HasDerivWithinAt (en m y u) (power m y u g F t) (Icc 0 s) t :=
  fun t h => work (o.dy t h) (o.du t h) (o.pos t h)
lemma ce : ContinuousOn (en m y u) (Icc 0 s) := fun _ h => (o.de _ h).continuousWithinAt
lemma cp : ContinuousOn (power m y u g F) (Icc 0 s) := by
  have hK : ContinuousOn (fun t => coulombK (y t)) (Icc 0 s) :=
    ((o.cy.norm.pow 3).inv₀ (fun t h => pow_ne_zero _ (o.pos t h).ne')).smul o.cy
  have h₁ : ContinuousOn (fun r => ⟪u r,F r⟫) (Icc 0 s) := o.cu.inner o.cF
  have h₂ : ContinuousOn (fun r => ⟪g r,coulombK (y r)⟫) (Icc 0 s) := o.cg.inner hK
  exact fun r hr => (h₁ r hr).add ((continuousWithinAt_const (b:=2*m)).mul (h₂ r hr))
lemma ci : ContinuousOn (impulseDensity m y) (Icc 0 s) :=
  continuousOn_const.mul ((o.cy.norm.pow 2).inv₀ (fun t h => pow_ne_zero _ (o.pos t h).ne'))

omit o in
lemma energy_exact (m : ℝ) (y u : ℝ → R3) (t : ℝ) :
    ‖u t‖^2 = 2*en m y u t + 4*m*‖y t‖⁻¹ := by unfold en energy; ring
lemma radial_exact (ht : t ∈ Icc 0 s) :
    (‖y t‖*‖u t‖)^2 = 2*en m y u t*‖y t‖^2 + 4*m*‖y t‖ := by
  rw [mul_pow,energy_exact m y u t]
  have hp := o.pos _ ht
  field_simp

theorem impulse_nonneg (t : ℝ) : 0 ≤ impulseDensity m y t :=
  mul_nonneg o.mass.le (by positivity)

theorem power_bound (ht : t ∈ Icc 0 s) (hg : ‖g t‖ ≤ G) :
    ‖power m y u g F t‖ ≤ H * (‖y t‖ * ‖u t‖) + (2*G) * impulseDensity m y t := by
  unfold power impulseDensity
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (o.bound _ ht)
      (norm_nonneg _)).trans_eq (by ring))
  · have h0 := o.mass
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*m)]
    apply (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity : 0 ≤ 2*m)).trans
    rw [norm_coulombK]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg (by positivity))
      (by positivity : 0 ≤ 2*m)).trans_eq (by ring)

theorem work_bound (ht : t ∈ Icc 0 s) {M : ℝ}
    (hg : ∀ r ∈ Icc 0 s, ‖g r‖ ≤ G)
    (hu : ∀ r ∈ Icc 0 t, ‖y r‖*‖u r‖ ≤ M) :
    |en m y u t - en m y u 0| ≤ H*M*t + 2*G*(∫ r in (0:ℝ)..s, impulseDensity m y r) := by
  have hG : 0 ≤ G := (norm_nonneg _).trans (hg 0 o.zero)
  have hs : Icc 0 t ⊆ Icc 0 s := Icc_subset_Icc_right ht.2
  have hi : IntervalIntegrable (impulseDensity m y) volume 0 t :=
    (o.ci.mono (by rwa [uIcc_of_le ht.1])).intervalIntegrable
  have hi' : IntervalIntegrable (impulseDensity m y) volume 0 s :=
    (o.ci.mono (by rw [uIcc_of_le o.time])).intervalIntegrable
  have hp : IntervalIntegrable (power m y u g F) volume 0 t :=
    (o.cp.mono (by rwa [uIcc_of_le ht.1])).intervalIntegrable
  have hcomb := (intervalIntegrable_const (μ:=volume) (a:=0) (b:=t) (c:=H*M)).add
    (hi.const_mul (2*G))
  rw [← increment o.de o.cp ht,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
  apply (intervalIntegral.integral_mono_on ht.1 hp.norm hcomb (fun r hr =>
    (o.power_bound (hs hr) (hg _ (hs hr))).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hu r hr) o.strength) le_rfl))).trans
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul (2*G)),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,sub_zero,smul_eq_mul,
    mul_comm t]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun r => o.impulse_nonneg r) hi') (by positivity))

end Orbit
end
end NewtonI.Pair
