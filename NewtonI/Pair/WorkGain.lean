import NewtonI.Pair.Orbit
import NewtonI.Pair.WorkArithmetic

/-! Newton-I (worktest) implies (workgain) on any closed prefix.
The bound G can be taken equal to the supremum of the primitive. -/
open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Pair
noncomputable section
set_option maxHeartbeats 850000

structure WorkTest (s m H T a G : ℝ) (y u g : ℝ → R3) : Prop where
  time : 0 < T
  duration : s ≤ T
  small : H*T^2 ≤ 1/64
  positive : 0 < a
  speed : en m y u 0 = a^2 / 2
  radius : ‖y 0‖ ≤ 31/10*T*a
  mass : m/(T*a^3) ≤ 1/1000000
  primitive : ∀ t ∈ Icc 0 s, ‖g t‖ ≤ G
  short : G ≤ a/100
  impulse : 2*G*(∫ r in (0:ℝ)..s, impulseDensity m y r) ≤ a^2/100

namespace Orbit
variable {s m H T a G t : ℝ} {y u g F : ℝ → R3}
    (o : Orbit s m H y u g F) (w : WorkTest s m H T a G y u g)
include o w

theorem radius_improve (ht : t ∈ Icc 0 s)
    (he : ∀ v ∈ Icc 0 t, |en m y u v - en m y u 0| ≤ a^2/6) :
    ‖y t‖ < 5*T*a := by
  have ha := w.positive
  have hT := w.time
  have hTa := mul_pos hT ha
  by_cases hr : ‖y t‖ < T*a
  · linarith
  obtain ⟨r,hr',hr0,habove⟩ := last_above ht.1 (o.cy.norm.mono (Icc_subset_Icc_right ht.2))
    (le_of_not_gt hr)
  have hd : ‖y t - y r‖ ≤ 118/100*a*(t-r) := by
    apply displacement o.dy hr'.1 ht.2 hr'.2
    intro v hv
    have hv' := Icc_subset_Icc_left hr'.1 hv
    have e := he v hv'
    rw [w.speed] at e
    have hu := speed_outside hT ha w.mass (habove v hv) e (energy_exact m y u v)
    apply (norm_add_le _ _).trans
    linarith [w.short,w.primitive v (Icc_subset_Icc_right ht.2 hv')]
  have h0 : ‖y r‖ ≤ 31/10*T*a := hr0.trans (max_le w.radius (by linarith))
  have hs : t-r ≤ T := by linarith [hr'.1,ht.2,w.duration]
  have hv := mul_le_mul_of_nonneg_left hs (show 0 ≤ 118/100*a by positivity)
  rw [norm_sub_rev] at hd
  linarith [norm_le_norm_add_norm_sub (y r) (y t)]

theorem energy_improve (ht : t ∈ Icc 0 s)
    (hh : ∀ v ∈ Icc 0 t, ‖y v‖ ≤ 5*T*a ∧ |en m y u v - en m y u 0| ≤ a^2/6) :
    |en m y u t - en m y u 0| < a^2/6 := by
  have ha := w.positive
  have hT := w.time
  have hH := o.strength
  have h (v) (hv : v ∈ Icc 0 t) : ‖y v‖ * ‖u v‖ ≤ 6*T*a^2 := by
    have he := (hh v hv).2
    rw [w.speed] at he
    exact work_radial hT ha (norm_nonneg _) w.mass (hh v hv).1 he
      (o.radial_exact (Icc_subset_Icc_right ht.2 hv))
  apply (o.work_bound ht w.primitive h).trans_lt
  apply lt_of_le_of_lt _ (work_energy ha w.small)
  exact add_le_add (mul_le_mul_of_nonneg_left (ht.2.trans w.duration) (by positivity)) w.impulse

/-- Equation (workgain). The first two bounds are obtained strictly. -/
theorem workgain (ht : t ∈ Icc 0 s) :
    ‖y t‖ < 5*T*a ∧ |en m y u t - en m y u 0| < a^2/6 ∧
      a^2/4 ≤ 2*en m y u t + ⟪y t,F t⟫ := by
  have h0 : ‖y 0‖ ≤ 5*T*a := by linarith [w.radius,mul_pos w.time w.positive]
  have h1 : |en m y u 0 - en m y u 0| ≤ a^2/6 := by rw [sub_self,abs_zero]; positivity
  have hc : ContinuousOn (fun v => |en m y u v - en m y u 0|) (Icc 0 s) :=
    (o.ce.sub continuousOn_const).abs
  obtain ⟨hr,he⟩ := bootstrap_two o.cy.norm hc h0 h1 (fun v hv hh =>
    ⟨o.radius_improve w hv (fun z hz => (hh z hz).2),o.energy_improve w hv hh⟩) t ht
  refine ⟨hr,he,?_⟩
  rw [w.speed] at he
  apply (work_lower o.strength (norm_nonneg _) w.small hr.le he.le).trans
  have hF := (norm_inner_le_norm (𝕜:=ℝ) (y t) (F t)).trans
    (mul_le_mul_of_nonneg_left (o.bound t ht) (norm_nonneg _))
  rw [Real.norm_eq_abs] at hF
  linarith [(abs_le.mp hF).1]

end Orbit
end
end NewtonI.Pair
