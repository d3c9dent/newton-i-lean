import NewtonI.Passage.Velocity

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

/-! Integrate from a closest approach in either direction, including a
truncated passage. A side can have zero length. -/

structure Side (P : Arc) where
  l : ℝ
  t : ℝ → ℝ
  nn : 0 ≤ l
  ct : Continuous t
  mem : ∀ x ∈ Icc 0 l, t x ∈ P.J₀
  dist : ∀ x ∈ Icc 0 l, |t x - P.τ| = x

namespace Arc
variable (P : Arc)

def left : Side P where
  l := P.τ
  t x := P.τ - x
  nn := P.nearest.1
  ct := by fun_prop
  mem x hx := ⟨sub_nonneg.mpr hx.2,by linarith [P.nearest.2,hx.1]⟩
  dist x hx := by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hx.1]

def right : Side P where
  l := P.s-P.τ
  t x := P.τ + x
  nn := sub_nonneg.mpr P.nearest.2
  ct := by fun_prop
  mem x hx := ⟨add_nonneg P.nearest.1 hx.1,by linarith [hx.2]⟩
  dist x hx := by rw [add_sub_cancel_left,abs_of_nonneg hx.1]

abbrev i := impulseDensity P.m P.y
def D (t : ℝ) := P.m * (P.r t ^ 3)⁻¹
def moment (t : ℝ) := |t-P.τ| * P.D t
def tail (d : ℝ) := P.J₀ ∩ {t | d ≤ |t-P.τ|}

lemma ci : ContinuousOn P.i P.J₀ := P.orbit.ci
lemma cD : ContinuousOn P.D P.J₀ :=
  continuousOn_const.mul ((P.orbit.cy.norm.pow 3).inv₀ fun _ h => (pow_pos (P.rr h) _).ne')
lemma cmoment : ContinuousOn P.moment P.J₀ :=
  (continuous_id.sub continuous_const).abs.continuousOn.mul P.cD
lemma D_nonneg (t : ℝ) : 0 ≤ P.D t := mul_nonneg P.mm.le (by positivity)
lemma i_nonneg (t : ℝ) : 0 ≤ P.i t := P.orbit.impulse_nonneg t

lemma sides (f : ℝ → ℝ) (h : IntegrableOn f P.J₀) :
    (∫ t in (0:ℝ)..P.s, f t) =
     (∫ x in (0:ℝ)..P.left.l, f (P.left.t x)) + ∫ x in (0:ℝ)..P.right.l, f (P.right.t x) := by
  change _ = (∫ x in (0:ℝ)..P.τ, f (P.τ-x)) + ∫ x in (0:ℝ)..P.s-P.τ, f (P.τ+x)
  rw [intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_comp_add_left,
    sub_self,sub_zero,add_zero,add_sub_cancel]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le P.nearest.1).mpr
      (h.mono_set (Icc_subset_Icc_right P.nearest.2)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le P.nearest.2).mpr
      (h.mono_set (Icc_subset_Icc_left P.nearest.1)))).symm

lemma both {f : ℝ → ℝ} {B : ℝ} (h : ContinuousOn f P.J₀)
    (hb : ∀ J : Side P, (∫ x in (0:ℝ)..J.l, f (J.t x)) ≤ B) :
    (∫ t in (0:ℝ)..P.s, f t) ≤ 2*B := by
  rw [P.sides _ h.integrableOn_Icc]
  linarith [hb P.left,hb P.right]

lemma tails {f : ℝ → ℝ} {d B : ℝ} (h : ContinuousOn f P.J₀) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hb : ∀ J : Side P, d ≤ J.l → (∫ x in d..J.l, f (J.t x)) ≤ B) :
    (∫ t in P.tail d, f t) ≤ 2*B := by
  have hm : MeasurableSet {t | d ≤ |t-P.τ|} :=
    measurableSet_le measurable_const (measurable_id.sub measurable_const).abs
  let g := {t | d ≤ |t-P.τ|}.indicator f
  have he (J : Side P) : (∫ x in (0:ℝ)..J.l, g (J.t x)) ≤ B := by
    have he' : (∫ x in (0:ℝ)..J.l, g (J.t x)) =
        ∫ x in (0:ℝ)..J.l, (Ici d).indicator (fun z => f (J.t z)) x := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le J.nn]
      intro x hx
      simp [g,Set.indicator,J.dist _ hx]
    rw [he',intervalIntegral.integral_of_le J.nn,← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Ici,
      show Icc 0 J.l ∩ Ici d = Icc d J.l by ext x; simp; grind]
    rcases le_or_gt d J.l with hc|hc
    · rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hc]
      exact hb J hc
    · rw [Icc_eq_empty_of_lt hc,setIntegral_empty]; exact hB
  rw [tail,← setIntegral_indicator hm,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le P.orbit.time,
    P.sides _ (h.integrableOn_Icc.indicator hm)]
  change (∫ x in (0:ℝ)..P.left.l, g (P.left.t x)) + (∫ x in (0:ℝ)..P.right.l, g (P.right.t x)) ≤ _
  linarith [he P.left,he P.right]

end Arc

end
end NewtonI.Passage
