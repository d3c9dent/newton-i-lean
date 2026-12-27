import NewtonI.Moment.Gronwall
import NewtonI.Moment.AC

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Moment
noncomputable section
set_option maxHeartbeats 950000

open scoped Interval
variable {a b c t u E m : ℝ}

variable {F : ℝ → ℝ}

lemma primitive_cont (ht : a ≤ t) (hi : IntervalIntegrable F volume a t) :
    ContinuousOn (fun s => ∫ u in a..s, F u) (Icc a t) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rwa [uIcc_of_le ht] at hc

/-- Integration by parts as in the single-centre proof. -/
lemma gap_integral (ht : a ≤ t) (hi : IntervalIntegrable F volume a t) :
    (∫ s in a..t, ∫ u in a..s, F u) = ∫ u in a..t, (t-u)*F u := by
  have h := integral_mul_add_mul_of_integral ht (f:=fun x => t-x)
    (g:=fun s => ∫ u in a..s, F u) (f':=fun _ => -1) (g':=F)
    intervalIntegrable_const hi
    (fun s _ => by rw [intervalIntegral.integral_const,smul_eq_mul]; ring) (fun s _ => by simp)
  simp only [sub_self,zero_mul,intervalIntegral.integral_same,mul_zero,neg_one_mul] at h
  have H : IntervalIntegrable (fun s => (t-s)*F s) volume a t :=
    hi.continuousOn_mul (by fun_prop)
  have hi₁ : IntervalIntegrable (fun s => -(∫ u in a..s, F u)) volume a t :=
    (primitive_cont ht hi).neg.intervalIntegrable_of_Icc ht
  rw [intervalIntegral.integral_add hi₁
    H,intervalIntegral.integral_neg] at h
  linarith

structure Motion (L H : Load a b) (E : ℝ) (X V F : ℝ → ℝ) : Prop where
  seed : 0 ≤ E
  intF : IntervalIntegrable F volume a b
  intV : IntervalIntegrable V volume a b
  cont : ContinuousOn X (Icc a b)
  pos : ∀ t ∈ Icc a b, 0 ≤ X t
  nn : ∀ t ∈ Icc a b, 0 ≤ F t
  forcing : ∀ t ∈ Icc a b, F t ≤ (L.f t + H.f t)*X t
  position : ∀ t ∈ Icc a b, X t ≤ ∫ v in a..t, V v
  velocity : ∀ t ∈ Icc a b, V t ≤ E + ∫ v in a..t, F v

namespace Motion
variable {L H : Load a b} {X V : ℝ → ℝ} (d : Motion L H E X V F)
include d

lemma bound : Control L H E X F := by
  refine ⟨d.seed,d.cont.aestronglyMeasurable measurableSet_Icc,d.intF,d.pos,d.nn,d.forcing,?_⟩
  intro t ht
  have hi := restrict d.intF L.order ht
  have hc : IntervalIntegrable (fun s => ∫ u in a..s, F u) volume a t :=
    (primitive_cont ht.1 hi).intervalIntegrable_of_Icc ht.1
  apply (d.position t ht).trans
  apply (intervalIntegral.integral_mono_on ht.1 (restrict d.intV L.order ht)
    ((intervalIntegrable_const (c:=E)).add hc) (fun _ hu =>
      d.velocity _ (Icc_subset_Icc_right ht.2 hu))).trans_eq
  rw [intervalIntegral.integral_add intervalIntegrable_const hc,intervalIntegral.integral_const,
    smul_eq_mul,gap_integral ht.1 hi]

theorem estimate (ht : t ∈ Icc a b) :
    V t + (∫ x in a..b, F x) ≤ 3*L.P H*E*Real.exp (2*L.loss H) := by
  apply le_trans _ (L.combined H d.bound)
  linarith only [d.velocity _ ht,budget d.intF d.nn ht]

end Motion

end
end NewtonI.Moment
