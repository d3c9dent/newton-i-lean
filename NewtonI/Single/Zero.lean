import NewtonI.Single.Scale

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 Interval
open CoulombR3.Section1
namespace NewtonI.Slow
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 1600
set_option synthInstance.maxHeartbeats 90000

variable {N m q M a b c K B d : ℝ}
variable {J z u t E : ℝ} {X V F : ℝ → ℝ}

namespace Cost
variable (L : Cost a b M B J)
def H := tilted M B a L.c L.d
def U (X : ℝ → ℝ) (u : ℝ) := X u / L.H u
lemma h_pos (u : ℝ) : 0 < L.H u := tilted_pos L.mass L.moment ..
lemma h_linear (u : ℝ) : u-a ≤ L.H u := by
  refine le_trans (rise_ge a u) ?_
  exact le_trans (le_add_of_nonneg_left (by have := L.mass;positivity : 0 ≤ 1/M))
    (le_trans (le_add_of_nonneg_right (mul_nonneg (tilt_nn L.moment ..) (rise_nn ..)))
      (le_add_of_nonneg_right (mul_nonneg (tilt_nn L.moment ..) (rise_nn ..))))

lemma reassemble (X : ℝ → ℝ) (t : ℝ) : X t = L.H t*L.U X t :=
  (mul_div_cancel₀ _ (L.h_pos t).ne').symm

variable (p : March L X V F E)
include p
lemma u_con : ContinuousOn (L.U X) (Icc a b) :=
  p.cont.div (lift_cont ..).continuousOn (fun _ _ => (L.h_pos _).ne')
lemma u_pos (ht : t ∈ Icc a b) : 0 ≤ L.U X t := div_nonneg (p.pos _ ht) (L.h_pos t).le

variable (init : ∀ t ∈ Icc a b, X t ≤ ∫ v in a..t, V v)
include init
lemma duhamel_zero (ht : t ∈ Icc a b) : X t ≤ E*(t-a) + ∫ u in a..t, (t-u)*F u := by
  have hi := Moment.restrict p.intF L.order ht
  have hc : IntervalIntegrable (fun s => ∫ u in a..s, F u) volume a t :=
    (Moment.primitive_cont ht.1 hi).intervalIntegrable_of_Icc ht.1
  apply (init t ht).trans
  refine (intervalIntegral.integral_mono_on ht.1 (Moment.restrict p.intV L.order ht)
    ((intervalIntegrable_const (c:=E)).add hc) (fun _ hu =>
      p.velocity _ (Icc_subset_Icc_right ht.2 hu))).trans ?_
  rw [intervalIntegral.integral_add intervalIntegrable_const hc,intervalIntegral.integral_const,
    smul_eq_mul,Moment.gap_integral ht.1 hi,mul_comm (t-a)]

variable (pin : L.z = a)
include pin

lemma weighted_zero (ht : t ∈ Icc a b) :
    L.U X t ≤ E + ∫ u in a..t, L.W u * L.U X u := by
  rw [U,div_le_iff₀ (L.h_pos _),add_mul,← intervalIntegral.integral_mul_const]
  refine (L.duhamel_zero p init ht).trans (add_le_add
    (mul_le_mul_of_nonneg_left (L.h_linear t) p.seed) ?_)
  refine intervalIntegral.integral_mono_on ht.1
    ((Moment.restrict p.intF L.order ht).continuousOn_mul (by fun_prop))
    ((Moment.restrict ((L.w_con.mul (L.u_con p)).intervalIntegrable_of_Icc L.order)
      L.order ht).mul_const _) ?_
  intro u hu
  have l := Icc_subset_Icc_right ht.2 hu
  apply (mul_le_mul_of_nonneg_left (p.forcing _ l) (sub_nonneg.mpr hu.2)).trans
  rw [L.reassemble X u]
  unfold W H
  rw [pin]
  linarith only [mul_le_mul_of_nonneg_right (tilted_gap L.mass L.moment a L.c L.d hu.1 hu.2)
    (mul_nonneg (L.nn _ l) (L.u_pos p l))]

lemma normalized_zero (ht : t ∈ Icc a b) : L.U X t ≤ E*Real.exp J := by
  have i : IntervalIntegrable L.W volume a b := L.w_con.intervalIntegrable_of_Icc L.order
  obtain ⟨r,hr⟩ := isCompact_Icc.bddAbove_image (L.u_con p)
  apply (integral_gronwall L.order p.seed i L.w_nn
    (show ∃ D, 0 ≤ D ∧ ∀ t ∈ Icc a b, L.U X t ≤ D from
      ⟨max r 0,le_max_right _ _,fun u hu => (hr ⟨u,hu,rfl⟩).trans (le_max_left _ _)⟩)
    ((L.w_con.mul (L.u_con p)).intervalIntegrable_of_Icc L.order)
    (fun _ => L.weighted_zero p init pin) t ht).trans
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    ((Moment.budget i L.w_nn ht).trans L.bill)) p.seed

end Cost

end
end NewtonI.Slow

