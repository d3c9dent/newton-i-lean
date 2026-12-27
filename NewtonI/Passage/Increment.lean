import NewtonI.Passage.Virial
import NewtonI.Pair.Initial

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

/-! An a priori bound before the sign of the initial energy is known. -/
def total (s m : ℝ) (y : ℝ → R3) := ∫ t in (0:ℝ)..s, impulseDensity m y t
def scaleAt (m : ℝ) (y u g : ℝ → R3) (t : ℝ) :=
  ‖y t‖ + ‖u t+g t‖ + Real.sqrt (m*‖y t‖⁻¹)

variable {s m H t a T G R V : ℝ} {y u g F : ℝ → R3}

lemma total_nonneg (o : Orbit s m H y u g F) : 0 ≤ total s m y :=
  intervalIntegral.integral_nonneg o.time (fun x _ => o.impulse_nonneg x)

lemma scale_eq (n : ℕ) : q n (y t) (u t+g t) = min 1 (scaleAt (n:ℝ)⁻¹ y u g t) := by
  simp [q,scaleAt,mul_inv_rev,mul_comm]

variable (o : Orbit s m H y u g F)
include o

theorem bound_increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x v : ℝ → E} {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (d : ∀ z ∈ Icc 0 s, HasDerivWithinAt x (v z) (Icc 0 s) z) (c : ContinuousOn v (Icc 0 s))
    (h : ∀ z ∈ Icc 0 s, ‖v z‖ ≤ A * impulseDensity m y z + B)
    (ht : t ∈ Icc 0 s) : ‖x t - x 0‖ ≤ A * total s m y + B * s := by
  have sub : uIcc 0 t ⊆ Icc 0 s := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hi := (o.ci.mono sub).intervalIntegrable (μ:=volume)
  have hi' := (o.ci.mono (show uIcc 0 s ⊆ Icc 0 s by rw [uIcc_of_le o.time])).intervalIntegrable
    (μ:=volume)
  rw [← increment d c ht]
  refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
  refine (intervalIntegral.integral_mono_on ht.1 (c.mono sub).intervalIntegrable.norm
    ((hi.const_mul A).add (intervalIntegrable_const (c:=B)))
      (fun z hz => h z (Icc_subset_Icc_right ht.2 hz))).trans ?_
  rw [intervalIntegral.integral_add (hi.const_mul A) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm t]
  exact add_le_add (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
    le_rfl ht.1 ht.2 (Eventually.of_forall fun x => o.impulse_nonneg x) hi') ha)
    (mul_le_mul_of_nonneg_left ht.2 hb)

lemma K_cont : ContinuousOn (fun z => coulombK (y z)) (Icc 0 s) :=
  ((o.cy.norm.pow 3).inv₀ (fun z hz => pow_ne_zero _ (o.pos z hz).ne')).smul o.cy

theorem acceleration_bound (ht : t ∈ Icc 0 s) :
    ‖acceleration m (y t) (F t)‖ ≤ 2 * impulseDensity m y t + H * ‖y t‖ := by
  unfold acceleration impulseDensity
  refine (norm_add_le _ _).trans (add_le_add ?_ (o.bound _ ht))
  have hm := o.mass
  rw [norm_smul,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ 2*m),norm_coulombK,mul_assoc]

theorem velocity_increment (hR : 0 ≤ R) (hr : ∀ z ∈ Icc 0 s, ‖y z‖ ≤ R)
    (ht : t ∈ Icc 0 s) : ‖u t‖ ≤ ‖u 0‖ + 2 * total s m y + H * R * s := by
  have h := bound_increment o (v:=fun z => acceleration m (y z) (F z)) (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg o.strength hR)
    o.du (((continuousOn_const (c:= -(2*m))).smul (K_cont o)).add o.cF)
    (fun z hz => (acceleration_bound o hz).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hr _ hz) o.strength))) ht
  rw [norm_sub_rev] at h
  linarith [norm_le_norm_add_norm_sub (u 0) (u t)]

theorem inverse_increment (hV : 0 ≤ V) (hv : ∀ z ∈ Icc 0 s, ‖u z+g z‖ ≤ V)
    (ht : t ∈ Icc 0 s) :
    m*‖y t‖⁻¹ ≤ m*‖y 0‖⁻¹ + V * total s m y := by
  have d (z) (hz : z ∈ Icc 0 s) :
      HasDerivWithinAt (fun x => m*‖y x‖⁻¹) (m * -⟪u z+g z,coulombK (y z)⟫) (Icc 0 s) z :=
    (Pair.reciprocal (o.dy _ hz) (o.pos _ hz)).const_mul m
  have c : ContinuousOn (fun z => m * -⟪u z+g z,coulombK (y z)⟫) (Icc 0 s) :=
    continuousOn_const.mul (((o.cu.add o.cg).inner (K_cont o)).neg)
  have h := bound_increment o hV (le_refl 0) d c (fun z hz => by
    rw [norm_mul,Real.norm_of_nonneg o.mass.le,norm_neg,add_zero]
    apply (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) o.mass.le).trans
    rw [norm_coulombK,impulseDensity,mul_left_comm V]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hv _ hz) (by positivity))
      o.mass.le) ht
  rw [Real.norm_eq_abs,zero_mul,add_zero] at h
  linarith [(abs_le.mp h).2]

end
end NewtonI.Passage
