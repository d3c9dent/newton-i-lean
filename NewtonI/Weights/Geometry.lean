import NewtonI.Weights.Ordered

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2

namespace Pulse
variable (P : Pulse)
def amp (τ : ℝ) := P.m/(P.r τ^2*P.Q^2)
def width (τ : ℝ) := P.r τ/P.Q
def depth (τ : ℝ) := P.m*(P.r τ)⁻¹/P.Q^2
end Pulse

/-- The same inequalities hold on both classes of isolated edges.
No lower bound is required on the duration of a visit. -/
structure Geometry (P : Pulse) (τ C : ℝ) : Prop where
  two : 2 ≤ C
  time : τ ∈ P.J
  minimal : ∀ t ∈ P.J, P.r τ ≤ P.r t
  initial : P.r 0 ≤ C*P.Q
  depth : P.depth τ ≤ C
  linear : ∀ t ∈ P.J, P.Q*|t-τ| ≤ C*P.r t
  radial : ∀ t ∈ P.J, P.r t ≤ C*(P.r τ+P.Q*|t-τ|)
  low : ∀ t ∈ P.J, P.Q ≤ C*P.q t
  high : ∀ t ∈ P.J, P.q t ≤ C*P.Q

namespace Geometry
variable {P : Pulse} {τ C t : ℝ} (Y : Geometry P τ C)
include Y
lemma pos : 0 < C := by linarith [Y.two]
lemma one : 1 ≤ C := by linarith [Y.two]
lemma pp : 0 < P.r τ := P.rad _ Y.time
lemma hh : 0 < P.width τ := div_pos Y.pp P.QQ
lemma AA : 0 < P.amp τ := div_pos P.mm (mul_pos (pow_pos Y.pp _) (pow_pos P.QQ _))
lemma pQ : P.r τ*P.Q ≤ C := by
  have h := P.scale_upper _ P.zero
  exact (mul_le_of_le_one_right Y.pp.le h).trans ((Y.minimal 0 P.zero).trans
    (Y.initial.trans (mul_le_of_le_one_right Y.pos.le h)))
lemma low_hat (ht : t ≤ P.s) : P.Q ≤ C*P.qHat t :=
  Y.low _ ⟨le_max_right _ _,max_le ht P.origin⟩
lemma high_hat (ht : t ≤ P.s) : P.qHat t ≤ C*P.Q :=
  Y.high _ ⟨le_max_right _ _,max_le ht P.origin⟩
lemma initial_mass : P.start ≤ P.amp τ :=
  div_le_div_of_nonneg_left P.mm.le (mul_pos (pow_pos Y.pp _) (pow_pos P.QQ _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Y.pp.le (Y.minimal _ P.zero) _) (sq_nonneg _))

theorem dist : P.distBound P.Q (2*C) P.J := by
  intro b hb
  let d := C*b/P.Q
  have hd : 0 ≤ d := (div_pos (mul_pos Y.pos hb) P.QQ).le
  have hs : P.J ∩ {t | P.r t ≤ b} ⊆ Icc (τ-d) (τ+d) := by
    intro t ht
    have h : |t-τ| ≤ d := (le_div_iff₀ P.QQ).mpr (by
      rw [mul_comm]
      exact (Y.linear t ht.1).trans (mul_le_mul_of_nonneg_left ht.2 Y.pos.le))
    exact ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩
  apply (measure_mono hs).trans_eq
  rw [Real.volume_Icc]
  congr 1
  unfold d
  ring

lemma integral_bound {ν : ℕ} (hν : 2 ≤ ν) {B : Set ℝ} (h : MeasurableSet B) (hs : B ⊆ P.J)
    {d : ℝ} (hd : 0 < d) (hl : ∀ t ∈ B, d ≤ P.r t) :
    (∫ t in B, P.m*(P.r t ^ ν)⁻¹) ≤ 8*C*P.m/(P.Q*d^(ν-1)) := by
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (P.ordered hν h hs (by linarith [Y.two]) P.QQ hd hl
    (P.restrict_dist Y.dist hs)) P.mm.le).trans_eq
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma impulse : (∫ t in (0:ℝ)..P.s, P.i t) ≤ 8*C*P.r τ*P.Q*P.amp τ := by
  rw [intervalIntegral.integral_of_le P.origin,← integral_Icc_eq_integral_Ioc]
  apply (Y.integral_bound (le_refl 2) measurableSet_Icc (Subset.refl _) Y.pp Y.minimal).trans_eq
  have hp := Y.pp
  have hq := P.QQ
  unfold Pulse.amp
  norm_num
  field_simp

lemma D_pos : P.dStar.pos ≤ 8*C*P.Q*P.amp τ := by
  change (∫ t in (0:ℝ)..P.s, P.D t) ≤ _
  rw [intervalIntegral.integral_of_le P.origin,← integral_Icc_eq_integral_Ioc]
  apply (Y.integral_bound (show 2 ≤ 3 by decide) measurableSet_Icc (Subset.refl _) Y.pp
    Y.minimal).trans_eq
  have hp := Y.pp
  have hq := P.QQ
  unfold Pulse.amp
  norm_num
  field_simp
end Geometry

end
end NewtonI.Weights
