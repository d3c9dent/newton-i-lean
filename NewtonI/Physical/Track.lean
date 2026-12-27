import NewtonI.Physical.Binary

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles
open scoped Classical
set_option maxRecDepth 3200

namespace Prefix
variable {A : Cover.Family} (P : Prefix A) {t : ℝ} {i j k : Fin A.n}

open Binary Tube

lemma escape_speed {b S r : ℝ} (hb : 0 < b) (hs : 0 < S) (hr : 0 < r)
    (h : S ≤ r*b^20) : Real.sqrt (S^3*r⁻¹) ≤ b^10*S := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [← div_eq_mul_inv,div_le_iff₀ hr,mul_pow,← pow_mul,show 10*2 = (20:ℕ) from rfl]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg S)]

def B (A : Cover.Family) := binaryC A.D.B.L0*A.b^10
lemma B_one (A : Cover.Family) : 1 ≤ B A := one_le_mul_of_one_le_of_one_le
  (binary_one _) (one_le_pow₀ A.b1)

variable {e : ℝ}
theorem track (h : i ≠ j) (hv : select i j P.x ∈ A.valid) (hc : P.Controlled i j e)
    (he : e/A.S ≤ A.δ) : Tracked (P.pulse h) A.b (B A) := by
  have hs : (P.pulse h).S = A.S := A.scale.symm
  have low : ∀ u ∈ P.J, A.S ≤ P.r i j u*A.b^20 := fun u hu => by
    linarith only [P.separation hv hc he hu,show 0 < A.S from A.D.hs]
  refine ⟨A.b1,B_one A,P.duration.trans A.D.B.hT_le_one,fun u hu => hs.le.trans (low u hu),?_,?_⟩
  · intro u hu
    rw [hs,B]
    have hi := P.outer hv hc he hu
    exact (le_add_of_nonneg_right (norm_nonneg (P.v i j u))).trans (hi.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
        (pow_pos A.bp _).le) A.D.hs.le))
  · intro u hu
    rw [hs,B]
    apply (min_le_right _ _).trans
    have hq : Real.sqrt (((A.n:ℝ) * P.r i j u)⁻¹) ≤ A.b^10*A.S := by
      have h' := escape_speed A.bp A.D.hs (P.rr h hu) (low u hu)
      rw [mul_inv,← scale_cube,← A.scale]
      exact h'
    change P.r i j u + ‖P.v i j u‖ + Real.sqrt (((A.n:ℝ) * P.r i j u)⁻¹) ≤ _
    linarith only [P.outer hv hc he hu,hq]

lemma integrand_le (h : i ≠ j) (hv : select i j P.x ∈ A.valid) (hc : P.Controlled i j e)
    (he : e/A.S ≤ A.δ) (ht : t ∈ P.J) :
    (P.pulse h).i t ≤ A.S*A.b^40 ∧ (P.pulse h).D t ≤ A.b^60 := by
  have hl : A.S ≤ P.r i j t*A.b^20 := A.scale.le.trans ((P.track h hv hc he).lower t ht)
  have hs : 0 < A.S := A.D.hs
  have hr := P.rr h ht
  change (A.n:ℝ)⁻¹ * (P.r i j t^2)⁻¹ ≤ _ ∧ (A.n:ℝ)⁻¹ * (P.r i j t^3)⁻¹ ≤ _
  rw [← scale_cube,← A.scale,← div_eq_mul_inv,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  constructor
  · have hh := pow_le_pow_left₀ hs.le hl 2
    rw [mul_pow,← pow_mul,show 20*2 = (40:ℕ) from rfl] at hh
    change A.S^3 ≤ _
    linarith only [mul_le_mul_of_nonneg_left hh hs.le]
  · have hh := pow_le_pow_left₀ hs.le hl 3
    rw [mul_pow,← pow_mul,show 20*3 = (60:ℕ) from rfl] at hh
    change A.S^3 ≤ _
    linarith only [hh]

end Prefix

end
end NewtonI.Physical
