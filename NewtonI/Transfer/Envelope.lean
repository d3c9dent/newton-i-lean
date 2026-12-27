import NewtonI.Transfer.Response
import NewtonI.Pair.Jacobian

/-! p:binarytransfer, Step 1. For an escaping orbit the coefficient
is at most a fixed constant times (b⁻³⁰+|t-τ|)⁻². A bounded coefficient
fits the same proof. All exponents below are independent of b and κ. -/
open Set Function MeasureTheory
open scoped RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Transfer
noncomputable section
set_option maxHeartbeats 800000

def cutoff (b : ℝ) := (b^30)⁻¹
def amplitude (B : ℝ) := 4*B+128
def exponent (B : ℝ) : ℕ := 32 + 62 * rate (amplitude B)
def D (b τ B : ℝ) := factor (cutoff b) τ (amplitude B)

variable {T b τ B s t : ℝ} {y : ℝ → R3}
lemma cutoff_pos (hb : 2 ≤ b) : 0 < cutoff b := by
  have h : 0 < b := by linarith
  unfold cutoff; positivity
lemma cutoff_le (hb : 2 ≤ b) : cutoff b ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : 1 ≤ b))
lemma width_le (hb : 2 ≤ b) (hT : T ≤ 1) (hτ : τ ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    width (cutoff b) τ t ≤ 2 := by
  have h : |t-τ| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [ht.2,hτ.1],by linarith [ht.1,hτ.2]⟩
  unfold width
  linarith [cutoff_le hb]

structure Envelope (T b τ : ℝ) (y : ℝ → R3) : Prop where
  large : 2 ≤ b
  time : τ ∈ Icc 0 T
  short : T ≤ 1
  rad : ∀ t ∈ Icc 0 T, (width (cutoff b) τ t)^2 ≤ 32*‖y t‖^3

lemma far_envelope (hb : 2 ≤ b) (ht : 0 ≤ T) (hT : T ≤ 1)
    (h : ∀ t ∈ Icc 0 T, (1:ℝ)/2 ≤ ‖y t‖) : Envelope T b 0 y := by
  refine ⟨hb,⟨le_rfl,ht⟩,hT,?_⟩
  intro t hv
  have h₁ := width_le hb hT ⟨le_rfl,ht⟩ hv
  have h₂ := pow_le_pow_left₀ (width_pos (cutoff_pos hb) _ _).le h₁ 2
  linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (h t hv) 3]

lemma fast_envelope {a : ℝ} (hb : 2 ≤ b) (hT : T ≤ 1) (he : Pair.Escape T a τ y)
    (h : ∀ t ∈ Icc 0 T, Binary.threshold b ≤ ‖y t‖) : Envelope T b τ y := by
  refine ⟨hb,he.time,hT,?_⟩
  intro t ht
  have h₁ := pow_le_pow_left₀ (Binary.threshold_pos (by linarith : 0 < b)).le (h t ht) 3
  rw [show Binary.threshold b ^ 3 = 8 * cutoff b ^ 2 by
    unfold Binary.threshold cutoff; ring] at h₁
  have hs := sq_nonneg (cutoff b - |t-τ|)
  rw [sub_sq,sq_abs] at hs
  rw [width,add_sq,sq_abs]
  linarith [he.parabolic t ht,show 0 ≤ ‖y t‖^3 by positivity]

lemma D_span (hb : 2 ≤ b) (hT : T ≤ 1) (hτ : τ ∈ Icc 0 T) (B : ℝ) :
    D b τ B 0 T ≤ b^(62*rate (amplitude B)) := by
  have h := gain_span (cutoff_pos hb) (cutoff_le hb) hτ hT (rate (amplitude B))
  apply h.trans
  have hp : 0 < b := by linarith
  have hl : 2/cutoff b ≤ b^31 := by
    rw [cutoff,div_inv_eq_mul,pow_succ]
    linarith [mul_le_mul_of_nonneg_right hb (pow_nonneg hp.le 30)]
  apply (pow_le_pow_left₀ (div_pos (by norm_num) (cutoff_pos hb)).le hl _).trans_eq
  rw [← pow_mul,← mul_assoc]; norm_num

lemma D_product {ι : Type*} (hb : 2 ≤ b) (hT : T ≤ 1) (hτ : τ ∈ Icc 0 T) (B : ℝ)
    (S : Finset ι) (l r : ι → ℝ)
    (hl : ∀ i ∈ S, l i ∈ Icc 0 T) (hr : ∀ i ∈ S, r i ∈ Icc 0 T)
    (h : (↑S : Set ι).PairwiseDisjoint
      (fun i => Ioo (min (l i) (r i)) (max (l i) (r i)))) :
    ∏ i ∈ S, D b τ B (l i) (r i) ≤ b^(exponent B) := by
  have hd := cutoff_pos hb
  apply (gain_product (major_pos hd τ (amplitude B)) (major_mono hd τ (amplitude B))
    S l r (hτ.1.trans hτ.2) hl hr h).trans
  exact (D_span hb hT hτ B).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left ..))

lemma phase_cost (hb : 2 ≤ b) (hT : T ≤ 1) (hτ : τ ∈ Icc 0 T) (B : ℝ)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    3*D b τ B s t / cutoff b ≤ b^(exponent B) := by
  have hp : 0 < b := by linarith
  have hst := uIcc_subset_Icc hs ht
  have h0 : D b τ B s t ≤ D b τ B 0 T :=
    factor_mono (cutoff_pos hb) (by rwa [uIcc_of_le (hτ.1.trans hτ.2)])
  rw [exponent,pow_add,cutoff,div_inv_eq_mul]
  have h32 : 3*b^30 ≤ b^32 := by
    rw [show 32 = 2 + (30:ℕ) by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hpos := factor_ge (cutoff_pos hb) τ (amplitude B) s t
  rw [mul_right_comm]
  exact mul_le_mul h32 (h0.trans (D_span hb hT hτ B)) (zero_le_one.trans hpos) (by positivity)

end
end NewtonI.Transfer
