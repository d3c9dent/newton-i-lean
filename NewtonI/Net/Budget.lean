import NewtonI.Net.Graphs

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500

def fineFactor (k K : ℕ) : ℝ :=
  k*(k:ℝ)*(Trial.passageCost k+ (Trial.weakCost K:ℝ) + (2*k+1:ℝ))+1

lemma fine_one (k K : ℕ) : 1 ≤ fineFactor k K := by
  unfold fineFactor
  exact le_add_of_nonneg_left (by positivity)

def price (B K : ℕ) : ℝ := 1 + ∑ k ∈ Finset.range (B+1), fineFactor k K

lemma pay (B K : ℕ) : 1 ≤ price B K := le_add_of_nonneg_right
  (Finset.sum_nonneg fun i _ => zero_le_one.trans (fine_one i K))

lemma pay_single {k B : ℕ} (hk : k ≤ B) (K : ℕ) : fineFactor k K ≤ price B K := by
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  exact Finset.single_le_sum (f:=fun i => fineFactor i K)
    (fun i _ => zero_le_one.trans (fine_one i K)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

lemma fine_bound {k B : ℕ} (hk : k ≤ B) (K : ℕ) {b : ℝ} (hb : 1 ≤ b) :
    ↑(k*k*Trial.levelCost k K b)+1 ≤ price B K*b^30 := by
  have hp := one_le_pow₀ hb (n:=30)
  have h₁ : (Trial.binaryCost k b:ℝ) ≤ 2*k*b^30 + 1 :=
    (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 2*k*b^30)).le
  apply le_trans _ (mul_le_mul_of_nonneg_right (pay_single hk K) (zero_le_one.trans hp))
  unfold Trial.levelCost fineFactor
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_add]
  have hf : 0 ≤ (Trial.passageCost k:ℝ)+Trial.weakCost K := by positivity
  have hr : (Trial.passageCost k:ℝ)+Trial.weakCost K+Trial.binaryCost k b ≤
      (Trial.passageCost k + (Trial.weakCost K:ℝ)+(2*k+1:ℝ))*b^30 := by
    linarith only [h₁,hp,le_mul_of_one_le_right hf hp]
  linarith only [hp,mul_le_mul_of_nonneg_left hr (show 0 ≤ (k:ℝ)*k by positivity)]

lemma coarse_bound {k B : ℕ} (hk : k ≤ B) :
    ↑(k*k*Trial.passageCost k)+(2:ℝ) ≤ price B 0 + 1 := by
  have h := pay_single hk 0
  unfold fineFactor at h
  rw [Nat.cast_mul,Nat.cast_mul]
  apply le_trans _ (add_le_add_left h 1)
  linarith only [show 0 ≤ (k:ℝ)*k*(Trial.weakCost 0 + (2*k+1:ℝ)) by positivity]

lemma factor_mono {k B : ℕ} (hk : k ≤ B) : factor k ≤ factor B :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hk) _) (by norm_num)

lemma cells_eventual (q : Settings) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, 8*(factor K)^2 ≤ q.b n := q.grows _

end
end NewtonI.Net
