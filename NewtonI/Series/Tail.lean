import NewtonI.Series.Elementary

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Series
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3500
variable {ι : Type*} {k m : ℕ} {S : Finset ι} {w : ι → ℝ} {N c L ξ z : ℝ}

lemma geometric (m : ℕ) : (∑ i ∈ Finset.range m, (1/2:ℝ)^i) ≤ 2 := by
  linarith [geom_sum_mul ((1:ℝ)/2) m,show 0 ≤ (1/2:ℝ)^m by positivity]

lemma tail (hw : ∀ i, 0 ≤ w i) (hN : 0 ≤ N)
    (low : ∀ k < m, elementary w S k ≤ N*(1/2)^k) (last : elementary w S m ≤ 1/2) :
    ∏ j ∈ S, (1+w j) ≤ 4*N := by
  let f := elementary w S
  have hlo : ∑ k ∈ Finset.range m, f k ≤ N*2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (geometric m) hN)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => low k (Finset.mem_range.mp hk)
  have hhi (n : ℕ) : ∑ k ∈ Finset.range n, f (m+k) ≤ (∑ k ∈ Finset.range n, f k) * (1/2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro k _
    rw [Nat.add_comm]
    exact (split_size hw S k m).trans (mul_le_mul_of_nonneg_left last (nn hw S k))
  have bound (n : ℕ) : ∑ k ∈ Finset.range n, f k ≤ 4*N := by
    have le : ∑ k ∈ Finset.range n, f k ≤ ∑ k ∈ Finset.range (m+n), f k :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_add_left _ _)) (fun k _ _ => nn hw S k)
    rw [Finset.sum_range_add] at le
    linarith [hhi n]
  rw [Finset.prod_one_add,Finset.sum_powerset]
  exact bound _

def surcharge (c N : ℝ) (k : ℕ) :=
  Real.exp (((k:ℝ)+1)^2/(c^2*Real.log N))

def scale (c : ℝ) := Real.exp (-12/c)
lemma slope (hc : 0 < c) (hl : 1 ≤ c*L) (hk : 1 ≤ k) (hu : k ≤ ⌈c*L⌉₊) :
    ((k:ℝ)+1)^2/(c^2*L) ≤ (k:ℝ)*(8/c) := by
  have hn : 0 < L := pos_of_mul_pos_right (by linarith : 0 < c*L) hc.le
  have hp : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hu' : (k:ℝ) ≤ 2*(c*L) := by
    have h : (k:ℝ) ≤ ⌈c*L⌉₊ := by exact_mod_cast hu
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ c*L)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α:=ℝ) k)]

lemma scale_price (hc : 0 < c) (hl : 1 ≤ c*Real.log N) (hz : 0 ≤ z) (hu : z ≤ scale c)
    (hk : 1 ≤ k) (hn : k ≤ ⌈c*Real.log N⌉₊) :
    z^k * surcharge c N k ≤ Real.exp ((k:ℝ)*(-4/c)) := by
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hu k) (Real.exp_nonneg _)).trans
  rw [scale,← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  have hh := slope hc hl hk hn
  simp only [div_eq_mul_inv] at hh ⊢
  linarith

end
end NewtonI.Series
