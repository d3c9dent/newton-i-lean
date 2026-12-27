import NewtonI.Bulk.Shift

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Occupation Net
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D G r ρ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {S : NewtonSample A.D.B A.n Ω} {ω : Ω}

def cutoff := R.N^(-(R.q.β/2))
def heavySet (i : Fin A.n) := (R.paths i).filter fun j => R.cutoff ≤ R.w i j * R.topW j

lemma cutoff_pos : 0 < R.cutoff := Real.rpow_pos_of_pos R.nn _
lemma cutoff_le : R.cutoff ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos R.one
  (neg_nonpos.mpr (half_pos R.q.bp).le)
lemma cutoff_scale : R.cutoff⁻¹ = R.N^(R.q.β/2) := by rw [cutoff,Real.rpow_neg R.nn.le,inv_inv]

lemma heavy_count (h : R.Rows G) (i : Fin A.n) :
    ((R.heavySet i).card:ℝ) ≤ pathCost R.q.K G * R.logN * R.N^(R.q.β/2) := by
  rw [← R.cutoff_scale,← div_eq_mul_inv,le_div_iff₀ R.cutoff_pos,
    ← nsmul_eq_mul,← Finset.sum_const]
  apply le_trans _ (h.second i)
  apply le_trans (b:=∑ j ∈ R.heavySet i, min 1 (R.w i j * R.topW j))
  · exact Finset.sum_le_sum fun _ hj => le_min R.cutoff_le (Finset.mem_filter.mp hj).2
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j _ _ => le_min zero_le_one (mul_nonneg (R.wn _ _) (R.Wp j).le))

def offHeavy (i j : Fin A.n) := i ≠ j ∧ R.w i j ≤ R.F ∧ j ∉ R.heavySet i

lemma to_paths (h : R.offHeavy i j) (hm : R.F < R.topW j) : j ∈ R.paths i := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1.symm,hm,fun he => ?_⟩
  rw [topW,he,R.ws] at hm
  exact hm.not_ge h.2.1

lemma light_row (h : R.offHeavy i j) (hm : R.F < R.topW j) :
    R.w i j * R.topW j ≤ R.cutoff :=
  le_of_not_ge fun hg => h.2.2 (Finset.mem_filter.mpr ⟨R.to_paths h hm,hg⟩)

lemma path_sum (h : R.Rows G) {T : Finset (Fin A.n)} (ho : ∀ j ∈ T, R.offHeavy i j) :
    ∑ j ∈ T, (if R.F < R.topW j then R.w i j * R.topW j else 0) ≤
      pathCost R.q.K G * R.logN := by
  rw [← Finset.sum_filter]
  apply le_trans _ (h.second i)
  let B := T.filter (fun j => R.F < R.topW j)
  apply le_trans (b:=∑ j ∈ B, min 1 (R.w i j * R.topW j))
  · apply Finset.sum_le_sum
    intro j hj
    obtain ⟨ht,he⟩ := Finset.mem_filter.mp hj
    exact le_min ((R.light_row (ho _ ht) he).trans R.cutoff_le) le_rfl
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨ht,he⟩ := Finset.mem_filter.mp hj
      exact R.to_paths (ho _ ht) he
    exact fun j _ _ => le_min zero_le_one (mul_nonneg (R.wn _ _) (R.Wp j).le)

def ampShift := R.gr * R.q.K * A.b^100
def largeShift (i : Fin A.n) := R.gr * R.rare i
lemma ampShift_nn : 0 ≤ R.ampShift :=
  mul_nonneg (mul_nonneg R.gr_pos.le (Nat.cast_nonneg _)) (pow_pos A.bp _).le
lemma large_nn (i : Fin A.n) : 0 ≤ R.largeShift i := mul_nonneg R.gr_pos.le (R.rare_nn i)
lemma large_eq (i : Fin A.n) :
    R.largeShift i = R.ampShift *
      (if R.F < R.topW i then Real.sqrt (1 * R.logN * R.topW i / R.N) else 0) := by
  rw [largeShift,rare,ampShift,one_mul]
  split
  · simp only [charge,mul_assoc]; rfl
  · simp


end
end NewtonI.Physical.Trial
