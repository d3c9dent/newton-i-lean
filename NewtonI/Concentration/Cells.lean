import NewtonI.Concentration.Change
import NewtonI.Concentration.Average

/-! L¹ error of a histogram. No lower bound on the probabilities and
no estimate on the density in a particular cell is required. -/
open Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace NewtonI.Concentration
noncomputable section
set_option maxHeartbeats 660000

variable {X M : Type*} [MeasurableSpace X] [Fintype M] [MeasurableSpace M]
    [MeasurableSingletonClass M] (μ : Measure X) [IsProbabilityMeasure μ]
    {n : ℕ} (q : X → M)
def hit (a : M) (x : X) : ℝ := if q x = a then 1 else 0
def mass (a : M) := ∫ x, hit q a x ∂μ
def deviation (x : Fin n → X) := ∑ a, |avg (hit q a) x - mass μ q a|

omit [MeasurableSpace X] [MeasurableSpace M] [MeasurableSingletonClass M] in
lemma hit_sum (x : X) : ∑ a, hit q a x = 1 := by simp [hit]
omit [MeasurableSpace X] [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M] in
lemma hit_sq (a : M) (x : X) : hit q a x^2 = hit q a x := by simp [hit]
omit [MeasurableSpace X] [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M] in
lemma hit_nn (a : M) (x : X) : 0 ≤ hit q a x := by simp [hit]; split <;> norm_num
omit [Fintype M] in
lemma hit_meas (hq : Measurable q) (a : M) : Measurable (hit q a) :=
  Measurable.ite (hq (measurableSet_singleton a)) measurable_const measurable_const
omit [Fintype M] in
lemma hit_l2 (hq : Measurable q) (a : M) : MemLp (hit q a) 2 μ :=
  bounded (hit_meas q hq a) (M:=1) (by intro x; unfold hit; split <;> norm_num)
omit [Fintype M] in
lemma hit_int (hq : Measurable q) (a : M) : Integrable (hit q a) μ :=
  (hit_l2 μ q hq a).integrable (by norm_num)
lemma mass_sum (hq : Measurable q) : ∑ a, mass μ q a = 1 := by
  unfold mass
  rw [← integral_finsetSum _ (fun i _ => hit_int μ q hq i)]
  simp [hit_sum]

omit [MeasurableSpace M] [MeasurableSingletonClass M] [IsProbabilityMeasure μ] in
lemma deviation_nn (x : Fin n → X) : 0 ≤ deviation μ q x := Finset.sum_nonneg fun _ _ => abs_nonneg _
omit [IsProbabilityMeasure μ] in
lemma deviation_meas (n : ℕ) (hq : Measurable q) : Measurable (deviation (n:=n) μ q) :=
  Finset.measurable_fun_sum _ fun a _ =>
    ((avg_meas n (hit_meas q hq a)).sub measurable_const).abs

omit [MeasurableSpace M] [MeasurableSingletonClass M] [IsProbabilityMeasure μ] in
lemma deviation_symm (σ : Equiv.Perm (Fin n)) (x : Fin n → X) :
    deviation μ q (x ∘ σ) = deviation μ q x := by simp only [deviation,avg_symm]

lemma deviation_bound (hn : 0 < n) (hq : Measurable q) (x : Fin n → X) :
    |deviation μ q x| ≤ 2 := by
  rw [abs_of_nonneg (deviation_nn _ _ _)]
  have h₁ : ∑ a, avg (hit q a) x = 1 := by
    unfold avg
    rw [← Finset.sum_div, Finset.sum_comm]
    simp [hit_sum, (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne']
  apply (Finset.sum_le_sum (s:=Finset.univ) (g:=fun a => avg (hit q a) x + mass μ q a) ?_).trans
  · rw [Finset.sum_add_distrib, h₁,mass_sum μ q hq]; norm_num
  intro a _
  have h₂ : 0 ≤ avg (hit q a) x :=
    div_nonneg (Finset.sum_nonneg fun _ _ => hit_nn _ _ _) (Nat.cast_nonneg _)
  have h₃ : 0 ≤ mass μ q a := integral_nonneg (hit_nn q a)
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h₂,abs_of_nonneg h₃])

omit [MeasurableSpace M] [MeasurableSingletonClass M] [IsProbabilityMeasure μ] in
lemma deviation_change (n : ℕ) : Change (deviation (n:=n) μ q) (2/n) := by
  intro i x y h
  unfold deviation
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (g:=fun a => (hit q a (x i)+hit q a (y i))/(n:ℝ)) ?_).trans
  · rw [← Finset.sum_div,Finset.sum_add_distrib,hit_sum,hit_sum]; norm_num
  intro a _
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  rw [sub_sub_sub_cancel_right,avg,avg,← sub_div,← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => by rw [h j hj,sub_self]),
    abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hit_nn _ _ _),abs_of_nonneg (hit_nn _ _ _)])

end
end NewtonI.Concentration
