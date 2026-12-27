import CoulombR3.Section3.CoordinatesRows
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


variable {V : Set (Fin n)}

lemma norm_put (x : Phases V) : ‖put V x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  by_cases h : i ∈ V
  · rw [put_on ⟨i,h⟩]; exact norm_le_pi_norm x ⟨i,h⟩
  rw [put_off _ h,norm_zero]; exact norm_nonneg x

lemma norm_fire (i : V) (x : R3) : ‖fire i x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro j
  rw [fire_apply,Prod.norm_def]
  split <;> simp

omit [NormedSpace ℝ E] in
lemma compact_max {ι : Type} [TopologicalSpace ι] {s : Set ι}
    (h : IsCompact s) {g : ι → E} (c : ContinuousOn g s) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ i ∈ s, ‖g i‖ ≤ k := by
  obtain ⟨k,b⟩ := (h.image_of_continuousOn c.norm).bddAbove
  exact ⟨max 0 k, le_max_left ..,fun i hi => (b ⟨i,hi,rfl⟩).trans (le_max_right ..)⟩

namespace Layout
variable (L : Layout V)

def off (a : ℝ) (u : ℝ) := u ∈ Ioo 0 a ∧ u ∉ range L.anchor

lemma off_ae : ∀ᵐ u ∂volume.restrict (Icc 0 a), L.off a u := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have h : ∀ᵐ u : ℝ ∂volume, u ∉ range L.anchor := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using (finite_range L.anchor).measure_zero (μ:=volume)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae h] with u hu v
  exact ⟨hu,v⟩

def column (ha : 0 ≤ a) (A : Path a (Op (State n))) (u : ℝ) (i : V) (x : R3) (t : ℝ) :=
  L.green ha A t u (fire i x)

def Bound (ha : 0 ≤ a) (A : Path a (Op (State n))) (Y : ℝ) :=
  0 ≤ Y ∧ ∀ u, L.off a u → ∀ i x, ‖x‖ ≤ 1 → ∀ t ∈ Icc 0 a,
    ∀ j : V, ‖L.column ha A u i x t j‖ ≤ Y

theorem any_bound (ha : 0 ≤ a) (A : Path a (Op (State n))) (fit : L.Fits a) :
    ∃ Y : ℝ, L.Bound ha A Y := by
  obtain ⟨C,hC,e⟩ := compact_max isCompact_Icc ((evo_cont ha A).continuousOn (s:=Icc 0 a))
  obtain ⟨K,hK,g⟩ := compact_max isCompact_Icc ((back_cont ha A).continuousOn (s:=Icc 0 a))
  let M := ∑ j, ‖L.row j‖
  have m : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C*K + C*(‖undo (L.matrix ha A)‖*(M*(C*K))),by positivity,?_⟩
  intro u hu i x hx t ht j
  let y := fire i x
  have one : ‖y‖ ≤ 1 := (norm_fire i x).trans hx
  have l (r : ℝ) (hr : r ∈ Icc 0 a) : ‖kick ha A r u y‖ ≤ C*K := by
    rw [kick]
    split
    · exact ((evolution ha A r).le_of_opNorm_le (e _ hr) (back ha A u y)).trans
        (mul_le_mul_of_nonneg_left (((back ha A u).le_of_opNorm_le
          (g _ (Ioo_subset_Icc_self hu.1)) y).trans (mul_le_of_le_one_right hK one)) hC)
    · simp [mul_nonneg hC hK]
  have j0 : ‖L.source ha A u y‖ ≤ M*(C*K) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro v
    have le : ‖L.row v‖ ≤ M :=
      Finset.single_le_sum (fun j _ => norm_nonneg (L.row j)) (Finset.mem_univ v)
    exact ((L.row v).le_of_opNorm_le le _).trans (mul_le_mul_of_nonneg_left
      (l (L.anchor v) ⟨le_max_right _ _,fit v⟩) m)
  apply (norm_le_pi_norm (L.green ha A t u y) j.val).trans
  rw [green,sub_apply]
  apply (norm_sub_le ..).trans
  refine add_le_add (l t ht) ?_
  apply ((evolution ha A t).le_of_opNorm_le (e t ht) (put V (L.adjust ha A u y))).trans
  apply mul_le_mul_of_nonneg_left _ hC
  exact (norm_put _).trans (((undo (L.matrix ha A)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left j0 (norm_nonneg _)))
end Layout

end
end CoulombR3.Section3.Coordinates
