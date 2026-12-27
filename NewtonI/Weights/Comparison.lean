import NewtonI.Weights.Measure

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2

namespace Density
variable {s d : ℝ} (D E : Density s d) {B : ℝ}

lemma between {A : Set ℝ} (hA : MeasurableSet A) (hd : 0 < d)
    (hi : D.init ≤ B * E.init)
    (hf : ∀ t ∈ A ∩ Ioc 0 s, D.f t ≤ B * E.f t) :
    D.μ.real A ≤ B * E.μ.real A := by
  have hsub : A ∩ Ioc 0 s ⊆ Icc 0 s :=
    (inter_subset_right : A ∩ Ioc 0 s ⊆ _).trans Ioc_subset_Icc_self
  rw [D.apply hA hd,E.apply hA hd,mul_add,← integral_const_mul]
  apply add_le_add
  · rw [← mul_assoc B,← mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hi hd.le) measureReal_nonneg
  · exact setIntegral_mono_on (D.cont.integrableOn_Icc.mono_set hsub)
      ((E.cont.integrableOn_Icc.mono_set hsub).const_mul B) (hA.inter measurableSet_Ioc) hf

lemma compare (hd : 0 < d) (hB : 0 ≤ B) (hi : D.init ≤ B*E.init)
    (hf : ∀ t ∈ Icc 0 s, D.f t ≤ B * E.f t) :
    D.μ ≤ ENNReal.ofReal B • E.μ := by
  let := D.finite
  let := E.finite
  apply Measure.le_iff.mpr
  intro A hA
  rw [smul_apply,smul_eq_mul,← ofReal_measureReal (μ:=D.μ),← ofReal_measureReal (μ:=E.μ),
    ← ENNReal.ofReal_mul hB]
  exact ENNReal.ofReal_le_ofReal (D.between E hA hd hi fun _ hx => hf _ (Ioc_subset_Icc_self hx.2))

lemma block_nonneg (T N : ℝ) (l : ℕ) : 0 ≤ D.block T N l := by
  apply add_nonneg
  · split_ifs <;> first | exact D.nn | exact le_rfl
  exact setIntegral_nonneg (blockTrunc_measurableSet _ _ _ _) fun x hx => D.nonneg x hx.2

lemma block_le {T N : ℝ} {l : ℕ} (hs : 0 ≤ s) (hd : 0 < d) (hT : 0 < T) (hN : 3 ≤ N)
    (ht : s ≤ T) (hl : l ∈ Finset.Icc 1 (blockCount N)) : D.block T N l ≤ D.mass := by
  rw [← D.total_blocks hs hd hT hN ht]
  exact Finset.single_le_sum (f:=D.block T N) (fun i _ => D.block_nonneg _ _ i) hl

lemma bound {A : Set ℝ} (hA : MeasurableSet A) (hd : 0 < d) (hB : 0 ≤ B)
    (hi : D.init/d ≤ B) (hf : ∀ t ∈ Icc 0 s, D.f t ≤ B) :
    D.μ A ≤ ENNReal.ofReal B * volume A := by
  have he : A ∩ Ioc 0 s ⊆ Icc 0 s :=
    (inter_subset_right : A ∩ Ioc 0 s ⊆ _).trans Ioc_subset_Icc_self
  have hg : (∫ t in A ∩ Ioc 0 s, D.f t) ≤ B*volume.real (A ∩ Ioc 0 s) := by
    have hfin : volume (A ∩ Ioc 0 s) ≠ ⊤ := ne_top_of_le_ne_top
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono he)
    apply (setIntegral_mono_on (D.cont.integrableOn_Icc.mono_set he)
      (integrableOn_const (C:=B) hfin) (hA.inter measurableSet_Ioc) (fun t ht => hf _ (he ht))).trans
    rw [setIntegral_const,smul_eq_mul,mul_comm]
  have hv : volume (A ∩ Icc (-d) 0) + volume (A ∩ Ioc 0 s) ≤ volume A := by
    rw [← measure_union (show Disjoint (A ∩ Icc (-d) 0) (A ∩ Ioc 0 s) by
        exact disjoint_left.mpr fun _ h h' => h'.2.1.not_ge h.2.2)
      (hA.inter measurableSet_Ioc)]
    exact measure_mono (union_subset inter_subset_left inter_subset_left)
  let := D.finite
  rw [← ofReal_measureReal (μ:=D.μ),D.apply hA hd]
  apply (ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_right hi
    measureReal_nonneg) hg)).trans
  rw [← mul_add,ENNReal.ofReal_mul hB,ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
  exact mul_le_mul_right (add_le_add (ENNReal.ofReal_toReal_le) (ENNReal.ofReal_toReal_le) |>.trans hv) _

end Density

end
end NewtonI.Weights
