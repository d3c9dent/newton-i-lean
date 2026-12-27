import NewtonI.Bulk.Geometric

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

def strongSet (i : Fin A.n) := Finset.univ.filter fun j => i ≠ j ∧ R.F < R.w i j
lemma strong_mem : j ∈ R.strongSet i ↔ i ≠ j ∧ R.F < R.w i j := by simp [strongSet]
lemma strong_retained (i : Fin A.n) : R.strongSet i ⊆ R.retained i := by
  intro j hj
  obtain ⟨he,hf⟩ := R.strong_mem.mp hj
  exact (Mask.mem_kept _).mpr ⟨he,(half_le_self (zero_le_one.trans R.scale_lower)).trans hf.le⟩
lemma strong_admissible (s : R.Stopped) (i : Fin A.n) : R.omitSet i (R.strongSet i) := by
  have h := (Finset.card_le_card (R.strong_retained i)).trans_lt
    (Mask.degree _ s.stars (R.mask s).threshold R.ready.tree i)
  exact ⟨fun hi => (R.strong_mem.mp hi).1 rfl,h.trans_le (by omega),
    fun _ he hf => R.strong_mem.mpr ⟨he,hf⟩⟩

variable {B : Finset (Fin A.n)}

lemma rem_eq (h : i ∉ B) (ht : t ∈ R.P.J) :
    R.remainder i B t = (∑ j, R.P.push i j t) - (∑ j ∈ B, R.P.push i j t) -
      (∫ v in (0:ℝ)..t, R.P.E i v) := by
  have hh := R.rem_inc i B ht (left_mem_Icc.mpr ht.1)
  rw [R.remainder_zero,sub_zero] at hh
  rw [hh]
  simp_rw [kick,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1]
  rw [live,Finset.sum_sdiff_eq_sub (Finset.subset_univ _),excluded,Finset.sum_insert h]
  change (∑ j, R.P.push i j t) - (R.P.push i i t + ∑ j ∈ B, R.P.push i j t) - _ = _
  rw [R.P.push_self,zero_add]

lemma mask_eq (i : Fin A.n) (ht : t ∈ R.P.J) :
    R.P.smooth i (R.maskAt i) t = R.remainder i (R.strongSet i) t -
      ∑ j ∈ R.retained i \ R.strongSet i, R.maskAt i j • R.P.push i j t := by
  have h : i ∉ R.strongSet i := fun hi => (R.strong_mem.mp hi).1 rfl
  have he : (∑ j ∈ R.strongSet i, R.maskAt i j • R.P.push i j t) =
      ∑ j ∈ R.strongSet i, R.P.push i j t := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [maskAt,Mask.high _ (zero_lt_one.trans_le R.scale_lower) (R.strong_mem.mp hj).2.le,one_smul]
  rw [R.rem_eq h ht,Finset.sum_sdiff_eq_sub (R.strong_retained i),he,R.P.smooth_eq i _ ht,
    ← R.retained_eq,retainedForce]
  abel

lemma mask_cost (s : R.Stopped) (i : Fin A.n) (ht : t ∈ R.P.J) :
    ‖∑ j ∈ R.retained i \ R.strongSet i, R.maskAt i j • R.P.push i j t‖ ≤ R.smallCharge := by
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _ ∈ R.retained i \ R.strongSet i, charge A.n A.b R.F)
  · apply Finset.sum_le_sum
    intro j hj
    obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hj
    have he := ((Mask.mem_kept _).mp h).1
    have hf : R.w i j ≤ R.F := le_of_not_gt (fun hh => h' (R.strong_mem.mpr ⟨he,hh⟩))
    rw [norm_smul,Real.norm_of_nonneg (Mask.nn R.G.w R.F i j)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Mask.one R.G.w R.F i j)).trans
      (R.P.one_push (R.mask s) he ht (R.mask s).threshold.le hf)
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_le_card Finset.sdiff_subset).trans (R.degree s i))) (charge_nn A _)

theorem strict_mask (x : R.Tested G C D) (i : Fin A.n) (ht : t ∈ R.P.J) :
    ‖R.P.smooth i (R.maskAt i) t‖ < allowance A.n R.q.γ R.q.C₁ t := by
  rw [R.mask_eq i ht]
  apply lt_of_le_of_lt (norm_sub_le _ _)
  exact lt_of_lt_of_eq (add_lt_add_of_le_of_lt
    (R.half_remainder x (R.strong_admissible x.s i) ht)
    ((R.mask_cost x.s i ht).trans_lt (R.slack x ht))) (add_halves _)


end
end NewtonI.Physical.Trial
