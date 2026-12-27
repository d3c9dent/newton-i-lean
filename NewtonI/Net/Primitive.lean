import NewtonI.Net.Fine

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500

namespace Selection
variable {A : Cover.Family} {k : ℕ} (D : Selection A k) {u t b : ℝ} {i j : Fin k}

open Mask

def sealedAt (U : ℝ) := ∀ i j, D.label i ≠ j →
  U < weight D.R.G.w (D.label i) j → j ∈ D.within i

lemma within_ne {j : Fin A.n} (h : j ∈ D.within i) : D.label i ≠ j := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp h
  exact D.label.injective.ne (Finset.mem_filter.mp hz).2.2
lemma within_card (i : Fin k) : (D.within i).card ≤ k := by
  rw [within,Finset.card_map]
  exact (Finset.card_le_univ _).trans (Fintype.card_fin _).le

lemma U_eq (i : Fin k) (ht : t ∈ D.P.J) :
    D.U i t = (D.P.x (D.label i)).2 + (∑ j ∈ D.within i, D.P.push (D.label i) j t) +
        ∫ v in (0:ℝ)..t, D.P.E (D.label i) v := by
  have hc : ∀ j ∈ D.links i, IntervalIntegrable (D.P.force (D.label i) (D.label j)) volume 0 t :=
    fun j _ => ((D.P.cforce _ _).mono (uIcc_subset_Icc D.P.zero ht)).intervalIntegrable
  have he : ContinuousOn (fun v => ∑ j ∈ D.links i, D.P.force (D.label i) (D.label j) v) D.P.J :=
    continuousOn_finsetSum _ fun _ _ => D.P.cforce _ _
  unfold U rhs
  rw [intervalIntegral.integral_add
    ((he.mono (uIcc_subset_Icc D.P.zero ht)).intervalIntegrable)
    (((D.P.cE _).mono (uIcc_subset_Icc D.P.zero ht)).intervalIntegrable),
    intervalIntegral.integral_finsetSum (f:=fun j => D.P.force (D.label i) (D.label j)) hc,
    within,Finset.sum_map,add_assoc]
  rfl

def outside (i : Fin k) := D.R.retained (D.label i) \ D.within i

lemma outside_eq (i : Fin k) (t : ℝ) :
    (∑ j ∈ D.outside i, D.R.maskAt (D.label i) j • D.P.push (D.label i) j t) =
    (∑ j ∈ Finset.univ \ D.within i, D.R.maskAt (D.label i) j • D.P.push (D.label i) j t) := by
  apply Finset.sum_subset
  · exact fun j hj => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hj).2⟩
  intro j hj hn
  by_cases h : D.label i = j
  · subst j; rw [D.P.push_self,smul_zero]
  · have he : weight D.R.G.w (D.label i) j ≤ D.R.F/2 := le_of_not_ge fun hw =>
      hn (Finset.mem_sdiff.mpr ⟨(mem_kept _).mpr ⟨h,hw⟩,(Finset.mem_sdiff.mp hj).2⟩)
    rw [Trial.maskAt,low _ (zero_lt_one.trans_le D.R.scale_lower) he,zero_smul]

lemma g_identity (i : Fin k) (ht : t ∈ D.P.J) :
    D.g i t = D.P.smooth (D.label i) (D.R.maskAt (D.label i)) t -
      (∑ j ∈ D.within i, (1-D.R.maskAt (D.label i) j) • D.P.push (D.label i) j t) +
      ∑ j ∈ D.outside i, D.R.maskAt (D.label i) j • D.P.push (D.label i) j t := by
  rw [g,D.U_eq i ht,D.outside_eq,Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
  simp_rw [sub_smul,one_smul,Finset.sum_sub_distrib]
  have h := D.R.deviation_eq (D.label i) ht
  rw [Trial.deviation,D.R.retained_eq] at h
  unfold V P
  rw [show D.R.P.V (D.label i) t = _ from sub_eq_iff_eq_add.mp h]
  abel

lemma out_bound (s : D.R.Stopped) (cl : D.sealedAt b) (hf : D.R.F ≤ b)
    (i : Fin k) (ht : t ∈ D.P.J) :
    ‖∑ j ∈ D.outside i, D.R.maskAt (D.label i) j • D.P.push (D.label i) j t‖ ≤
      (D.R.q.K:ℝ)*charge A.n A.b b := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ D.outside i, charge A.n A.b b := by
      apply Finset.sum_le_sum
      intro j hj
      have h := Finset.mem_sdiff.mp hj
      have hh := ((mem_kept D.R.G.w).mp h.1).1
      rw [norm_smul,Real.norm_of_nonneg (Mask.nn D.R.G.w D.R.F (D.label i) j)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Mask.one D.R.G.w D.R.F (D.label i) j)).trans
        (D.P.one_push (D.R.mask s) hh ht ((D.R.mask s).threshold.le.trans hf)
          (le_of_not_gt fun ha => h.2 (cl i j hh ha)))
    _ = ((D.outside i).card:ℝ)*charge A.n A.b b := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_le_card Finset.sdiff_subset).trans (D.R.degree s _))) (charge_nn A b)

theorem prebulk (s : D.R.Stopped) (cl : D.sealedAt b) (hf : D.R.F ≤ b)
    (i : Fin k) (ht : t ∈ D.P.J) :
    ‖D.g i t‖ ≤ allowance A.n D.R.q.γ D.R.q.C₁ t+
      ((k:ℝ)+D.R.q.K)*charge A.n A.b b := by
  have hi : ‖∑ j ∈ D.within i, (1-D.R.maskAt (D.label i) j) • D.P.push (D.label i) j t‖ ≤
      (k:ℝ)*charge A.n A.b b := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ D.within i, charge A.n A.b b :=
        Finset.sum_le_sum (fun _ hj => D.P.lost (D.R.mask s) (D.within_ne hj) ht hf)
      _ = ((D.within i).card:ℝ)*charge A.n A.b b := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (D.within_card i)) (charge_nn A b)
  rw [D.g_identity i ht,add_mul,← add_assoc]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (s.smooth _ _ ht) hi)) (D.out_bound s cl hf i ht))

end Selection

end
end NewtonI.Net
