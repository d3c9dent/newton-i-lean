import NewtonI.Bulk.Partition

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

open Bulk
abbrev accumulated (i : Fin A.n) (T : Finset (Fin A.n)) (t : ℝ) :=
  ∑ j ∈ T, R.massAt i j 0 t
lemma mass_zero (i j : Fin A.n) : R.massAt i j 0 0 = 0 := by simp [massAt]
lemma mass_add (i j : Fin A.n) (ht : t ∈ R.P.J) (hu : u ∈ Icc 0 t) :
    R.massAt i j 0 t - R.massAt i j 0 u = R.massAt i j u t := by
  have he := (R.P.cforce i j).norm
  have hu' : u ∈ R.P.J := Icc_subset_Icc_right ht.2 hu
  simp only [massAt,integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le ht.1,← intervalIntegral.integral_of_le hu.1,
    ← intervalIntegral.integral_of_le hu.2,
    ← intervalIntegral.integral_add_adjacent_intervals
      (he.mono (R.sub_I hu')).intervalIntegrable
      (he.mono (uIcc_subset_Icc hu' ht)).intervalIntegrable,add_sub_cancel_left]

lemma accumulated_add (i : Fin A.n) (T : Finset (Fin A.n)) (ht : t ∈ R.P.J) (hu : u ∈ Icc 0 t) :
    R.accumulated i T t - R.accumulated i T u = ∑ j ∈ T, R.massAt i j u t := by
  rw [accumulated,accumulated,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => R.mass_add _ _ ht hu

lemma accumulated_total (i : Fin A.n) (T : Finset (Fin A.n)) :
    R.accumulated i T R.P.s = ∑ j ∈ T, R.P.I i j := by simp only [accumulated,R.mass_total]

lemma weak_total (x : R.Tested G C D) {B : Finset (Fin A.n)} (h : R.omitSet i B) :
    ∑ j ∈ live i B, R.P.I i j ≤ 2*R.absoluteCost G C := by
  rw [← R.accumulated_total i (live i B)]
  have hn := R.absolute_nn G x.c
  apply (additive_bound (f:=R.accumulated i (live i B)) R.step_pos hn
    (by simp [accumulated,R.mass_zero]) _ (right_mem_Icc.mpr R.P.origin)).trans
  · rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left
      (by linarith [R.time_one (right_mem_Icc.mpr R.P.origin),R.step_one x.toControl]) hn
  intro t ht u hu hs
  rw [R.accumulated_add i (live i B) ht hu]
  obtain ⟨r,hr⟩ := R.slice x.toControl x.c x.d x.tests i ht hu hs
  exact hr.weak_sum h

lemma kick_inc (i j : Fin A.n) (ht : t ∈ R.P.J) (hu : u ∈ Icc 0 t) :
    R.P.push i j t - R.P.push i j u = R.kick i j u t := by
  have hu' : u ∈ R.P.J := Icc_subset_Icc_right ht.2 hu
  rw [push,push,kick,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hu.2,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((R.P.cforce i j).mono (R.sub_I hu')).intervalIntegrable
      ((R.P.cforce i j).mono (uIcc_subset_Icc hu' ht)).intervalIntegrable,add_sub_cancel_left]

abbrev allMass (i : Fin A.n) := ∑ j ∈ Finset.univ.erase i, R.P.I i j
lemma allMass_nn (i : Fin A.n) : 0 ≤ R.allMass i := by
  rw [allMass,← R.accumulated_total]
  exact Finset.sum_nonneg fun _ _ => R.mass_nn _ _ _ _

lemma v_accumulated (i : Fin A.n) (ht : t ∈ R.P.J) (hu : u ∈ Icc 0 t) :
    ‖R.P.V i t - R.P.V i u‖ ≤
      R.accumulated i (Finset.univ.erase i) t - R.accumulated i (Finset.univ.erase i) u := by
  have hu' : u ∈ R.P.J := Icc_subset_Icc_right ht.2 hu
  rw [R.accumulated_add i _ ht hu,← sub_sub_sub_cancel_right (R.P.V i t) (R.P.V i u) (R.P.x i).2,
    R.P.vel_eq i ht,R.P.vel_eq i hu',← Finset.sum_sub_distrib]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),R.P.push_self,R.P.push_self,sub_zero,add_zero]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum (fun j _ => by rw [R.kick_inc i j ht hu]; exact R.kick_norm _ _ _ _)

lemma total_variation (i : Fin A.n) :
    BoundedVariationOn (R.P.V i) R.P.J ∧ bulkTotalVariation (R.P.V i) R.P.s ≤ R.allMass i := by
  have h := Bulk.variation (s:=R.P.s) (f:=R.P.V i)
    (m:=R.accumulated i (Finset.univ.erase i))
    (fun _ _ => Finset.sum_nonneg fun _ _ => R.mass_nn _ _ _ _)
    (fun _ ht _ hu => R.v_accumulated i ht hu)
  rw [R.accumulated_total] at h
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal (R.allMass_nn i))⟩


end
end NewtonI.Physical.Trial
