import CoulombR3.Section3.VolumeDensity
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


variable {N T R c a A r u q t y s p d : ℝ} {z z' : PhasePoint}


def stamp (T : ℝ) (hn : 3 ≤ N) (i : Fin (blockCount N)) :=
  {j : RoughPin | wordBin T hn j.1 = i}

lemma stamp_meas (ht : 0 < T) (hn : 3 ≤ N) (i : Fin (blockCount N)) :
    MeasurableSet (stamp T hn i) :=
  ((bin_law ht hn).1.comp measurable_fst) (measurableSet_singleton i)

lemma stamped_after (ht : 0 < T) (hn : 3 ≤ N) (i : Fin (blockCount N)) (l c R : ℝ) :
    (volume.withDensity (after N c R l T)).restrict (stamp T hn i) ≤
      FreePin.pos N c R l (blockTrunc T N T (i.val+1)) := by
  have f : MeasurableSet (Prod.fst ⁻¹' Ioc 0 T : Set RoughPin) :=
    measurable_fst measurableSet_Ioc
  have g : MeasurableSet (Prod.fst ⁻¹' blockTrunc T N T (i.val+1) : Set RoughPin) :=
    measurable_fst (blockTrunc_measurableSet ..)
  rw [after_eq,FreePin.pos,FreePin.pos]
  apply Measure.le_iff.mpr
  intro U h
  have m := stamp_meas ht hn i
  rw [Measure.restrict_apply h,withDensity_apply _ (h.inter m),withDensity_apply _ h,
    Measure.restrict_restrict (h.inter m),Measure.restrict_restrict h]
  apply lintegral_mono' (Measure.restrict_mono _ le_rfl) le_rfl
  rintro j ⟨⟨a,b⟩,c⟩
  exact ⟨a,(bin_law ht hn).2.2 T le_rfl i ⟨Ioc_subset_Icc_self c,b⟩⟩

lemma stamped_before (ht : 0 < T) (hn : 3 ≤ N) (i : Fin (blockCount N)) (c R a : ℝ) :
    (volume.withDensity (before N c R a)).restrict (stamp T hn i) ≤
      if decide (i.val=0) then FreePin.neg N c R a else 0 := by
  split
  · rw [←before_eq]; exact Measure.restrict_le_self
  next x =>
    have n : i.val ≠ 0 := by simpa using x
    apply Measure.le_iff.mpr
    intro U h
    rw [Measure.restrict_apply h,withDensity_apply _ (h.inter (stamp_meas ht hn i))]
    apply nonpos_iff_eq_zero.mpr
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem (h.inter (stamp_meas ht hn i))] with j m
    by_cases p : j.1 ≤ 0
    · have v : wordBin T hn j.1 = i := m.2
      have z : ⌊j.1 / blockLen T N⌋₊ = 0 := Nat.floor_eq_zero.mpr
        (lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg p (blockLen_pos ht hn).le) zero_lt_one)
      exact (n (by rw [←v]; simp [wordBin,z])).elim
    simp [before,p]

theorem on_stamp (ht : 0 < T) (hn : 3 ≤ N) (i : Fin (blockCount N)) (c R a A : ℝ) :
    (volume.withDensity (free N c R a T A)).restrict (stamp T hn i) ≤
      FreePin.block N c R a (blockLen T N) A (blockTrunc T N T (i.val+1)) (decide (i.val=0)) := by
  rw [free_split,factor,withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    withDensity_add_left (after_meas ..),Measure.restrict_smul,Measure.restrict_add,FreePin.block]
  intro U
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,add_apply,add_apply]
  apply mul_le_mul_right
  exact add_le_add (stamped_after ht hn i _ c R U) (stamped_before ht hn i c R a U)

end
end CoulombR3.Section3.TreeVolume
