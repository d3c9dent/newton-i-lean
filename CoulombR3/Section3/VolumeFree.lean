import CoulombR3.Section3.VolumeStamp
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


theorem free_dom (ht : 0 < T) (hn : 3 ≤ N) (c R a A : ℝ) :
    volume.withDensity (free N c R a T A) ≤ FreePin.law N c R a T A T := by
  have u : ⋃ i, stamp T hn i = univ := by
    ext j; simp [stamp]
  have dis : Pairwise (Disjoint on stamp T hn) := by
    intro i j ij
    exact disjoint_left.mpr (fun x (q : wordBin T hn x.1 = i)
      (r : wordBin T hn x.1 = j) => ij (q.symm.trans r))
  let μ := volume.withDensity (free N c R a T A)
  have e := Measure.restrict_iUnion (μ:=μ) dis (stamp_meas ht hn)
  rw [u,Measure.restrict_univ,Measure.sum_fintype] at e
  let f := fun i => FreePin.block N c R a (blockLen T N) A
      (blockTrunc T N T (i+1)) (decide (i=0))
  change μ ≤ ∑ i ∈ Finset.range (blockCount N), f i
  rw [←Fin.sum_univ_eq_sum_range]
  exact e.le.trans (Finset.sum_le_sum (fun i _ => on_stamp ht hn i c R a A))

lemma stamp_bound (hn : 3 ≤ N) (hc : 0 < c) (hr : 1 ≤ R)
    (hs : c/N ≤ R) (ha : 0 < a) (ht : 0 < T) (hA : 0 < A)
    (i : Fin (blockCount N)) :
    (volume.withDensity (free N c R a T A)) (stamp T hn i) ≤
      ENNReal.ofReal (FreePin.cost c R T / (blockCount N * A)) := by
  have v := on_stamp ht hn i c R a A univ
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter] at v
  exact v.trans (FreePin.block_mass hn hc hr hs ha ht hA _ (FreePin.trunc_vol hn ht _ i.val) _)

lemma total_free (hn : 3 ≤ N) (hc : 0 < c) (hr : 1 ≤ R)
    (hs : c/N ≤ R) (ha : 0 < a) (ht : 0 < T) (hA : 0 < A) :
    (volume.withDensity (free N c R a T A)) univ ≤ ENNReal.ofReal (FreePin.cost c R T / A) :=
  (free_dom ht hn c R a A univ).trans (FreePin.total_mass hn hc hr hs ha ht hA T)

lemma free_rough (hn : 3 ≤ N) (hc : 0 < c) (hr : 1 ≤ R)
    (hs : c/N ≤ 1) (ha : 0 < a) (ht : 0 < T) (hA : 0 < A) :
    ∃ m : Measure R3, IsProbabilityMeasure m ∧ volume.withDensity (free N c R a T A) ≤
      ENNReal.ofReal (FreePin.Cden c R a T A * Real.log N ^ 3) • FreePin.ref a T R m := by
  obtain ⟨m,h,v⟩ := FreePin.roughdensity hn hc hr ht ha hA hs T
  exact ⟨m,h,(free_dom ht hn c R a A).trans v⟩

end
end CoulombR3.Section3.TreeVolume
