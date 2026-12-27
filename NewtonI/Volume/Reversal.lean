import NewtonI.Volume.Transport
/-! Newton-I §9.3. Exact volume and change of variables, including
time reversal on the unregularized domain. -/
open MeasureTheory Metric Set Filter Function
open scoped Topology ENNReal
open CoulombR3.Section1
namespace NewtonI.Particles
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
variable {n : ℕ} {T : ℝ} {x : State n} {z : ℝ → State n}

def rev (x : State n) : State n := fun i => ((x i).1,-(x i).2)
@[simp] theorem rev_rev (x : State n) : rev (rev x) = x := by
  funext i
  simp [rev]

theorem rev_volume : MeasurePreserving (rev (n:=n)) volume volume := by
  have pair := volume_measurePreserving_arrowProdEquivProdArrow R3 R3 (Fin n)
  have g := (MeasurePreserving.id (volume : Measure (Config n))).prod
    (Measure.measurePreserving_neg (volume : Measure (Config n)))
  exact (pair.symm _).comp (g.comp pair)

theorem Regular.reverse (h : Regular x T z) :
    Regular (rev (z T)) T (fun s => rev (z (T-s))) := by
  refine ⟨by simp,?_,fun t ht => h.apart _ ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩⟩
  intro t ht
  have e := (h.deriv (T-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩).scomp t
    ((hasDerivAt_id' t).const_sub T)
  rw [neg_one_smul] at e
  apply hasDerivAt_pi.mpr
  intro i
  have a := hasDerivAt_pi.mp e i
  have b := (ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t a
  have c := (ContinuousLinearMap.snd ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t a
  have q := b.prodMk c.neg
  exact q.congr_deriv (by simp [rev,rhs,acc, diff,CoulombR3.Section2.Particles.diff])

theorem reverse_end (hn : 0 < n) (ht : 0 ≤ T) (hx : x ∈ domain T) :
    rev (evolve T x) ∈ domain T ∧ evolve T (rev (evolve T x)) = rev x := by
  obtain ⟨z,hz⟩ := hx
  rw [hz.evolve_eq hn ⟨ht,le_rfl⟩]
  refine ⟨⟨_,hz.reverse⟩,?_⟩
  rw [hz.reverse.evolve_eq hn ⟨ht,le_rfl⟩,sub_self,hz.initial]

def backward (T : ℝ) (y : State n) := rev (evolve T (rev y))

theorem measurable_backward (hn : 0 < n) (ht : 0 ≤ T) : Measurable (backward (n:=n) T) :=
  rev_volume.measurable.comp ((measurable_evolve hn ht).comp rev_volume.measurable)

theorem backward_evolve (hn : 0 < n) (ht : 0 ≤ T) (hx : x ∈ domain T) :
    backward T (evolve T x) = x := by
  simp [backward,(reverse_end hn ht hx).2]

theorem volume_image (hn : 0 < n) (ht : 0 ≤ T) {A : Set (State n)} (hA : A ⊆ domain T) :
    volume (evolve T '' A) = volume A := by
  apply le_antisymm
  · have h : evolve T '' A ⊆ rev ⁻¹' (domain T ∩ evolve T ⁻¹' (rev ⁻¹' A)) := by
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨h1,h2⟩ := reverse_end hn ht (hA hx)
      exact ⟨h1,by simpa only [mem_preimage,h2,rev_rev]⟩
    exact (measure_mono h).trans (rev_volume.measure_preimage_le _ |>.trans
      ((survivor_volume_le hn ht _).trans (rev_volume.measure_preimage_le _)))
  · exact (measure_mono (show A ⊆ domain T ∩ evolve T ⁻¹' (evolve T '' A) from
      fun _ hx => ⟨hA hx,mem_image_of_mem _ hx⟩)).trans (survivor_volume_le hn ht _)

theorem image_eq (hn : 0 < n) (ht : 0 ≤ T) {A : Set (State n)} (hA : A ⊆ domain T) :
    evolve T '' A = (rev ⁻¹' domain T) ∩ backward T ⁻¹' A := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(reverse_end hn ht (hA hx)).1,by rwa [mem_preimage,backward_evolve hn ht (hA hx)]⟩
  rintro ⟨hy,h⟩
  exact ⟨backward T y,h,((reverse_end hn ht (show rev y ∈ domain T from hy)).2).trans
    (rev_rev y)⟩

theorem measurable_image (hn : 0 < n) (ht : 0 ≤ T) {A : Set (State n)}
    (hA : A ⊆ domain T) (hm : MeasurableSet A) : MeasurableSet (evolve T '' A) := by
  rw [image_eq hn ht hA]
  exact (rev_volume.measurable (open_domain hn ht).measurableSet).inter
    (measurable_backward hn ht hm)

theorem map_volume (hn : 0 < n) (ht : 0 ≤ T) {A : Set (State n)} (hA : A ⊆ domain T) :
    MeasurePreserving (evolve T) (volume.restrict A) (volume.restrict (evolve T '' A)) := by
  refine ⟨measurable_evolve hn ht,?_⟩
  ext B hB
  rw [Measure.map_apply (measurable_evolve hn ht) hB,
    Measure.restrict_apply ((measurable_evolve hn ht) hB),Measure.restrict_apply hB,
    ← volume_image hn ht (inter_subset_right.trans hA)]
  congr 1
  ext y
  simp only [mem_image,mem_inter_iff,mem_preimage]
  constructor
  · rintro ⟨x,⟨h,hx⟩,rfl⟩
    exact ⟨h,x,hx,rfl⟩
  · rintro ⟨h,x,hx,rfl⟩
    exact ⟨x,⟨h,hx⟩,rfl⟩

end
end NewtonI.Particles
