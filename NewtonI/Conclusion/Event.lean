import NewtonI.Conclusion.Constants

open Set Filter MeasureTheory Function
open scoped Classical Topology ENNReal
namespace NewtonI.Conclusion
open CoulombR3.Section1 Particles Transport VP.Picard Extreme
noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 3000

variable {T ε C c d L K δ η : ℝ} {n : ℕ} {I : Initial} {ht : 0 < T}
  {hT : T ≤ I.T₀} {U : Set (State n)} {x : State n}


lemma both (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀) (hn : 0 < n)
    (m : MeasurableSet U) (p : (I.iid n).real Uᶜ ≤ polynomial K η n)
    (u : ∀ x ∈ U, x ∈ domain T ∧ peak T ε x)
    (q : (I.iid n).real (I.limitEvent ht hT hn ε)ᶜ ≤ polynomial (I.limitCost ht hT L) (min δ ε) n)
    (h : 0 ≤ K) (w : (I.ref ht hT).high I.supportBound ≤ C)
    (r : I.limitCost ht hT L + K ≤ C) (s : d ≤ min δ ε) (t : d ≤ η)
    (b : ∀ x ∈ I.limitEvent ht hT hn ε, x ∈ (I.ref ht hT).good hn (errorLevel ε n) ∧
      (I.ref ht hT).transportBounds hn I.supportBound x ∧
      ∀ t ∈ Icc 0 T, (I.ref ht hT).energyError t x ≤ energyLevel ε n) :
    let F := I.ref ht hT
    ∃ G : Set (State n), MeasurableSet G ∧ SymmetricEvent G ∧
      1 - polynomial C d n ≤ (I.iid n).real G ∧
      ∀ x ∈ G, ENNReal.ofReal T < lifetime x ∧ F.labelMean hn x ≤ errorLevel ε n ∧
        AtScale F.low C n (empirical hn (paths hn T x)) F.pathMeasure ∧
        inverse T x + (vmax T x)^2 ≤ (n:ℝ)^ε ∧
        ∀ t ∈ Icc 0 T, AtScale F.low C n
          (empirical hn (euclidean ∘ evolve t x)) (F.euclideanLaw t) ∧
          F.energyError t x ≤ energyLevel ε n := by
  let G := I.limitEvent ht hT hn ε ∩ saturation U
  have meas : MeasurableSet G := (I.limit_meas ht hT hn ε).inter (saturation_meas m)
  refine ⟨G,meas,(I.limit_symm ht hT hn ε).inter (saturation_symm U),?_,?_⟩
  · have paid : (I.iid n).real Gᶜ ≤ polynomial C d n := by
      unfold G
      rw [compl_inter]
      refine (measureReal_union_le _ _).trans ((add_le_add q
        ((measureReal_mono (compl_subset_compl.mpr (subset_saturation U))).trans p)).trans ?_)
      exact add_rate hn (I.limitCost_pos ht hT _).le h r s t
    rw [measureReal_compl meas,probReal_univ] at paid
    exact sub_le_comm.mp paid
  rintro x ⟨x₁,x₂⟩
  obtain ⟨j,a,e⟩ := b x x₁
  obtain ⟨paths,slices⟩ := two_sided hn a w
  exact ⟨(lifetime_gt_iff hn ht.le).mpr j.1,j.2,paths,saturation_peak hn u x₂,
    fun t ht => ⟨slices t ht,e t ht⟩⟩


end
end NewtonI.Conclusion
